import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33272 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 891813889074315320) (lf 90117)) (node (lf 2214830105) (lf 589848) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020455122562727954) (lf 1004413776973873164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 765688905285795852) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174032212100) (lf 107214061027352) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 9150359772062875484200) (lf 1417261) (lf 1417261)) (node (lf 51133398278171) (lf 122610311200804) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 1335368) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 466969) (lf 8855446056262632734764) (lf 466969) (lf 466969)) (node (lf 876645) (lf 105015709433912) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 950308) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345598984) (lf 6420241635954756255760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026937276495052932) (lf 123159127523406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 765686706262540296) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440943) (lf 8560181056392919564330) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3408241) (lf 945864781184254022) (lf 1597579)) (node (lf 319523) (lf 1135020364117164056) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 9932890132) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 6789167508031340363788) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 123158389325848) (lf 11476885643) (lf 11476885643)) (node (lf 130854635823274) (lf 981877083783888936) (lf 130854635823274) (lf 130854635823274)) (node (lf 53332555817045) (lf 12819185706) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570256915) (lf 14228676692) (lf 5570256915) (lf 5570256915)) (node (lf 1414197357163397146) (lf 8265096203806836424750) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1925283) (lf 1062958370959122502) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1044943972181000228) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1116971880478736400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 136354475212896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 74774575628296) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 115461069619256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832804037) (lf 945837291984273428) (lf 14832804037) (lf 14832804037)) (node (lf 8121147447) (lf 828739305035202572) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720901) (lf 107213658587176) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204083) (lf 8855446054063609479208) (lf 7852204083) (lf 7852204083)) (node (lf 123709890977949) (lf 14966882372) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 1946361877) (lf 1008919579315667022) (lf 1946361877) (lf 1946361877)) (node (lf 12483657884) (lf 9150539923744552026166) (lf 12483657884) (lf 12483657884)) (node (lf 15638241477) (lf 1062970471157170268) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 11408850982) (lf 3473689) (lf 3473689))) (node (node (lf 88521223348365) (lf 10469212184) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 666607518017028104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314358828) (lf 9127755784) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195211) (lf 13288505414) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 878294295977984016) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 7822347314543632957468) (lf 1400875) (lf 1400875)) (node (lf 16577650839) (lf 122607492284452) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515496) (lf 909808493555646484) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301723143) (lf 13087653934) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669463) (lf 1080958476085690412) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 1564788) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 11408850980) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 1135030264486920288) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 16107044936) (lf 614467) (lf 614467)) (node (lf 66527500755017) (lf 630578722407284744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 127551134302246) (lf 3227941) (lf 3227941))) (node (node (lf 10551960966120767406094) (lf 11543085080) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 16175079631) (lf 860268902083624972) (lf 16175079631) (lf 16175079631)) (node (lf 7584211047) (lf 990866692597579784) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 945853786067976242) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 7748524331441874059332) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 136347495497752) (lf 2214797329) (lf 2214797329)) (node (lf 120410819158163) (lf 990868890211549196) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194349) (lf 891789696731217932) (lf 16175194349) (lf 16175194349))) (node (node (lf 92368641532036) (lf 10939334680) (lf 92368641532036) (lf 92368641532036)) (node (lf 59926403915789) (lf 7600842277067709333544) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439131) (lf 129749620613156) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 120956211920916) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 116559171977288) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 8264979110216524578862) (lf 3825541145) (lf 3825541145)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344281824) (lf 1044932977064558628) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6107144219) (lf 7600833256674315042832) (lf 6107144219) (lf 6107144219)) (node (lf 47833655336967) (lf 123159530176596) (lf 47833655336967) (lf 47833655336967)) (node (lf 9150666052579048063144) (lf 882780298319003656) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 8707908131370195288106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3506545) (lf 990902976481296458) (lf 1089541)) (node (lf 1466531) (lf 1135023662652096536) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1004400583371014164) (lf 46734814781461) (lf 46734814781461)) (node (lf 1126035163082014898) (lf 97865930522636) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1155085) (lf 136352529055768) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1134999473396187176) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 882798991828877354) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 8117450179329202356244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 12550758555) (lf 9298276001523035996206) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 1004423676739420234) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 990902974870536228) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 117657408552976) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 8560054936911655288840) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 12348981304) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 8264961085922410414108) (lf 31338833158153) (lf 31338833158153)) (node (lf 990909030104334484) (lf 1044916484390510612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 8707754992490189996044) (lf 16712130775) (lf 16712130775))) (node (node (lf 6346382602072256233604) (lf 13087604776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825508373) (lf 7600842279266732589100) (lf 3825508373) (lf 3825508373)) (node (lf 139103322218709) (lf 13556768842) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 8707854076080038838292) (lf 2105591) (lf 2105591))) (node (node (lf 5704458261) (lf 1117009268907638868) (lf 5704458261) (lf 5704458261)) (node (lf 138550948757660) (lf 1008908577555415098) (lf 138550948757660) (lf 138550948757660)) (node (lf 7047274567) (lf 127556167565416) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 14764703782) (lf 3391773) (lf 3391773))) (node (node (lf 14832378013) (lf 1134992876326060056) (lf 14832378013) (lf 14832378013)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 7748461248061741924360) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342667) (lf 120960372670546) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13745036271621) (lf 954870333050617872) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 8265105201110486532124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101255893) (lf 107758515421220) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710125199416) (lf 1062930883167944724) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745239183) (lf 107214598111286) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974287310998) (lf 116559775957036) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1827035) (lf 1004413779524010034) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 945849385739436068) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 774698303697911824) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 1080980466318344264) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 81372987424776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 107763548586026) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 1116987273641295896) (lf 1564833) (lf 1564833)) (node (lf 16107962574) (lf 122604942032908) (lf 16107962574) (lf 16107962574)) (node (lf 7449731119) (lf 6272559594774731063308) (lf 7449731119) (lf 7449731119)) (node (lf 3178845) (lf 1062947376379822130) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 8707809066472044118084) (lf 1335429)) (node (lf 6509830161) (lf 14362001432) (lf 6509830161) (lf 6509830161)) (node (lf 133605092909203) (lf 105012756643852) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952557) (lf 1044912086343516172) (lf 17248952557) (lf 17248952557))) (node (node (lf 2885902347) (lf 548888) (lf 2885902347) (lf 2885902347)) (node (lf 130303739125901) (lf 7822239234749645635624) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410684874907) (lf 1826854) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 7231925398996240449556) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940489) (lf 119859854393416) (lf 9731940489) (lf 9731940489)) (node (lf 12416630952) (lf 113261375242286) (lf 12416630952) (lf 12416630952)) (node (lf 1876163) (lf 1044942872669577284) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 990893079265738788) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 9297933711458680799248) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 119861129461846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449384) (lf 1044909887320260616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440955) (lf 107764085456946) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 1044956067614490716) (lf 4630585349)) (node (lf 56628003282983) (lf 1135030259721961496) (lf 56628003282983) (lf 56628003282983)) (node (lf 64327672045589) (lf 882786897200971796) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 115458116829196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 119858042454056) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 1062972119015325738) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050861) (lf 8117459186528457113620) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 954863182198407222) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 1062972121162809418) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 1044950569250865188) (lf 3440913) (lf 3440913))) (node (node (lf 10478164982626875817996) (lf 136349106503696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 8265105231896812109908) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 120959433146436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378424328) (lf 113260167282716) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12617996332616565440534) (lf 12818104356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781975) (lf 8707908114877520871436) (lf 16577781975) (lf 16577781975))) (node (node (lf 774704907278172292) (lf 1008913530189774888) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387172460663029780) (lf 100067101294636) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1135030266232520916) (lf 14765514844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 1062930883705405460) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670533) (lf 1117010368419266646) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564847) (lf 8265069188806141919290) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 630578717172793352) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 882806686598234150) (lf 3359007) (lf 3359007))) (node (node (lf 14832345229) (lf 11274616856) (lf 14832345229) (lf 14832345229)) (node (lf 100949364644899552838074382) (lf 1004400582565707784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399416036) (lf 828737106011947016) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490127) (lf 129757136912476) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134926016521) (lf 1008913528579162128) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 774711499716657192) (lf 102815948431499) (lf 102815948431499)) (node (lf 136354475983060) (lf 111063492804644) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018089) (lf 93468420816916) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 131952938975276) (lf 3825655849) (lf 3825655849)) (node (lf 1585337444088922204) (lf 105015306780722) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 12348489764) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 85771570872336) (lf 14429905047) (lf 14429905047)) (node (lf 11953868501719538221060) (lf 1008926169741606984) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807456308923179341512744) (lf 7305577260705321746440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 129753781469226) (lf 3424553) (lf 3424553))) (node (node (lf 1564827) (lf 1008901980485435416) (lf 1564827) (lf 1564827)) (node (lf 131956429406352) (lf 9396019212) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194287) (lf 7305577262904345001996) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 8117450199120411656248) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1044942873474957380) (lf 1335431)) (node (lf 15100813457) (lf 16643981336) (lf 15100813457) (lf 15100813457)) (node (lf 8929188018558074372242) (lf 105013292875796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 828739301008523276) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 117658683621400) (lf 11476770955) (lf 11476770955)) (node (lf 1360147563759878158) (lf 8264979106917989695528) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 9224371956933029675162) (lf 115455096930342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707664924895688933396) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 138551552344136) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 131953073193006) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892547) (lf 1004413780866187334) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1044942872669356068) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 954842291477479440) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 123159932829786) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 828737101985267720) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 11946328114) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 756690504137375772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916693) (lf 1004411578487455764) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 9396191244) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887652997286160605188) (lf 1135014318951071772) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1089973376418857106) (lf 138549740404776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 105181121531399715726983196) (lf 12819300408) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056891) (lf 7748542319452104507412) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 12550774941) (lf 117659958689846) (lf 12550774941) (lf 12550774941)) (node (lf 7852564549) (lf 1044950569250971730) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 120954064437284) (lf 3326229) (lf 3326229))) (node (node (lf 10537361557) (lf 9298239956233342550032) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 9298276023513268551766) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110016824881924623630630956) (lf 115457848393736) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293511) (lf 115462009143366) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 89619861536784) (lf 9597689991) (lf 9597689991)) (node (lf 15570641032) (lf 123155772080156) (lf 15570641032) (lf 15570641032)) (node (lf 16577650899) (lf 93464864047140) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 9932406804) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 1008900885470511148) (lf 1140973575) (lf 1140973575)) (node (lf 11437512781245968695318) (lf 7822257251347178405932) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1135028616763703452) (lf 15570108511) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 120952453382180) (lf 2023663) (lf 2023663))) (node (node (lf 116558232961156) (lf 1117012567442522202) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475885088) (lf 14227767368) (lf 21475885088) (lf 21475885088)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 1044943972181000230) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 1116985074618007576) (lf 270351) (lf 270351)) (node (lf 16040714439) (lf 945830694914506760) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598572) (lf 891787500795248648) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3277139) (lf 15838642284) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79791760605869319544422404) (lf 1135014318145765392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695816810658) (lf 7895981175048344272936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16644833494) (lf 115455096930340) (lf 16644833494) (lf 16644833494)) (node (lf 1153058410315186360) (lf 8707628896098669903892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187857) (lf 1008908582051905594) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 9298086849239174463532) (lf 3825655833) (lf 3825655833)) (node (lf 17248821469) (lf 945860937456959544) (lf 17248821469) (lf 17248821469)) (node (lf 1056881) (lf 14093533220) (lf 1056881) (lf 1056881))) (node (node (lf 84626873552489231146975240) (lf 92368640737296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125908377182341) (lf 1117024657037197384) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 8559955857719852957704) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 8117396148228301717546) (lf 3326251) (lf 3326251))) (node (node (lf 1826967) (lf 954863182198259736) (lf 1826967) (lf 1826967)) (node (lf 63228026183699) (lf 1004403881369075724) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 7748524324844804292664) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 945857084602859576) (lf 90119)) (node (lf 2214830097) (lf 116553870278680) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222074355730) (lf 945860934504169484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 9395535884) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 756683911430455428) (lf 100066497314840) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 9297933724652820332584) (lf 24741897609229) (lf 24741897609229)) (node (lf 67626206978123) (lf 127556167467044) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 589891) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 991289) (lf 9150593961442522431532) (lf 991289) (lf 991289)) (node (lf 876647) (lf 122607895478328) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 882803388063301668) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345582600) (lf 6862963493724590800912) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1026937276495052932) (lf 131955220676686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 9127100424) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 8707755008982864412714) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3441009) (lf 990900777458040902) (lf 1335443)) (node (lf 352291) (lf 1008922871206674456) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 14966489108) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 7305676342096147333132) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 131952334995480) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 1008898681950765096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 11409285162) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 828743703081713684) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 12550824107) (lf 8855392014166615818286) (lf 12550824107) (lf 12550824107)) (node (lf 1990851) (lf 945866978798223434) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1062958370958917668) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1134986279256653840) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 138553498501216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 93467615510536) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 120958627840056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 95667980976156) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832803989) (lf 1004418175557320724) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 7305793435686459179020) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743109) (lf 11274616867) (lf 95117487743109) (lf 95117487743109)) (node (lf 3422855189) (lf 9150593959243499175976) (lf 3422855189) (lf 3422855189)) (node (lf 139103053766869) (lf 13289119814) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 8560235087493820203028) (lf 974959) (lf 974959))) (node (node (lf 46731190542357) (lf 1080977173353726030) (lf 46731190542357) (lf 46731190542357)) (node (lf 16912957612) (lf 9298167919530025418806) (lf 16912957612) (lf 16912957612)) (node (lf 15906676933) (lf 1062970465587028060) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 12348489766) (lf 3490073) (lf 3490073))) (node (node (lf 10805813397) (lf 954848888546885656) (lf 10805813397) (lf 10805813397)) (node (lf 1053955576127045770) (lf 1004384089891045384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 801715508247674888) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244363) (lf 120959835799626) (lf 3244363) (lf 3244363)))) (node (node (node (lf 891795199122014343) (lf 819744752043212816) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 32438747504683) (lf 7896134290838605381660) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 945837291111481364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301985295) (lf 954870335063883822) (lf 5301985295) (lf 5301985295)) (node (lf 855785096552530070) (lf 1116987273641525292) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 778327) (lf 950367) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 801734195516096548) (lf 1827007) (lf 1827007))) (node (node (lf 5838675991) (lf 1117024662070427760) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 16643981384) (lf 680003) (lf 680003)) (node (lf 62129454227497) (lf 666607514057605128) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 129750157590566) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 927836086473162776) (lf 1319067) (lf 1319067)) (node (lf 15101190289) (lf 666609717040283660) (lf 15101190289) (lf 15101190289)) (node (lf 7584211023) (lf 1044909888126124040) (lf 7584211023) (lf 7584211023)) (node (lf 3473751) (lf 8560280139982768406578) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 8117459212916736180292) (lf 1106053)) (node (lf 270361) (lf 138546787188760) (lf 270361) (lf 270361)) (node (lf 133604958691475) (lf 1044912086343999500) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194345) (lf 909804095509135372) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 13086818328) (lf 1138699) (lf 1138699)) (node (lf 1351139264859291660) (lf 8264925063722461151272) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003542139083) (lf 129757338239012) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 127553281785876) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956877) (lf 116561319460936) (lf 9731956877) (lf 9731956877)) (node (lf 8120639529) (lf 11677532206) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1062947375842476068) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 7822194185559232315408) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883271) (lf 131955623329876) (lf 56630687883271) (lf 56630687883271)) (node (lf 1080992019110461608) (lf 891787497707962376) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 1044928579823796266) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3539313) (lf 8560280157574954451026) (lf 872488965)) (node (lf 3020234789) (lf 1008923970718318616) (lf 3020234789) (lf 3020234789)) (node (lf 64327135158293) (lf 860288693830090772) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 101164465455116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559947) (lf 138551552344088) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959873587) (lf 113260972589096) (lf 3959873587) (lf 3959873587)) (node (lf 68725718605853) (lf 990896932791222314) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 8560172037099036901396) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 16845856939) (lf 102266795671606) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 1044946177043005514) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 1062960569982205988) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 119856431841296) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477220814650114056) (lf 8265105228598277226574) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 108864805060676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882786900221427845) (lf 3359103) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 10469572636) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 891789699818504204) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 927848736896958504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852204069) (lf 8264925065921484406828) (lf 7852204069) (lf 7852204069)) (node (lf 123709890928797) (lf 14966931530) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 990873289667346452) (lf 2105583) (lf 2105583))) (node (node (lf 5704491029) (lf 981902379597906006) (lf 5704491029) (lf 5704491029)) (node (lf 16912842908) (lf 116560715481146) (lf 16912842908) (lf 16912842908)) (node (lf 7047274535) (lf 129755190820972) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 15570108454) (lf 3473693) (lf 3473693))) (node (node (lf 10537312397) (lf 774711497837576216) (lf 10537312397) (lf 10537312397)) (node (lf 61028197556295) (lf 1004396184519131144) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 8117396129536604045320) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359055) (lf 129756465823826) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133315338245) (lf 963859940119330832) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816082665643) (lf 6420241649148895789096) (lf 102816082665643) (lf 102816082665643)) (node (lf 16711868629) (lf 122608700391460) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 81371645378580) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974220161174) (lf 117659287601196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1044928579017981988) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 9663873040) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1135023662652096584) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 6567707497755597504520) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 108863060230186) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 1135001672419213336) (lf 1826977) (lf 1826977)) (node (lf 15034073232) (lf 122604942049292) (lf 15034073232) (lf 15034073232)) (node (lf 16175194347) (lf 81373255860236) (lf 16175194347) (lf 16175194347)) (node (lf 3244381) (lf 7305793459875714990136) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 945863681672626244) (lf 1597573)) (node (lf 794657) (lf 14630469656) (lf 794657) (lf 794657)) (node (lf 133605361344659) (lf 105013292859412) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952553) (lf 1062926485121433612) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033517067) (lf 1597464) (lf 5033517067) (lf 5033517067)) (node (lf 15906218125) (lf 8264961092519480180776) (lf 15906218125) (lf 15906218125)) (node (lf 138003407855771) (lf 105015306240038) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 7305712375291212873748) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805715085) (lf 123158389325896) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475176) (lf 116559910174766) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 1062957271447494724) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 891820483057057828) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 95667175669776) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1062924286098178056) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 120958225186866) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1062977063193772136) (lf 1409392645)) (node (lf 56627600613383) (lf 1135039055815114776) (lf 56627600613383) (lf 56627600613383)) (node (lf 64327135043605) (lf 1004410478975811604) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 120955675049996) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652990688889487364) (lf 954870333855924252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837769598262853778) (lf 123156577386536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 122606955954218) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050845) (lf 8560181044298291658772) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 963870381587365942) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 122609103437898) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 1062964968028782628) (lf 3457297) (lf 3457297))) (node (node (lf 10478164980977407000588) (lf 138548129792016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12175328519692063694914) (lf 8855401042256591503444) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 107761266884616) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 127556503011396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 116558702215196) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 6375653412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 1044912087149379596) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907479523460) (lf 1080971124227833896) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1387172460662915092) (lf 8264961094718503436332) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1008927827197329564) (lf 14764728412) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 93461307244580) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 1135024766928781398) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475295264) (lf 8043735281518988918842) (lf 21475295264) (lf 21475295264)) (node (lf 16577798375) (lf 6272523563778688778248) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 891813885987192870) (lf 3408159) (lf 3408159))) (node (node (lf 8117288054694580748428) (lf 927833887449874456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893198023) (lf 882780300131205128) (lf 13893198023) (lf 13893198023)) (node (lf 9298240007368016167084) (lf 7748515291257270468616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539279) (lf 14764900444) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40134926082057) (lf 1080953530431176720) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 94569274638376) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034138836) (lf 111057050353700) (lf 15034138836) (lf 15034138836)) (node (lf 141303956185273) (lf 6567806583544469602324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706439) (lf 107214866546746) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 136350985551916) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 122607492825138) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 13153894436) (lf 8658034785) (lf 8658034785))) (node (node (lf 963870385950048390) (lf 7822122127965194256400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940559313576148996) (lf 1080987063388209224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 7453151213295266594824) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 11409457194) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 1135002771930857496) (lf 1826971) (lf 1826971)) (node (lf 16107962512) (lf 14966423564) (lf 16107962512) (lf 16107962512)) (node (lf 16040943823) (lf 7453151215494289850380) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 8560172056890246201400) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1062957271984472132) (lf 1597575)) (node (lf 123156108116112) (lf 16912449560) (lf 123156108116112) (lf 123156108116112)) (node (lf 8929206032956583854226) (lf 122605478920212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 1044912086343532556) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 117660831105048) (lf 13624254603) (lf 13624254603)) (node (lf 1360147563759845390) (lf 11274879016) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 9224371956933029609626) (lf 122610311200806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 801722105317441556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 16644513960) (lf 8265069182209072152622) (lf 16644513960) (lf 16644513960)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1062957271447273508) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 963849490866438160) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442498) (lf 131956025983066) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 990866690986524680) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 107764488110136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 92369446043676) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 909808494965243924) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389332) (lf 801717707270930444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720907) (lf 819747502097350696) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 8265069178910537269288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492372788973043740) (lf 12348809272) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056887) (lf 8117477200926966628372) (lf 1056887) (lf 1056887))) (node (node (lf 1677893651) (lf 16913031292) (lf 1677893651) (lf 1677893651)) (node (lf 16980074669) (lf 123157516910646) (lf 16980074669) (lf 16980074669)) (node (lf 7852564517) (lf 1062972121699680338) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 1062977062656868388) (lf 3375385) (lf 3375385))) (node (node (lf 10537361549) (lf 9298275985030361579536) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 9150666047623862812768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 120955406614536) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342663) (lf 120959567364166) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 107212047581200) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237576) (lf 131951865233436) (lf 127555698237576) (lf 127555698237576)) (node (lf 14430134423) (lf 122606955348004) (lf 14430134423) (lf 14430134423)) (node (lf 66528440393833) (lf 801722100888141844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 878301994572759086) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968597014) (lf 11543314476) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232471708) (lf 15571083368) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 127550328455204) (lf 2023647) (lf 2023647))) (node (node (lf 954848892909928580) (lf 1135026965952036954) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175930450837536) (lf 14362001480) (lf 175930450837536) (lf 175930450837536)) (node (lf 1108016365787996358) (lf 7305541231908302716936) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3522847) (lf 108859436351526) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 1134999473395925016) (lf 221207) (lf 221207)) (node (lf 13893165199) (lf 990866691188293640) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399366828) (lf 8117513223126915891208) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293523) (lf 882803391284674610) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92918464454791) (lf 107212852920344) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 8043555127638289121320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16644833492) (lf 122609640030244) (lf 16644833492) (lf 16644833492)) (node (lf 2056315) (lf 765693308298412052) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 1008913531397734458) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 8043735273822407524396) (lf 8120639543) (lf 8120639543)) (node (lf 2105569) (lf 1004418177973239864) (lf 2105569) (lf 2105569)) (node (lf 1056865) (lf 14764703780) (lf 1056865) (lf 1056865))) (node (node (lf 10330320810210796666888) (lf 8264898028930557345808) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 125358554259650) (lf 1135043453861691464) (lf 125358554259650) (lf 125358554259650)) (node (lf 132506789404841) (lf 8707529810309797806088) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391789) (lf 828755797709619242) (lf 3391789) (lf 3391789))) (node (node (lf 1564815) (lf 1008906378532012056) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222141603906) (lf 882782499154460684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 8707529812508821061644) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 8117459206319666413624) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 8707854095871248138296) (lf 155655)) (node (lf 270365) (lf 117653516124184) (lf 270365) (lf 270365)) (node (lf 120410953392339) (lf 945832893937762316) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200723048) (lf 801717702841630732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 92368171745412) (lf 107214597963800) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964965) (lf 783718698971414568) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 127550328922148) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 111060607123476) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224996691971784712) (lf 1597512) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825541145) (lf 9150666019036560490540) (lf 3825541145) (lf 3825541145)) (node (lf 942183) (lf 891820484734795844) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 891810587452260388) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 774698305577123856) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 801715503818375176) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 891806192492920874) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1044943972986585158) (lf 1597587)) (node (lf 417827) (lf 1080980466318344216) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 860285395295158292) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 131954482479128) (lf 13624500363) (lf 13624500363)) (node (lf 130854635823246) (lf 1080956277062434856) (lf 130854635823246) (lf 130854635823246)) (node (lf 53332555816989) (lf 860288695306485802) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 7305793440084505690132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 9150539919346505515054) (lf 12550824091) (lf 12550824091)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 108859436351524) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 113259361976336) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 7231889363602151653384) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 8264925057125391384604) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295802005) (lf 990873288258060308) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 8560172032700990390284) (lf 16712130803) (lf 16712130803))) (node (node (lf 95118293082253) (lf 11275624488) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852154917) (lf 9298167911833444024360) (lf 7852154917) (lf 7852154917)) (node (lf 121510733455517) (lf 13288333382) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889000144529899614) (lf 945837293393559572) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1677893637) (lf 963886881576763476) (lf 1677893637) (lf 1677893637)) (node (lf 16912957596) (lf 9298276005921082507318) (lf 16912957596) (lf 16912957596)) (node (lf 129757943210180) (lf 122610311397468) (lf 129757943210180) (lf 129757943210180)) (node (lf 3522841) (lf 13153894438) (lf 3522841) (lf 3522841))) (node (node (lf 10805813389) (lf 981870486713761816) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173196812426) (lf 105012487553032) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057873069) (lf 7231952413996934955016) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260747) (lf 127556905664586) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 107212047974416) (lf 1122313) (lf 1122313)) (node (lf 58827026554891) (lf 8265069172313467502620) (lf 58827026554891) (lf 58827026554891)) (node (lf 118211661586583) (lf 122607894986788) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 990873288056274964) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956875) (lf 963877534318641198) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974287311026) (lf 1135001672419442732) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 778319) (lf 1826932) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 891806189405683748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 1135043458626453624) (lf 5838659603) (lf 5838659603)) (node (lf 1614019) (lf 16912449608) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 666607514191822856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 97867943788586) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 954857684640038936) (lf 1319063) (lf 1319063)) (node (lf 16174932113) (lf 105012755988492) (lf 16174932113) (lf 16174932113)) (node (lf 7584210991) (lf 1062924286635638792) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 990889782341763122) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 891820486144081988) (lf 1138821)) (node (lf 6509830169) (lf 13825064984) (lf 6509830169) (lf 6509830169)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 945832893064970252) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2885787659) (lf 286744) (lf 2885787659) (lf 2885787659)) (node (lf 11611234445) (lf 819747495990444072) (lf 11611234445) (lf 11611234445)) (node (lf 138003542139035) (lf 12818743332) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 129752305074196) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956873) (lf 117658683621448) (lf 9731956873) (lf 9731956873)) (node (lf 8120639513) (lf 954858784151896110) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 882806686598234148) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 8043555114444149587984) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 136353669906516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425576) (lf 909801896485879816) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 1062942978333311018) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 990907374527807570) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1008926169741606936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327672045637) (lf 1004403881905946644) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131123) (lf 107761535320076) (lf 8121131123) (lf 8121131123))) (node (node (lf 24740957921293) (lf 107212853280796) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 116559507521576) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057749) (lf 990885382885965866) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 882786898610257940) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 16845856923) (lf 8264979114614571089974) (lf 16845856923) (lf 16845856923)) (node (lf 7852597349) (lf 1044946171204460618) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 111058459639844) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 123154966773776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477237857281687560) (lf 9298167932724164952142) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15772246187) (lf 765686711228645384) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 111063828348996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 954848888547246108) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426780905495) (lf 105013293514772) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 945832895347048460) (lf 16577880279) (lf 16577880279))) (node (node (lf 774698310208405636) (lf 963877533915988008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204053) (lf 9297942734051098345516) (lf 7852204053) (lf 7852204053)) (node (lf 139103322218653) (lf 14093639762) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 8707908119275567382548) (lf 2105567) (lf 2105567))) (node (node (lf 83418980732527781374738436) (lf 1008923977362178134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 117660227125306) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 5460866824533992112136) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 15838576678) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 819747494782369816) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920488879339945998) (lf 12818907144) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091565) (lf 8560117987306438590472) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440975) (lf 14093811794) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666230281) (lf 963877532305375248) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 6715389554328785485864) (lf 96218878664843) (lf 96218878664843)) (node (lf 16711950551) (lf 108858027065380) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 9932423188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222795) (lf 954870335600754742) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 119858310889516) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 990889780932476978) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 93466273333284) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 954842291477086224) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 1008923970718318664) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 6789068426640514777096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 120957688315946) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 11677319192) (lf 1269911) (lf 1269911)) (node (lf 16107815056) (lf 1004396184787566604) (lf 16107815056) (lf 16107815056)) (node (lf 16175194343) (lf 6567707499954620760076) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 7453367412465659838520) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 8560280149878373056580) (lf 1138823)) (node (lf 10805813393) (lf 15033171992) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056162730178) (lf 81370236092436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 76973598867468) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9597722763) (lf 113262784528408) (lf 9597722763) (lf 9597722763)) (node (lf 129753983303820) (lf 9150404808059149271080) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675210) (lf 122607492284454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 7748434233061047418900) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715081) (lf 131954482479176) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 119858445107246) (lf 16644513974) (lf 16644513974)) (node (lf 1925351) (lf 107764958265412) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 945863679390810148) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 9297978747454954586128) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 131955757547606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 74774575611912) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 127555295051826) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1135043453861691416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832804051) (lf 891817739512496148) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 127552744914956) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887652997286160605194) (lf 1008913529384468508) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089973376620322978) (lf 131952670539816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839492374438441861204) (lf 12819251250) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980484317) (lf 8707754996888236507156) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161436819) (lf 16644333688) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 1008906378532159542) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 990907373118521426) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 115456506216484) (lf 3490065) (lf 3490065))) (node (node (lf 10478164982626875768844) (lf 9298113855443775946768) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175256455500754599946) (lf 8265123246295321624660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 108860778528776) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 129755526299716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 12349415560) (lf 117658213859356) (lf 12349415560) (lf 12349415560)) (node (lf 12618104422856248573974) (lf 14965588004) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 1062926485658894348) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 9298167940976811344028) (lf 14967079004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 311332) (lf 2056415) (lf 2056415))) (node (node (lf 954848892909928580) (lf 1008926176385433690) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475885112) (lf 8265105217603160948794) (lf 21475885112) (lf 21475885112)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 891820483057057830) (lf 3440927) (lf 3440927))) (node (node (lf 270363) (lf 954855485616750616) (lf 270363) (lf 270363)) (node (lf 16040714443) (lf 909801897895477256) (lf 16040714443) (lf 16040714443)) (node (lf 1080994218402152620) (lf 8117450172732132589576) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3162451) (lf 129757942218856) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79790579942186610048679940) (lf 1080971122617221136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 7600833269868454576168) (lf 102816082649227) (lf 102816082649227)) (node (lf 136354475983060) (lf 122609103093796) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018041) (lf 6789167512429386874900) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892968591) (lf 12483584058) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 138550008840236) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922144) (lf 882806688410271800) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056889) (lf 13288128548) (lf 1056889) (lf 1056889))) (node (node (lf 18143619751945) (lf 6346436645261274316816) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115941660810297348) (lf 1117015860944044104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 7748299118475156291592) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 801734199945347114) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 100060390408216) (lf 1237135) (lf 1237135)) (node (lf 1728595) (lf 860285394758287372) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 7748299120674179547148) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 8707746009480191049784) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 7748542346939895201862) (lf 1204363)) (node (lf 1335331) (lf 954876376337989656) (lf 1335331) (lf 1335331)) (node (lf 8929206034056095482002) (lf 765693306889125908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 76973598883852) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 119859854393368) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 954855485617012776) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 12818743334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 13826023502) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 7896161322331974303790) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 990900782491205702) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 107759924707364) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 981863889644355600) (lf 14698111115) (lf 14698111115)) (node (lf 963883583311200390) (lf 138553095848026) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 1044909887320277000) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 108863999754296) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 7822176177757792567324) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510330785941) (lf 1004413777510744084) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743115) (lf 878301994170105896) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623077) (lf 8265096200508301541416) (lf 3825623077) (lf 3825623077)) (node (lf 12839492374438441811996) (lf 13154902084) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056879) (lf 8707773011286746021908) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074131) (lf 954876383787122766) (lf 46730922074131) (lf 46730922074131)) (node (lf 16980074653) (lf 131953610063926) (lf 16980074653) (lf 16980074653)) (node (lf 6778560549) (lf 122609640308818) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 127551134302244) (lf 3408153) (lf 3408153))) (node (node (lf 121506572230797) (lf 756690501989793816) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 9298276037806919712880) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314407980) (lf 127552476479496) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424585) (lf 127556637229126) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237576) (lf 136349911810076) (lf 127555698237576) (lf 127555698237576)) (node (lf 16577650887) (lf 1564708) (lf 16577650887) (lf 16577650887)) (node (lf 70926621122665) (lf 882786895388770324) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301739535) (lf 107214061240366) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 954857684640268332) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 15839256684) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 129749620146212) (lf 2023615) (lf 2023615))) (node (node (lf 116558702747780) (lf 1080987068958376032) (lf 116558702747780) (lf 116558702747780)) (node (lf 565315) (lf 14630469704) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 111058459639846) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 783720896249823256) (lf 221199) (lf 221199)) (node (lf 16040714383) (lf 1062924286098661384) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 945830696323792904) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 891810590539431986) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92918464454789) (lf 92369915805720) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 8264916056523206393896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1794139) (lf 120959097602084) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 97866467393556) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143082815497) (lf 1135014320964337722) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136281) (lf 8265096202707324796972) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843361) (lf 1062950674377728056) (lf 1843361) (lf 1843361)) (node (lf 17249050873) (lf 15570108452) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598996) (lf 8855193839290336739344) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 116561454579844) (lf 116562057658446) (lf 116561454579844) (lf 116561454579844)) (node (lf 136904835915945) (lf 666607519426314248) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 7305793452179133595690) (lf 3359023) (lf 3359023))) (node (node (lf 1826959) (lf 1116992771199516696) (lf 1826959) (lf 1826959)) (node (lf 102157552558725185994768402) (lf 891817738975625228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 666609718449569804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 990893080876646456) (lf 155659)) (node (lf 6509830173) (lf 123151745351704) (lf 6509830173) (lf 6509830173)) (node (lf 133605361361107) (lf 1004418175020449804) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107241) (lf 882782497342259212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 92368641532038) (lf 107214866432024) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926403964941) (lf 95668786282536) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139091) (lf 129755190755364) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 115458653700116) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 113262784528456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120639513) (lf 9298276000423524368428) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 909834883244310596) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 909824986230177828) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 119860995244116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 828737101985251336) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 7748542331546732412970) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 945866980207509578) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1117009263874179096) (lf 1400995) (lf 1400995)) (node (lf 64327135158341) (lf 801722103908155412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 765688910251900940) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 136350381572120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1116985074618269736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718605909) (lf 1004403883382341674) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553884) (lf 7748515297854340235284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 16845856947) (lf 9298167915131978907694) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 990902975072010314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 945866977925742628) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069837) (lf 116557896908816) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259986953) (lf 138554572243056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 7305676339897124077576) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 129754720993336) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 100066027552796) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 1004423673115541524) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 8560181039900245147660) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 11274838056) (lf 95118293049477) (lf 95118293049477)) (node (lf 7852154901) (lf 95669054717996) (lf 7852154901) (lf 7852154901)) (node (lf 139103053766813) (lf 13557555274) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 8560280123490093989908) (lf 2105595) (lf 2105595))) (node (node (lf 46730922074117) (lf 1080980471888609364) (lf 46730922074117) (lf 46730922074117)) (node (lf 138550948757660) (lf 12482838586) (lf 138550948757660) (lf 138550948757660)) (node (lf 1892455) (lf 1062977062656868447) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 13288128550) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 1008892084880637976) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478159274122) (lf 74773166325768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 7305739390291907379208) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293515) (lf 13556940874) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133315338247) (lf 13087408144) (lf 40133315338247) (lf 40133315338247)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 107764957872164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 1044916484390027284) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956871) (lf 1008913530592428078) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 113261241024556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1004403883919212594) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 909820588183601188) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 702640708586242064) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 1008922871206674504) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 6272559592575707807752) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 101166478721066) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 1008900880973791256) (lf 1319055) (lf 1319055)) (node (lf 16175079569) (lf 76972189581324) (lf 16175079569) (lf 16175079569)) (node (lf 7449960527) (lf 666609713080860684) (lf 7449960527) (lf 7449960527)) (node (lf 3539287) (lf 1044932977870307378) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8560235113882099269700) (lf 1204357)) (node (lf 270353) (lf 14227767320) (lf 270353) (lf 270353)) (node (lf 120410953375891) (lf 1062972117002059788) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 990868890009763852) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033271307) (lf 1335320) (lf 5033271307) (lf 5033271307)) (node (lf 15906218155) (lf 100066832859176) (lf 15906218155) (lf 15906218155)) (node (lf 138003407855819) (lf 14966226980) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 9933062164) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 117660831105096) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 1008901980485648430) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 1044942878508122180) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 891813885987192868) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 8264916043329066860560) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 138552693194836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465768) (lf 990866690986508296) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391803) (lf 101167015591986) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 1044950570056351826) (lf 2483101701)) (node (lf 30239724216359) (lf 1135026961187029016) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995510293) (lf 882810540257738772) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566579) (lf 108861046964236) (lf 8389566579) (lf 8389566579))) (node (node (lf 80999653353768227677749252) (lf 10940022812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 117659019165736) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555767837) (lf 1062942977796333610) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 7748524305053594992660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 12214403126) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1062960569982378058) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 990907372917112868) (lf 3375377) (lf 3375377))) (node (node (lf 10478164982626875818004) (lf 131951059927056) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663051) (lf 9298276019115222040654) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 97865662087176) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 115461874925636) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 1008892084880998428) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672326) (lf 122605479559188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880247) (lf 990868891620835340) (lf 16577880247) (lf 16577880247))) (node (node (lf 774704907479523466) (lf 1008898686447255592) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852040213) (lf 819749695013699628) (lf 7852040213) (lf 7852040213)) (node (lf 139103053717661) (lf 14966997074) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 1044916485195890708) (lf 2105535) (lf 2105535))) (node (node (lf 117108525670547) (lf 1080981571400237142) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564855) (lf 123157785346106) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 630578717038575624) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 950310) (lf 3522845) (lf 3522845))) (node (node (lf 14832345237) (lf 92363808899096) (lf 14832345237) (lf 14832345237)) (node (lf 12322920488879339913230) (lf 9127583752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 127558113624156) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133852274697) (lf 981891930814890000) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361732267) (lf 6862963506918730334248) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711950549) (lf 122608834625572) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 1044916484390043668) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 466999) (lf 123156845821996) (lf 466999) (lf 466999)) (node (lf 1843297) (lf 1044940128856637490) (lf 1843297) (lf 1843297)) (node (lf 1056893) (lf 11945787428) (lf 1056893) (lf 1056893))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910847266882) (lf 1135024762163740744) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487820840) (lf 7231790284410349322248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 127554758180906) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 954858784151683096) (lf 1269903) (lf 1269903)) (node (lf 131956429406352) (lf 12818939916) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194319) (lf 6789068428839538032652) (lf 16175194319) (lf 16175194319)) (node (lf 3293533) (lf 7748515317645549535288) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 990899677946413124) (lf 1204359)) (node (lf 15100813469) (lf 16107044888) (lf 15100813469) (lf 15100813469)) (node (lf 8043744303020015894674) (lf 122605478903828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 9395552268) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 116561319460888) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 122609103093798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8560090972305744085012) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 136350381572168) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475176) (lf 123156980039726) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 990899676335603748) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 9664266256) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 138552827412566) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 9127116808) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 6715371533333206204444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916741) (lf 891794096455729172) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 129751768203276) (lf 8389566565) (lf 8389566565))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089971177395601554) (lf 136350717116456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839366271999406669852) (lf 11946156082) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606910172) (lf 891794097865015316) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1044950575089516626) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 1044956066809085988) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 9298122862643030704144) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 9298167937122211463254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 111059801817096) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260743) (lf 13154287684) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (node (lf 15570763945) (lf 119857237147676) (lf 15570763945) (lf 15570763945)) (node (lf 14430134471) (lf 105014769303588) (lf 14430134471) (lf 14430134471)) (node (lf 9150697582724241866934) (lf 765693303332306964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973579) (lf 13087637548) (lf 1140973579) (lf 1140973579)) (node (lf 11437233557518980268054) (lf 102266124582956) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1135030266232520860) (lf 15570821224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 108856349081636) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747794) (lf 1080983770423492698) (lf 116558702747794) (lf 116558702747794)) (node (lf 175930450837536) (lf 13825065032) (lf 175930450837536) (lf 175930450837536)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 1044942872669356070) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 1008898681950502936) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 1004413776705437704) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399415980) (lf 882780301540491272) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3227987) (lf 15570206824) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760605864921497911300) (lf 1116982327450206224) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 7822194198753371848744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16644751572) (lf 115461539381284) (lf 16644751572) (lf 16644751572)) (node (lf 16712016057) (lf 8560054943508725055508) (lf 16712016057) (lf 16712016057))) (node (node (lf 7600842263877932630150) (lf 13087752250) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 7822347323339725979692) (lf 3825655849) (lf 3825655849)) (node (lf 1843421) (lf 1004410481391730744) (lf 1843421) (lf 1843421)) (node (lf 8657969249) (lf 13556596772) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759285257) (lf 756683907067609104) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565910645915652) (lf 1135030259721961544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205353373736) (lf 8117233999950018412552) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309867) (lf 7231952432688632627242) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 12214255640) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 860288693293219852) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 8117234002149041668108) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 882806689819557944) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 8117513257211776352326) (lf 1335435)) (node (lf 303139) (lf 1008919572671741976) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 12819005460) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 93467883945996) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 123156241842200) (lf 13624270987) (lf 13624270987)) (node (lf 104465350082702) (lf 963862685005971496) (lf 104465350082702) (lf 104465350082702)) (node (lf 1810525) (lf 14966226982) (lf 1810525) (lf 1810525)) (node (lf 70926889558109) (lf 7748461254658811691028) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570224147) (lf 14227767331) (lf 5570224147) (lf 5570224147)) (node (lf 1414197357163462682) (lf 8043735274921919152174) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1925315) (lf 990900776048754758) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 909835981346619428) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1008885487811231760) (lf 14698373275) (lf 14698373275)) (node (lf 1035941177349128326) (lf 131956428636256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 1062924286098194440) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 111063023042616) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8264898035527627112476) (lf 22542605918217) (lf 22542605918217)) (node (lf 117112149942421) (lf 945860935041040404) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 8560117989505461846028) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049483) (lf 92369916067880) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825623061) (lf 9298113868637915480104) (lf 3825623061) (lf 3825623061)) (node (lf 139103322218715) (lf 13154115652) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 909808496374530068) (lf 1007735) (lf 1007735))) (node (node (lf 5704425491) (lf 1008919577168183374) (lf 5704425491) (lf 5704425491)) (node (lf 16979959965) (lf 138550679928886) (lf 16979959965) (lf 16979959965)) (node (lf 15906709733) (lf 1044956072647655516) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 129750157590564) (lf 3424537) (lf 3424537))) (node (node (lf 14832345243) (lf 85766739034136) (lf 14832345243) (lf 14832345243)) (node (lf 1053962173398212802) (lf 860268901815189512) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788191944845590572) (lf 129751499767816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 756694357259911184) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237576) (lf 138548935098396) (lf 127555698237576) (lf 127555698237576)) (node (lf 14430036119) (lf 778276) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 891794094777729044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723147) (lf 11678277678) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 1008900880974020652) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 15838576735) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 7784939556) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 15033172040) (lf 581699) (lf 581699)) (node (lf 62129454243913) (lf 8707493781512778776584) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 1044956066809085990) (lf 3195173) (lf 3195173))) (node (node (lf 188431) (lf 94562832187416) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 1062972116733624328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 8560280116893024223240) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 909824989048946738) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 107213658325016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 8855211866882985787432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398278219) (lf 120952655151140) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 101165002326036) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 589859) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 466985) (lf 8855392013067104190508) (lf 466985) (lf 466985)) (node (lf 843877) (lf 1062972119954849848) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 15838576676) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428896601853558792) (lf 9297915697060171284496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125357547602052) (lf 119860592590926) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 74769341120520) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 8560172049193664806954) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627507527822) (lf 12482723864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 76968364376076) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 8707755016679445807160) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p33272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd841dc43b386c20eca200c363080113ce26f84f289e3137c278438386ca0e0a8a6c2132269055e2748156a0770d9481d4a95844e2a5288ec36b223940d637d9034a1eb166c87a50d586d2435286cc62721b143061b490c0a0ff0d7483f507d845241f2864c369219142ae1af90aa86ff0d941bf50bf89d242fa0aec35102b9452e023905ca0c71504831504f898e413a835c04920d50a861a882a087bf13b41ef4277844e09da13dc22704f509e61138278892b13a424a437d86ca0df21bdc36506f50f1e1b483c687830da41e043bf86d20efa172c34f05c90ba61a782e885d70d3c175441586d6105219bc34d066d09f6113827c856708a415942b784520ada20ec36b0839105e1b5841687430d9c1d0446789d6119a171c34f05c50b9e1a782e6857708a415d42b584520ad215cc229057109fe113827e873f0d9c1cf439b86ce0e6a1cec36707390f0e1b483c2878b0da41e2441b86d6106a24ec4e9093912662748498892f13a424b449b89d2126a820c369208144661b59118a213089c88450ad845242b2844c34f2111452602387c6a28f1fdc39fc8370e7d451678086a11df5450e095815a8ea71d4c0f0514180760dd23b8c8370ee11f963fe87e48f1320dc3c4513f8be2185289ec06d1b6144ee22180888707150c1c151398b861724293513781e203b4013437586ba0dd289ac4df0df613ca888d111139e0be454651118612444220cc36b083144ce257911ea2630d44074815ca25f061c0d7512d886610ac807512b8a7e16323a7c7a50e9d447e109911ea22b445478a8e5d084a3c5a27ac4df09e944a62f685eb0a4d449e3fb8835906e20d2892c30b139b0c3417d89cca2473b2c80b8429205927f636486d10d6d1066313841893b327f44ec51219f6e3a3c2148fcc883304d420c511f89be1bec27990bb06b12a561b485ad0a4d1de63cb877893fb0c2417c8a9493b327f417b89d8a23b04ac20d511b8026006c03f511989d213ac20a511786d604ac20c5115a22a398c2108e64a22b10bc2148f2ea1631bfc858511386d61062888c2f713e9443e40787218fe21c82886c3670aaa0e7a885c50904721c7440451098b5a029413e51078dd218cc35242a586a20a9287cd0f921fd44162978572a2070a84880c5f90bea149a1b8c35d06e143fe111808d04d143f64cb8a4b015a2b6a3b9c2870ee543ee1d4852f06e943e63ec8724a1ef00dc87950f58446024c13450f38a6a0dda3b9c5350b2e0d74111808d006e09a43b983768f5f1fc43d747398f2e1ce2878cddb1bc2109c6ea50ef8a2a145c34d50ed8a1a143c34d50eb829606ba874c5e501b60a62410c843108a2082873c5e50b6a180a872c6ef06ad438e1ae853506e543863ec875ca1bf433437e86e48cdb19b433986e4854f0a9c04f80f5078543760498266a0372bbc2da8ba29e373c6c29d853720353c6e78d85331e39436e779823f1e89436609a841c8e3f1c7c3d450d780620dca86ac09b0781434e27585db004e063c0ff477d909a1df2868ce59047e39b2867c7f50e9321143a450cd8d161a2429350cb9482129457640d38b4a17f2067c0cf001a034a864c09b0785431e2d483c3077e007c3488526a18b077408150c38bca1812860c09b078942fe3488407093142f629f85a10ba942ee3d087fb8ffa1fea85cc2f7206942de022906d004d42d6343818d063d42ce1a68697216317ac37250af89d20d3434c86e486ff01241bf50ad8c4e04d415b50ab8a9e015c1c950a98142146c28c851504fe065c01350a7847e08b4852c077107f1d7c38fc83f0e3d428e34786e4a1431bfc35b509f902a1d8284ec68d0d6d426e3ef884d0e754266126822ca12f1a842df50958e1a1e9a849c6b50bad4246288850b073d423e2ca85baa11b165c14385baa1170ca40ff50878f56205641888148ee7421c3b950898caa05c417347bf8f7e421e41e87a6a10b17fc1f650838f7e20f43ae50818222020283fc539007610cc1bb460d8c1a181c372507d8c4a1a6415c507b8f7e20f439250798302199c83bc7430ffa20e20aec5f10549055e3468498811305740078156810f02240058086a0e3161c2e0c66b0ce21b922dec36920e114062e085010b7941d68368152a0e716542df50718b5a02941e1506d824e04940ff47698ae641b43b442a386a20a8a3b7c4ed0bf60f7a38ec71d0edd1ee63f887b8a0df1b14302884b109a207a3d9c83d0f7d1c3638687b2a0db20f440547d9907a1dca38ac7150fb120362a483908e231c4440647b58e221ed2835c365088a0df2834c7c310621f5a833c5bf20cb1efc41e88128ed720fc3b547c786ca15041bf429f86a20a7a38cc7190f8d418e222838186ca0e02830ce070a82384282fc83d0ed141761b2837e8eeb20c43ba505b8a9615ca82cc12b0872056a82bc7f90e67209c3995055842a03040e945db82d605bc01345d78bb614342eb505382da05a4013505189d203ac07380270812126424b85a90785413e34681950931413606d8104a0971e344268840a09301ec03e8026a08f0c0c177830113f93dc670f82891ee141167018eff050e3b82821c2891c7141060c88195078908b610f822ca07f249c1fb8922a07b0c0418188a8a077011c1c15039808a056a81bd037207200ac0178de6a07340dc6b180351a9940de01680330072353a81ac21306ad) (ReplayFast.packedGroup 6 0x89c85b525b85fa496a933ce3505123bf2932ce2b05123bc280dd01b173d2b062b28ac0a4c705c423349c989462722930c6812249497e1068180a4bb18fc331525b82c2493a92cc133025e07fa92bc40508f149560218084a4a70f7c1f45251801a0054042524f8de6451e1069146a49b002c00a80d0a497082c377830106ad49261a6819303fd476e03791daa48f0a0c62e41a782ce069a922c1c320d9490e3c7879aa483026491f51f3a3e60dca91fc5a304f545c61099170a417062425490ea8b231a1c905458f8b1e142c2c850c584061cd43a690c4a47b0e841ef523b9d12072c719523981e20a923abc757020548de10891b3a36604123f9c7f309e9489e9138199056548d60278238a4670a3c2eb523187da484e2fd9212a45f07d4175522d80de0602913d0ad244e0ad2915c5ab04f9483690681aea4530b146e052278c4a1262912c0410101488e0b482e2a443063c0a781d2a43f0aac85a521d85560c7a90cc1672431486e09482b2a20713cc88186a4a433138c32182ab05b21e2c3625217883a1122892c6ed224948561b58369092d484e07a82a4a417098c874920b0641069e32182d881ff1ccc0d380fea423005c0a951bb8c72052c7655163a2c606b23e9d1bb0f991d563aa87d2a41f06640ff520d8e9a1e4a905c78f0efd1d4639f8750a413013c2a590c6a40f1d3c3525205808a0322901c78d0e360c7c0af82a905cd48063888802a3ff0a8414f86d903ea0ba28fec22f05e23d0a8fdc26b22af03d48ab51f9816647de39687b0a3eb1c5c3bb51f38ae647c638887a8a3df01942ae825ca3db41b40ac51eb8082435c01351e980860df28f3c73f0f3a0d6a8f2c06108be15641d051e38fc21fda0d8c35903621d343d051e1831e064482451df89ee36ea8e2c187238947760c78191004d476e0b081808eaf1ccc3ab51518ad201c48a847318e6204128ecc72d1035475e095843902b1475632686e4a3a717a41e646218c421b928e8c5e90531473e388875ea39b1c643ac51cb80ba02028e4c1870361471e3778358875b1ef41d651c58d060c828e1c5a304f1470610986fb09e91a9e37783590d4e46fe416879aa37b098c19051bb8fc211528bfc06f0209077606a81dd22fd46e6108806f228f13d48a38180a36f011c1be51938df2464a2fac29f054a17d413e47318e7e1cc28dac7670f6146ce82b84f4a3630d5c8b08180a35f414c17451ad81c60f3a8d5c699093946a62e58526a34f030c05e8026a34b127424d840509b5468e1c386432343059c22a519f81ba0f3c1d38604a33b036c8cc519b808a032a8ccc35922ea040a8cbc693032e0ac419b51958bca464e8be8849a2ca180a3a7c74f1091464613f8294a31f098414a50c5a18a06c28c6c1d50641462e2a1837aa313058c0c05187832a126a8c2c5e30799457e0388104909b427c2df481f8d0621342f28263103e1df43c6915f0531460e0cf8699093546060a181aea2ff0c8413082a2a2fb08148bb517ba2e245e63d087fb09e945de37c8358a2eb1cd43d0517381d20a8a8b8c6fb06b145be0d58e8aa2b303a48ac516d904a18128b5c09b01a145a6346849aa2cf178c1c383cea2cb1e8c41551638e921cf28b0c7430f41457e0ee8320a2bb1fec414515b8e6e04128acc5f10545455e2fd82a2a2ab17a414d51538a820dea8a8c1050e6e18128a7c7150f59449627986a7220720b43fa50fb848e3bf2879c7a10ff64532873c7790eb543760b1817c8fe71c6c3f950d780b2016c0ff50c78e2e1d6285cc1e110111cde39b882aa163037408250a79de614e478050978dda12c42795051884e3a02826cd63085636524ecc5f105411e563ca87fe90ab04d431382b890a70394828485186a2440a153c369054d213e01790a6909b1bac87348458a66425a421c03121f520f634590b0906f44944ec483186ba43ca413c35d21ad20362cd90dc8ffb0d7c40647f18df642e23e8c369218d09a6111826884cf088c13343bb86c20eea3d2c20f20990e361af838c87270d7c1c94239844208e211bc221046d08d61108234876f0d841db437386ba0dca1b7c35d06dd0dde1ae837687ff0d8c1ff438f86be0e3a1c8c35f07210e561af839487f70d8c1fd440386c6100a1fec36307f90f3627283cc8eab1e943aa47a38f4a1e8a3cac7a50f291e2e3d2878a8e8b1e943a247378f4a1cda0f0c7fd03c11d363fe874c8f2f1ff43e847358ffa1cd23a1c7fd0e8500263cb80088ecf1e5c3b3472d8f2e1cb2391c7970e451c5e3f887168fdf1fc43f7472b8fe21caa3edc7f10fb5209641388248f9f209c3e74785906e1e123f0c8370fc11ef641b87bc905b2114421478f908a1e3a3bdc8450ef5201642688048e37213438d47df909a1f7a3e5c84d0f951e36426878c8f0f21343c3481d903a20b23f6c81d0fd91fae41887ea8f8720c43e1472990621ca2400c83d10011c2e41e870a8fab20f43ea46c590aa1b12425c84f0d89202642986c4900f2144362480590961b12284c8050a11200e401850890032004284475b901214223acc8070a1107863ac81e08eaf1d5c0f047558eb607823a8c75503c11c6e3a881e080131c6c00447178e2e0022389c71300111c3e38780088e171c2c004444f89c6113a229c4e308a51146271845088ab138c22a43d189ca0f421e7c4e5079d0ed61b083b48773)) (q (ReplayFast.packedGroup 6 0x143c2868363056e0ae438e87dd07fe1004225847d07420f146ff8ed7863a3c8c78f83231dae3b9448f854b050e352a38ec2d50ef21c747008ed3863a3b7476d83231da53b6e2cb828721fd37fe1d38b5898e318641b18dff18e138062a592349bff0b3c15b82b91c260b541918dff1c0208842a58247009e165c8854c71858e0b3c70243fd8a1e14a4014800f07fa38546b08c711c3b0b0c71d4dad8a920e9c2b94c719c2a39543b5c24d056e0ae416a83231c3a389c2a5804f050a08e4638822c87fb04742878029001e0d8c1fe8f3f1bca087c12682c31fd20adc15c82d506463d8c7c6854b009e023411c870f8ed61c3a1fec50f0a5200a400783fd1b2a368614482c31b860ae46d0831d064609048708dac8a0b023c38580b300ce2d621fec50f0a1a14a4285802900160ff408e836316b2247c1d38f25073e0f4c1e48f2d011e16541db87c90012013c76f43fd823a00a4006800b043e0a24126822d0eba1ecc3ea82c30a0a000c02780511eb60e7c1d083c908960ffc1fe850708fa0f141db8f5c8a0b1f5482f870d0052003c006800b06c61c2c046808f1db60adc15c82d516b20e9c7b083a108960ffc1fe850508fa08e41e28f5c9ec30c8c7c24edb801a002c7ef83c5078611f41e483fd08960e847ee8ecd874e1ff273bc50f0a5200a400783631bf2047473b8e53a0663cf47298de30512087c014800f05863f9c15c8f61064608fc0278f8b25a608b273bc029001e39dc1678f3a9cef143c73b82cf20c139de08e8363059e36441638f0905720c741918edb1dd608840278597050e02348fa90fe9bf33b347678e671af237e414482c51d2e0ae418e83231cde39dc11f90e18b2e08b487090fea4c7195493150678a1a142c1e9839f1a9300541e14cf1811e165483383b6991b00d40178d58990f01140ad8c7d803a034263bd14f06ed31c63b5875e98cf2d4c3314c4d803a0332612cc5d0b7230920d8c205036130966268c25059e33c2626c2c505863132091c1230c3a1002609c5970b7d2efe37a866306b62d4e3d1883a963f207440b48198dea0d6a371c71d0f6116e65df8d4917ca4af463b8c67069a0d3c1a882b324360ad400e8c130a2e185c28e850f04fe323462b86e3068a0d0c0e882930b7231f43508c868dc7323463b8c67182610a436b834d0dc61b3c1a8869d0b720d040e8904f18fa112435b92d118e211fc5a98b1f04c62bea2dcc42905020a4c643859726260d7460c8221103220bc3ac85b90c76152c2ff86590b0e320a989c7af20fd43d682f82369a932efc6a4853918cd35266468bbf985e2efc60f90f5059e352287ad313059e19dc87a5313a5de0b3c87a5311802a0332967c03f259d4416007801d019543d61648d009a2b0ddc84385ba99f319dc18c4c3f8a7e43d2617c34d069e486a5f0c42719f12efe1a6834f243630bc95e8d15187e2f845df842718992efe1ae8c190a9609041a79311177e013c1d488430f4e1ea482f87110472441417a8659062a30aa988c34d069e0acc00b9081807e4202987c03f0222472a68ac2cf19c130be1a6834f243634541678c2ea61b0a24116530b8b2e2112984c47f0771330e1d18cc2a13f427c2dd530780ee443c2b852b5a56a08b2982c5490ae14c0e40c872b25cd4c063bb872b255d1c7e01883750e3e01da87ac60f0b0d352e2cd90e721e935066a5842d1a814bfe28a85d8a5fb00c439187b106e5343e68785310a5e319a687cd0f0a7a320a97dc5150ba14be63e787e2a5ef0d341a7812905754bd683b817ca5e7168486452f1869e0c42977c34f06294bb60288078a5a7023496940af811a02ba975c00b002e0562948c34f25214ba63d78830a5cf023405952e589ee0fca971c22d0eca1ebc1b952e1874e1d943d78826a5bf0d341a892dd8b5a029413f52db8b360eda68ec00f070130d628a83c297fb2ff461a81ab1a394b6608e861907fd4b5e38a87b6907f20fc11652d589ca038c0f05085879203e484252d38e2e1d92968c5a121814b3e04092cd802a032a965c049088e0df2964c08f0eca1cac05b52c787a616f21c6c54907194b1622b92c380ba0e82960c08f016d4afe27b8472a57b0d341a781350c4e0aea95dc5a10ba14ae62a09292a077150481d50638092418a95bc8150b714ad664980b2a5670d341a892a498a30d341a891c29833306462852b1a3b202da957c08d016d4ab627b84da993b00740ac4c938e521d8260ccc1919260b1464e52ab8cee0c52954c1cd20714a9e35a8344a54b026413b52a38cb20c521c9c3a70a9201441c952a187461524882529f88ae445a94ec457253715541d052998c3a048c1ff52978256056260cc34d069e486c60c82cf19394a5634e81a306894a469488312a527010c82e5057a0ae49c2948c6cf069e1b74947c3110cf14a362f28602a5171a0c402528982ce190c15582ef05b24394943c7870f3146661079198a50b46d411644118a2e0e7c2088466a5071c0c2c286148c431894310528189ee0faa93fc63f0cc1474e07191d2a4fb1b2436c8614a4f718fc0b1845486e3013c01880790e3e0dc293cc19f0d321262881c6ed220549de07280e7004d49d68ba835aa4e7194c1755271842213d216dc64302ce0b6a937c7890f213ef67de83a51f6549b61248efca4d714f41ba52699b623e941268ef08e9720943a550b78132) (q (ReplayFast.packedGroup 6 0x28c6024844502b128be27384eb08f128b62518a1a87170e2c5188a2d096228ba518c4a5095628c2734c0e323a1392e6d5835a9c7745743024e27a3ee14126f4c7290e25379637c83549b5745b43cf4d8d84261bec34084a321ca46fc3524d85873a0e6c005850b20b935ee27584e91ae704ac20b4d6786d643626a5c4e709d6345632c84789393110c4e44bc589d213b45e1c5a1077d272627384e90d6a13424e2c05d07391f762ca87398a6a34521c5c9c51392271a119c6ff2145053627e811507e1014e8f885708013010c024800f001a0fd448f841f1bd21864119838b1ac62f245e2811d0eea0b346c384411a960acc15c8d7f001236341e183d307aa498c310867509f611e2004c221008601246b184411b1e06ac08e8619083e00a41b1808f08fe2f0c3ee87d70e7200243f5814d00a612ec25b869f228d352e6c783f5064649e46c083c51b1a11fc2cd840120d235aa1c5cde9059e0e2a3edc057046d1c5e2c5858d0bde19b21c5c049008635a21bcc60f0ba108d616a82348467010c0248233023a35a2119c91f1bd20de428e85930c32107c02180490052003c00583630fb6358c6b9821f0a76023c1c5875d0eea0ae418e83231ace359414190ff045a352c3bb82330e2d0e2e28a859306c61f54400870b07fe112c1c58de48fb7247c6f482cf00860de42c986191b1a2f0c3eb87c30fb635ae04793089787107c021840108fe1f6a284c2831b550de6005800f005201240218379083e14223edc4411b1d142628487758eea0b141638d628eeb35ac1678d848a1316b42d0851d0a2a18641b182b9063a0d342848d631b26360408e8223011a3b6c3bb87db0e2e35fc1ff805708960e846c545098b5a16a42d285a10a2a164c10f82cf0a760b2c5e18d7b1ace35b41448edb0fb21dd46b2875d0a1208b42a5823b1af219b42c64e1d8a0e10026fcc60f0ba214542cf859d0cda30fa6f4c0431b8137961d08d709b434b5c1fd491f86f20dea3b5c68d09291c7623f8b868c3b168c14785d88807168c2ea43f98b420f0a1c4c5ad07890de60238043009200a4007800d00160db4294850f0a860de42a0838907f210ac38e84031bca41346d08d608807002c006800f00520fe4215871d1bf239542158529084a3854286850b0a1e100c30e876b1c75100e727824d1c3a08b43ae870d0eca1c846f48e4b0742112c3ea811d080611f4161891f1c75387614082851c4e09f41918e1c9bf3002c006800f00520fe42158df91e0139862ff8e5389ee0fa26fcc00b001a003c01483f91bf210ac7ec4df980160034007802907f210ac38e824d0a520a24116875d0eca1c343d9872b085610942868df907860f2478f90671f8137e67e98df901f24a047e383c91e1537e62828fc68e3b0474287852906c6394a282c08f01650fe6287852907f237e21fec47b0b761c0c37243f986c60ff4287850d0a52142c6f583f90a0a14342948e590e3a3a126ffc4d1032a136a6fec4d109b637c60ca849c9bd30e9c0288f1f00ee0f2407c92808e3b0f0c1268289045a1d7438683c91e3e0f4c74145bb88f6192423945618dfa11ea282ced11cd23af42b083c30eba0f243868f1f07a63ad21fcc3f91da239a438e859b1cf214142dd4c7185aa0ada38ec5610eba1ecc10f8619011e0d8c40085491d6a0e7c1e483b68ac309342b085bb858a3a621fcce590b2a023c1268289045a1d743b287610f661cac40a8f0b016642142dd43898a1a14a42858029001e003400583631cee0e2438e83f91bf6379c6fe821f0c3231c43ae870d0f661f546f48df30b2a20042a48df1073e0e841e4844b07fe001c1db4de9878a0f0c23e83c907f63c7c22583a11be131c6126850f0a520b141168ded050a14146f443f98a1e1434294850b07f23b447348c711bfe3ad2638c24d0c320e7c1d083c908960b1474c85611cc21d7475e87d518e20f12730c08f049a15843ae87b3076a11f423f8ec9123f13dc7664561845a0a0c73c850586460ae21fcc50d0a52142c1b183f91cd618646ff8e5f073e0e8483383c9089639842ca8f0b16b2247c3e28719103a1c543ac83fb0ac211f423f863b171a399434e846d09a10fe61268289045a1d743868eb107f23afc1e183d307923c7c75b43f9849a0a241168761102a1d94395875d0f66087c1b1808f0b2a141476f83f907713ac61268289045a1d8440a875d043e0d8c30c8eb11d0a3b7e2ca88010b76157c5ac4ecd89a2134c19e82b89d6318641268289045a1d943f7875d0faa1c341e283c308fa0f2420083fb000a112c1d08ecd08e613bc27b8eb11da71a8425a4c7188fa0fea38ec36307fb35ec6b18d7d1a9a186410f850f0a520b146b582b9063a0c8c6b28d670a96165c8738eda8713143c28685290a1600a4007800d001604741fe86190e3a0b3c6c98d4f07121f743bc82c71b0a0ae418e83231db636021c4c36307fe1004225847d07420f146c58d8d0a92023c2ca8b59123e0e24863471d8a1e14a4638871d059e186408e8ed3058e142c76f87d70f863c1a78fc549074e01441c84f078a162d641d38f05073e419c1e48f071e17023c2ca83b69dbf0ffc22583a11bfe3c1276bc4f717113b4e1638f0a8e3b0b3c38e8619023a143c28685290a160ae41238dff06c63b4c3bb87db07fe1004225847d07420f1476b471d8a1614a41678619023a) (ReplayFast.packedGroup 6 0x14cc32e520f8a6a4b82902c4a324c147d69338fd4a3b708248ed51958df246528cec20f233946ee25991ba854f0d441534f598aa23d62692c1311a4947c601a930c983714bc60d4233869a08ca8e8c03706ed472629a9072979714f45e54267850e099a090c02f024138061238e00991b00f4646519f88724a7a8b6c205238d425e1039096a1ef0d7487b484386ba210a406c223101945ae1489240a09f13a4827515d868644661a58193066d06a629781a8a217011c8b54267811a165c13350ff890a0f12879c5f504ed439e836815aa1c301040ac50d98aa2154c37250b9898a42e2863c64105b142e620290a3832a126284cc0430101421616482cd1b293fa636c86d30c5244a27f3c5190a22161a7eec06107393e160f681e503a5104600b816b08213d662ce853f0a4d3b1e2ab839e9d6f017c0ff4e9780ca49a4749c24f24d938760ac81d29af7085407381fe9ad710b42198ec69a97152c11b4d459a8a0b141618eb69a8b3a4c1678fdc9a7734ec7f382cf1d2d34ee16282c31d9d34c61d483a51eb101d611f883f00e934a660c823f179934960f981f11a3b188415c4d1989da03ac0ff4d15841605f244dc8991136149a660c205041e082c4b34cb38fd61f5a658c3f709523b0264fc2ab05a1326e2f180dd0f421e7c39a8797104a467c0824c978be6149a64ac5b50dd6180a640c09904f9311e36586d30d6d30f6274920e987308148e44c338de64972614c2cf058e318260dc3a32281300614880cc97e7072c04c828d24092fae23f8e1d1ad51ee678f87b90ec92f5e1ce800b070101562a5855d193e2fcc0028c2317d6015402282c5192a04a45eb4bf38a96327c167805497db13ac276839a8f77308c09487bb008a2f5a5efc51d0a1e17625ebc1cb02a52f4604c827a8f7700145f947238e461eea38ec4210e392f2e01e8372978b073c0444a6397da0384600484f8e1a42aa403c1cb06951fce15b83368eab0c0438fd1e702f91a7e7588cce8d0b34c423f8d3a8cbb1a8431d465b867e02222ccc04f109d12061448283196100160028bc50dbe1b3427384ed0c2a0fa2227c12902a500160028c230763110c7f44391a3e20dd21b8d1f7016d087e3d98f0a83530ea441341658a96013c1238236824314c484c41198a6208b207ec5a304f901562a58c54800f084c37d90f306b5001666d8005188e30f40038c4f188e30cc05481eb03e6074c02a80fd189e311c619842d09d20fd42248b8681fb13ac2748c4306d6436407dcc29058a305a02ac0fd085a14b401b83770f5a20743d8872d0f4e1c34047836109d61374274847f0906310c1b590d91852089430d80fb0cb619744008599076220243f28119089e114c1d180550721046627384eb09da2eac2528a6281fb152c60d40fb8c3618ec34e84ab016e0a041a5400789d613a42768d1d188611fc0038c3917222dfc1c38b5c800f13ac2768d84800b00142228fe8800b320466d8d7b19820d742978037000a001c6928d33084218641bb87a701f6200410f8c7481f7152c64b400799b614bc0038037084235ac3df8376800b0014003cd7b199d00162838c81198200dc66d852f09ba10841bb87a70f621f5439681651a6604645eb83a906e210040038005023e048440385e701fa06a407d871f049a31d20d4c755079903f601b81a901fa02c21b8c3a9006e14bc21083770f521c443d3905f0a0613743428481192e013c1238e01046e0dc42b9871f0ae219042f281610cba03ec07e90b8823305946998c81198200dc66d852f08420ddc3d6881d0a0e139c27581191ec234641d1869f09463e1234fc4e716bd046601b852f08420ddc3d687ed103a1ec439687a70faa13a42768401000e04645bf804100ca139c2758d150d3d05966408cc1006e336c297842106ee1e9c3ea905f0a0e140c2cd847f20c21004002811902ca32cc6798c8f193e090411c832305aa0aca0b2c50719023304210803719b614bc1bb87a70faa11fc20083fb02ca04643d9808f076a41842cd85950f521c443d687ed103a1ec439685930a061fcc64d8d4b1a1a2f445e58bdf0d3e0c8c147800d04f9343629783a9049a15ca64dc08f09ce13a403280410d3e197c5cc924f14251a7e31d869f02a6068c05884b701ba48da3f9c50719023304210803719b614bc1bb87a70faa11fc200812107f6059408c87b3011e0ed43d687ed103a1ec439684dd193601046a5863b0d3e054c0d180b1096e037410887f2993732046608cdb08fe13a45e483a916b932067f48cdb1a8a42142228d0d0a5a107c1bb87a90e221ec43968a2f0cb234a40478c9b09ce13b41f583e901f217fc059856f04563202842c037088a34321c1c0490705326e2a58c9aa0d3139c27484a9095e2e62830c47f0245413609482b8a0670a1c95791f71061201e27484ed16fd1f0e41a88068e271c4c3e18f0a9fd3139c27584729fbf449c3334f8d9746133c52c4f8b850e4aba7c2cd150c7535ee21c8d7a9ec7165423f83b29a3b10dc27484eb082e44642878d1c9ec313ac27689c49ebb142c97f4f5b8a86452a796c5431e0f11041bd4edf850e4c2a768c4eb09d213b41e083bf003a3b3628e841c9d930cdc1a240e189d213b405285ad078d037e06f80e10e153afe41a86669d6b46fc3514eb189d613a46b34e9986460d0273cc03d250a0dda73bc2eb0629)))) (q (q (ReplayFast.packedGroup 6 0x1bd475f4413882618a29a8c6f526a1505e37086df20e950562d3827ea7a715049e95413842a031408b54118aae0e6a994c1e52651503e073816d00c54ff628593fca81b112423b540b86060c0450c540984e20d12599c16302c22ccaa03c295067209fa9e2c163278950161138294a8071bbc37c8bbc96f31be45bc54018a7e4f4a9ffc6e10da61b7c36590d927a64ff628685fc88171b4c36c85230c52102c01353fb8b4a0f0a80bd01720620e8c81153f981d60fa204bc097012a07fa2fac6e10dbe0a742fa508b8dc21b7c9f393b321154fde005800d01ed4fd6098832505654fce02f839ea71f18fc1c3938f08a94fc62d3827aa7df02840ff50cf840e433a9f6c55104b94f5631f93d4a7d7169486452f9870e4be49975197804a008c8cb9128a7d310d47f4474f8d0212ac0c4874e89e718cc37984f2a7cf169c13c53e58fca1e823e6c05b02e502d617e80b48f7b127c22444518f2e1e821d5c38702c646b43e6873f0f7a1f840bd83ab085211429f1c5510b154f8600c839ea7bf1b4c365860926754f761028356881b1034314536f8a2e14742fe5107828208041ab879d0f421cfc3a6936e8e9f06bc3a79106a5eb058432092f4a73f1b4c36c82af224f4f741754c67861a492c3198c66816b08349cf91270de602d29dac6e9040e4ed29eec1ed066d4f6e0228152a7b308a417253d78b4e2f429b7d36f02f94ed6258863309e74ed427953d5a5161a0c42086a49d4313dc75053d38aa2161a9e8c59d0ba9325e2fb8c968fcf08243f35377a6ee1e829e7c6e90c62198a9e4c1712792498a9e6c30127894f2e83b8d14a78b082c9e253c98c4e0baa3a2c2f90e894f1e177932ca78b050438f53c3861e09729e0c2f9159d4efe114836b0c4e149a05ad25b23de02d29dec03f01093c8679083a51e3129fe2b2856b14fd4eee113930a8cd3103426946658cd21aec33253b98c7e199a9dbc0f703fd4ed63fb87f5106a20b433186bf220d4ece04e827aa763038c3e9c1670fa54ebe0b191b08ea71e3c3a947d3870e190c3e952f9a5f20f3a9d6c43509394eae3c482d8a74b11e49d2847aa7531e8c9254f579a623d5a9d3c43708cd4e9620292629bd3131c8c347e780de1f9a05bcde9016d4bd697a8662a7470c8c13c53a18bde0faa9cfc6f309e94e5e00e801701ed3c2624e843509b5397e69d8d45074e0752229c16708a534ee69d8e5f1e123cf29a9c05107261c8e391807683ab07549a94f09858e0b3c78447d38fa60f3a84dc2151a311f9e0b193970fc7426c0c047cf8962001a3a2c161070e190c22a87e30fce1f3c3a2916703b2060270ec01d032238729cbc163272d4e760b090c6a737126c24a81992225458e0a09162a733458468a5397870e18fc22a53958dee13d29c9c16102f9397e69d8e669a8b351472f51638402458c0be5391897e126a9c7c1df079d3c4e1d483a71e2517d62fa81fea71b00f41bb538b80a2443c9825389a0da05ca9c3c06504b14e1632082fd0ccd4e0e2ae82568ea31d440be53818dde46c28a3c6fb228d4dfe105814123ce05fa9bec13103fd41e6320816120f14dee37b9146a4af495c23d43958a9e0e52852c02f02420e9c02890a4978b110c5e250f5a1ea1d729bcc01701014b8e01e92e2a56f4adc3b047db8a9e1f6a9bbc797079d4dd60e88c46a6e704c49a55345a68a045a9b8c46d0b1d324e01a8c9325cd000601a80011927324c1164dc38cee15123bac14102f107563ba8d7d0586370a0dad083077106ce0d981d50369060e01c822c82ff060c0eb817ea6df076c0d74a7ba16a29ea867c4b1212e433c0da536d873e03c414f536b94020c345b15369889611e29b3c47b08f210d42335365832e41229b1c1d106954d8637a91b1841646c2792c44106f93c161638e569cbf3c9472f82c71e094d7e04d80cca6bb016c233535b971616d45c753598b6a2d929abc19f066d4d562da8ab8a6a71dd46ca535184163afa992c6d30d964c922fac1ef0bea0a7a6eccdd91bc60e8c6eb534f833e06541a4534d80c2117c1d0534b864a0ae29a4c20d0c82058437984f50fee1cfc3c48835218e05f41638662a68f3aac6b58ecea68b08641f453438dd218cc331534180b60baa99fc6f3041a13d256ac30305de2b52787cf0d1e1e361a064c04501914cf60059336a67713dc35b5339888246da99bc0970376034299ac5fb07d94b5e00692d6875b0eb43e64f0f874a3c3a999c43724c529e653a8a7914e117d619480a10be94cc6194827c94f30e1c53c4fdf8de63f7a75fc3571d7e1e72993c20b264d4cbe1c38454835b05f40ed81aca65b084c993532b83960222994c1f5022d4c9e37d9179a2f240d2887d10f00ed4c9626486b6a64711bc1f853218bf60fba064c1cb02a60074064531f83a2033a98ed25908394c6e08882549fbf3f7c27a531982e20ba298bc3d50b7902e63958504816b190433340018172000405a52fd80624bf298ac05d2219389e01b8e2721ed4bf697e8076a627449c27a530d906a208a985c0e9053d4c2633b858e83531ebc0d452ff94fe2a042b28a70a5c3026406652d7802a0202583c6390c6a2c1a969c1e303de045a94fc111250300fc066526d87aa4322933c05d073d014e029837289ab13dc26a526181d2493e10a8116a483005413d485383de214a03ac02f00e948de88082a48cbb) (ReplayFast.packedGroup 6 0x412c35254fb9402265c0368a9aa86f083c37a943706b553e63478336a2bf083c8af515581c64552a7bc53f0b0d45e637c9178a9eb191c32285268e6f1be43d28737218553ce1ad81df0f3a1cfc91654338b8e50caa78c7032272191433c5275841e49d2a77c50520f63c2a93ad275020948b6104922ca2c34584a2754ed8dfa1ada782c6c30c09381618690349bcf379c1638e049dc73c14771537f83a602a4612515188ca01841d04f4b86024dfa553c5e501b64542125caa71e96092c1228ed4a9d70e6ca0894e98ab21b92a73d0d90b0d50a612a858ea00350a480054e5874a3edaa71cfa31f4e1a847d454e1854a17eca0854df884210b481754dd9f7a22faa6dcecf225a4d1aa6cc0110032020aa6bc20f29312a7e54f8aa8a61b083c1ac527f8aca1794986927ea8ab1bc4a2a54d5894e0fdc81654d18bc61bc42b28605104620a43f094d0a9a73abc80f842f20112d4e1078b52a9a31e5c9c754cf8aca199a767cecf20314f8628d93e0a91b145c9f95439a91a3ec47e984331d11411628585150ba52a9e7d290451de12a7e54f8aa7287225da986d30d0c09533625386312245532e7d883a91b75330e65e8cc319ad53267d894c79f9210a474454c580920df2a61c5e30c09530636986c70c2952fe36986c7296e1852a2bc6f128ad45e61099178a97b15fc2bc90cca97739a48e994b98f2e1e0aa5bc57b0b024332424c6f910920d52a5ac5550b1545be8b78e34a967150c2e854719c6a0a0c7b754018b6251c29c8c68d2721181e3039400a73b0bf49ce53c98caa4f228d6c5e9235910463268410a3e314dc8f84de98d1a37a298cc655263149b62d2926c9bf314fc6fc471789da1c5aa58cfa51f360e8c7ce535d80ba4d7271dce3b27293d2e7a5823d1df952be5568f8916b152b61ec8ec6a8f3181ca3c504584823d0a513c3090616289a76ecedd06160c2450c4f71801e005c0424d81a08a36047b882831c6d52ae2a885410b1552a60218f2492af253c4ab83f7128d357e79d8d5f1ca1529e00880190109529602e8ec6a94714fc2ea54a188d64b0aa4fc543252552760c09483a2c20d4a890c7eb0f55213e42787a69d9f40bc2148ecea0a3520c8289120a91b5234747842d1d015236218842f1f6d3d7e07481169b37366ca46824d047e3d7a6aecaa7061a273a301c603289d35466ae82451aa1496e4e882f9151d27364e68ab69d3f272c1868a809b0341141428f7094db29b453e89cb24b62a026a9cd811aa5367e0038ab29b030a1c1448d809b273f5474f8d930482367a74fc24d1d3d526e2ab83d90bf952663019176a92f3e947cd83a91b6152569fe93d0a92701cc0c05165885a0dda6adcd5b07463572812c3a9074a4092301d1650c054b6e04992da9bbf10b42108ddc9b37366c6c782411bbd524637086df24b2444aa47ce031cb206ac77d548d9e6e091c76c548b9e5e39942158f38a91314e479e548780621f7276ec9d1060e2ada74fcedd048e3cea6cece9d1d46109c74f4d978492365a6ccc53b1fb135fe74b8d991b2235fc1228d869b333664125823d1b3936666cc8dcca9033f642198e8c9b3309046cc50a7a14e14ec29e8fb6a00752042198429200552067fb842b1fdd35f6a408d6f1aea109c6be5481a90210cc2148ddca903375c2158dd2a1f743ec6de94811b0543eea4390fb1da9521e126823f1e9552166de824b1b05520ea4191208e3b3a147448e810e3a3a1aa41c42b08663eba63ec00f18f9520612682411b2d51fe6df947d9b060a146d1547ba22249a2a3cc5510a7e162a03ac04f00e93ef67de8dbd1b6a0e8c6d94fbd9f7a0e9c1d48faa9f1315ac2b48ba49aa7354c1428d4e9abf0a0c7c445099abe14246c95431845250c2a3bc11d0e1d51d6144884ca85b189ca1654738a7a324aa38c5351e3551be7cd8f9d074a36c2a36cfb51f7e0e946df46698cd211caa35cefd1ede0a147ea54699ed20a147794f6b9dea0a147b5546788ae11ca71dc6f71c75519637c8dab22f9518e2528b868363061c0d853a788f64e9c23c52f585fa4bd25a9c6f516a60d6aa30c6e10dbe517e92c8416a8bb082c1869422a8b7004400f80d0a8b3098c7345457a72a159471d54558aca1812a29c2130416281a44fc20b113d514676084271d51513e37c835aa5c714f497146038df2180a828d0511d0d391e1d28e46a2f7084c37d917aa89b45948bb4c938506324aa25c26d017a0a524e3c213041608144e350978da6065c9be83368f2b425c3ca91c4a893101c26d54478f0a327a989c6f3262630caa22c3dd07d90efe2d283d5077d431e37086df0b4e09fca0e809d03fd076e86381db063d510e26186b6a20718c42569102a8834b5c12c4b5396a61992a1fc08104b1015e02b8238a30312cc8c0543d8982461aa1dc14102fd50e631986e9041e0c0c872943796a649729d4c6330cca4ea441d543590664d0aa19c5cf0a4d50c69be8026a85f44149ed542d826a106aa15c4bf0d6d50a66e883a51fed3afe32082fb1d7d0e5602b8394a84f00fc04054258732018aa11c63f1d7d06b61008141035920fe1028ebe80f320fc03c52cd80164b32a10c3a31a894d2e37086df0db20bac0ff937d2695507e224847aa6fb1b8436f812d26f909c613880a6a6cb066c9b2541d81425052a0dc17108f1506628d85210bf90b5e0b082d69d7f)) (q (ReplayFast.packedGroup 6 0x41860f986e498ef00f429e8c7720c1575632582e4aba7417c02b4e798a7a39e2ae8c23b25c541f683e8494ab9f17fc1e483f0919723341c388caab9b183c2ea55cb8a6a209aae4c53d0459571e2f285e312a72384add891c80af153c02b48f191e2498c4a955c5897e1daa443c89d2356221a479c36906d623cc8d58910ab8717546c055c191de498c4a655bfa4c623aa7f2c6f309e1258e79c82c31fc91bdeadf895f0dee258aadfc6f10de62572892cf931fa60b1477d476b86d20dac3b54dd58d064492459c8b31baa22b2adec4c1240956ee2fd836706d203d41ef4dd590f6006c1b2801310ba02040378d751bb637542148d769bb710942108d6e9aeb0d941b58d751bb610bc6e955b986ca0d9c1b5900b2012109475254d386ca0d9c1b58927123a248c1fb838729a548160ca9214927b084c90248e386ce0da406d80dd11c523b61b3836b02c2058c476476f81ea1dba476c8ed24c62512471c93d0ede238a921d24321694f7e37e93df0c2956de28585170af21c3a311c623082956d68db94c503a556aead58ab2ab6712cc52c4ec7a4263b1c152448f8dca123cad646a98d5e1aa437255b1851e0d2aad7c3d307f156b6a82841aab5356a417455ab94761f3c55c55a98ab2195496155a78d563d72138c19b04e10eb61d691aca34b0ce419491a509ad449625882072249569623689c4ab47156432492c2ab4316ac195827e9fb72ab455c91bb1475397672e8fdaab3f16742cf86e4a4bf058417e925eab3b12b455c53b7812e4eda97dc50b25f54a1629e9284a203440429385a30545566e3638628a3431f2c8d647e38c86058c3f191a0a50b00f49428374ab33484c2de55978caa0c5a1b9c03706e5565632582eaab1f168cac75593851e48fa137c51d04dd564607580e50785014e297854b00a5563e07e8279013a0a92ac6c0e90549247e48f837cab17168c1488c8090431bfc89f4601904218024b4d58b2b1a25d40398968ab1b01c403789caab1729c44c2806d13bd56267cc82c31d1d3f6e7ed8f1ca6034c0476d558784e6561634b833684df09bc428526f8556487c93781a69b4336841c955838712455c1e05581813e0f5c1e0557f8a2e143c2c3557da0ce0f4c82e800b001a30d41cf557b87a60e7aabcc5411e0d55de1e48f1eaaeb121420d5573895e001a8bad1750201533e31f94ceaae30be4301556f801a00fc8c850a5849a42921bcc53f06f155b621691d0a54f073c95351d589d64752ab5c5170a1e1632ab4c4590cad559e20f80892871559628785d0a3c705c432a82ea881306642048496820f01048f14101820207640834f058de21e743cf8835104a3c1433355638d7e0c7aaafc2c71e0109de13b8279003a557a9f7c277013a4fbaab0c30b2069400e11e823f1b61365e6cb8f429b3b400c6ce555f8a3a0ae4172555d86360ba2aadc893111e009a0bfc17f2ab3082c8f355578b420f12aaac57d0b06149a9c4d38903fd554e29085130bb147de8fb80b0aaa3146c2898586aa9f089c6c088d4aa9b5524a024fdb9cba3f6c1618eaca91314bca4445898a2a14342c4554b8a36144c2c455498a42144c2e855478a160e82aa2c5150a1a161aaa1c64b05cd4f2e37a816327964ee2387d1290c2908de3878236a13f14dc84f91f0817347c401a80b90ec9550600e800d02a515c62a58570aa7f0a3c628553d87a64c52a9dd06d21c154e61998d24a76317a49d8553794a62e3c2588b88a86b088c046870aa3f3183c2eb50f589d613b4a984fe1a3f2209a74dc11d085618642004e959fc23a6c2138e949fc310cc2148fe09b5b150c95d47878a62093409091cf1b590bd687a822c83b70bd415586410d0650d43c3878d03b5511ea238790aa6b1a8c360860082f701bc0bd52f982be1aec35e86f90df61bd455a8ab3156e2a6c2368aaf07ce0f844bc8aab01ba4be23abc0db0ead54c62aa839a82af12fc0ab419d833a54c2a87c03f2a1d46fe35291bf10310ef6a978527077a126aa99c5552585481e2599207230154c60cc8026a357067c8d5552f8d221a54293552d88ae30daa95c0490701453e29c914eaa53028c1e255278022008c0aa552589be2e22a91c04323955486023809b019512de1da81ab0f8a1fb425b551f859e31faa8ec037076a1efc1b943bb89ca1384049859b0775546e28a85d4a72b0ecc9ca8ed2aa3310dc5ec55178c7233c21dac4e509c20ed2a8ac43d22393b4e27084df1da5453e2138375229e544627084e30c320fea659c4e109c61864211951119660feaa89c1cd2275544627084df0d42108c25a550f8136009aa86c4e109c6109c30c8831229e0fea1d9c4e509c216541d9438d89ca138c1c643b5811e0ed29cac7b30fd1478e0958026831711141c140918fb20244134818b0e1546a69ca91e308a93dfe1a7864b0dc93df62e291a8954f1be45534389814a0e22790c57f0af2149a748c6490cf131360078c4c9cbb397416782c51d213c4e7ad906b03a536967be8f7f074e36926c5cd8b1e263c826c5cd911b120e8c6c5522b95ca18cc5714f03865648aa72ece5d058e3c0aa85c5f102ba53fea7f82a0aa131454286858ca41b188415a51c5830e48348e240ed81da0572a83c28d019d5416311861f0dc93c562118f14aa07109c79755018a864172a7fc0ed04f953f62aa93f302b9412e3748683238a) (q (ReplayFast.packedGroup 6 0x8601081af1161008627c88f7004a075caec8013034605541e5820d126e1bcc010836506ce0da41b591ab1242134c0a184af1d823aa423a842724c64bd447543cb804224ba17ec635060650da17dc0d511c506be17d84f9067a23da010c02500360084009955b06ce0dac1e5926305f613e449b81d711ee248442e88eb067a058417e88b10402050c254818902fa1cf43a481ae8ccf12a40378d7689070094009815511650f2e49b81d706ca0dac1e584831242247449195bb07c223844998fe7120a1bc42b2927f201e10b427b902a87970f2c241c1d70fca24821e5c90507960e1c49143cb85f657149d5893706ce0da41b5901d09ee407c42e84830f150bee49d82fb1012129c42e42fb8dee202449b863105f61f0c333868107961ba4272836706d61a94420874310091a061b384f720450bee40489370c621ba417d84f906d20dac47d95c12356255434086a5108e20d418193ce8def1a0442e42fb86ce0dac17d926309de1bda331c67f0cfa200a17dc9371012198c2568fe50fee20d4475864105f64f3a331c83b101213e449b836906d623f48d5895b09423f943fb88350606198a41dc9371076202242ec4f906d20dac47b91ab124d199e3338905101213e449b836506ce0da41b588f7127624748d5863107c2249c7f384a709ee405a3f2c7e5207d212e1b3836b109610b4213901e90970d9c1b590210842408a41dc63112751f9627c836906d646ac47b47c386d213dc81446f783ae11c227cc9370dee075c1b3836b0f8613e4ade8921124e18c43f29263124613dca6a483984124bd227cc4f911611f0e0eb89370dee24843e1892e8fcb24dc37b81db11d51f0e3418213220513e60d181d70f8624dc012836500260dac27c84d90dee249c490815529991bde3e1893a89f31f0c27c8683127513e6333836906d613e437b86d109ee125227cc36906d61b1c27c84948def1f0c49b81d706ce0da41b58839242a127424f86d3107622a449d8921123a1ba431884e520961a94130882d22e623842f487e51096498c37b483b830e075c3e18937004a006c01080131276248443386e90c62080c903955a9073075c3e18937107224ec49084b30c623f4a41cc36706d607b423381f109d2127c24686e50bba1f963e1893703ae24ec49089230dd218c427193d48f871f0cae286668f8724dc333892709c21a1c41c878b9076009400d802100260d9c1b583e71266241437895c70f1615943f28797271e248c93188eb2ab619043e19384907724dc012801b0042004c4338953120a0c0c37a927500de556a41cc9270d0e1384333893706ce0dac48e95bb07c2238449989050bca1bc42b2874320dd20260eb89208f171bc41b3836b2b8e20243a1c63f0c8256fc491445387ee114a37bc64111d5199e23d81d7926e199c0eb836706d61bdc93195d911d60bf49a446f788f2199e42e84691245075e42e81d706ce0dacae0894d24c623bc45082fd10e220ec37b895d2bbe1e2c45a88870e8620e433385651225221e450820106ce0dac93188ef02c205040be478b91de221c4aa84e12b820cf447d868705561b143c5939c9077082c1f2894105fa0584443895509c220ec89888e701c61c6c0c4818d11b622d241dc73b02fa050441d487191420d9c1b5926311de0bf40b0888712aa21c410488950e76476c489489590e230cc270871b112a063446dc33d11f511561d384549173133c22448b784260c0c98948a986ce0da4af34895916a21c40c48c330e35221e261876a90f708540628f5e90bb57640b1830703ae1bd49e2883b84161bd4183836506d60d5c3aa87a102721fec224849f099e13248a688b48f7b0e8c740471f8402082442e41d783ae2594455830711ca0d941b586f50f7a082c45c883b089204e438f483b860e127c265800712c120ce72b8e73058a39ea278cf671de20a147d341d783ae148c288851f0a3240f441d88a92be61ba49a1883309e22284234889b09c621ec402928b110d21ee2f285e9114a0f8444a44f1abe64d0c41c87fb0dd24ed443d95dd113a128c278483b91b640f4925879d0e7e252441d88b69293492c3ce88350dde18cc92e91be91b740f437787bc910f1a0444341d7a07a075c45486ef12a120eeaee894912b2257c251800683af1ba431988db2b7657d431f925d18ce20e441d88950fca1e8c87281d7265e2802afac5230a22147c28c91bf113611a499688a0a37f18cc374836506ce0dac633820b0c7a1afc8df849f089204e43aa815f08ce248a46dc6e91102319c31f864111b52546925879d0f421cfc3fd87bd116e2524aee895f12b2128c8a647bd804a0d94009836b0346441c0a987bc9293107c1b2836b12921124234813912a2058c68a55f38a46144428f851906ce0dac31f86411136498c44255f19ece3bc41418e2aabdf1b641ef55dd898a4812ae0c36706d618fc32095c0a757138c270894a9867037406d95dc910f0da41b5888691e30e9c1d4900891cb0d9c1b5816302c223c2331c6f306ce0dac3318c330c8223c246dc36706d6236c93188e48f234eac3c855ed8bc65262af5cef125c63e6aaf4c3e907e6579e07583deabcb1bbc93a55e3870e46b2af0c6f90c09577e2f185e52bbb2504add88e692a7037406d89529293252426588b6abb746ac26b55d9804a006c01080132ab5575e1028189035d) (ReplayFast.packedGroup 6 0x441ac8ee11e8208fc0418da286b30cf41f383e510ea1e0447c893f05fe39a43bf877d0f1e1e641ac83530d72463243ac3e50f0245c43cc877d1cd2246a2c8c18d0b2121c600c8011287d21be03f90fa90db008c008815290d3044412c48678a26146c2c5471ba3c611e2226c229061e57521acc35922e2227a1e8c4e50f964a2c38d844d07a1219601b92ae90c3552c87d485b844e2762425d4f906812106377930c9077037493a480384160c240aa4025841e1be401247f1a3c611da3f1c07100e621623efc46f06351f3e10795ec8f875014aa7478b8a26146c2c5867704a91e0646f876ba776484c11389d907d91d0e29085130baa089c6c0474193fa0baa39ed54b04950b66ab182d88e63554c6c04349833e0d2238fc6f524e9199e10b84cb03a5148e37783548a3f0e1c3e587df079e1b0c99742ad855a0cda28cc5e302a907360e685118136466a284cb77149e12ac5b844838a7a52221b5c6470ab50da649c892b0f9e22ba1b3c0130d261a5c79043658e0618521a4c229044e1a6419b42fb893a125c34684da85b72af451e87cf157d075e0b8865526cd05f6660835282ab1be472540ff8a7e1742012cc9b289d008610591611a29006e29c837480270b6c010846d0f86009400d801308de05640aa808109ee075c07f817d06ce21a4476806f245a0bec104873083af0084237815509ee11b40eb95bd06c905561f18013004a0084237815908da13dc482848301ff03fc140836906d646ac902876b069103fe01082db08da11bc27b815506ca0b6c27b80ff0042006c009808102aa0f8c237802502b211b4241d4d3124105560aa80210df211b43e18523004a0da41b591ab092a485415c86d10cf607b417595c7124623dc90c88ea81ff0b6c46b802108de13dc23680ff2b7a0d943a1848286cb004c012815906ca0dac487888b121624440a483f71d4e3b042168ec48907004c012815902fa24841b3c36502920d9c241806f10da0fdc43744839bb635da1b3c36506ce0dac6ba8eaf074a3a9a0bec0210a46144428f83650a320d9c1b58897113622741fb88031aea19dc47894da81ff004c010846f004a056427b846d0a46144428f851906d61e0424181d701fe225c44d814b19622274ae291bb115503fe010846d0f861c7c0a08509128a23b443484e302fa01bc17d87411aee03fc3a845098282008423685092b8a1cf44a5866710d91cf61b58cb1124d14261b2836b1afa46ec28441d7804211bc2418013004a056423687c306d6243c445890b02c61c7c0a08cb102fa2444479873d2b8a075c3a4918112311e0627b8905004211bc3a1c92107c6004c010846f004a056423687c306ca0daca69921503de36746be867729b60e9c3a14453874e3faa0aac9330036055400984528df73974a108d3a82ab055401086e98b0a0962284c06f10f1114e04083e705b7212c497429b8e0644fa0aac50902aa1f8c420801b0dd200841b2801306ce0a6c16d808308a50b6e1f2913107ce0b6c42588ee85b71bec11782da8df7212c47342db9096239c3e1802106ce0dac4a091550f021cfc3c482db129a192423388a102be082c0c0429b8f860084474886507ca44c448388dd01c617a4117829b0f021df43c4879905b61fc4487846d1225142628885190b16245400d836500260d9c3c5415581f2210400d86e900420d94009836701060554474845390e21f0c6d8415590821ba437d8013003603e404187c3004200941b2836b0a12083c489846d08de222c487890b166606043218d7d0e7605543ef95bd08a6244237dc013003603e404187e310ce004c00d80f901061bea3f1c8410dd2234c45e885b10c223043e1802110fe0584104883b11a211b41f088cd11961f8a42dc3e710fe05843e1914711a1212e3e1932c90831ba4420885b109644c443a88810f860d941b38f53074a3d4243ad131118223a48fe88dc90b7210448280210cee1ba41b2836710b644c443a8881919201cc440822f110921d67ab8d31074e3d5242dc8a500e6234a420c84110fe216c44546e980421ba418780130036021443a80210dd20c3c33b90fb118121d601086e906ce0c3c009801b010a0d94438c6771f79219e010885d8cee43ea420c84110ca01b4460484180e601bc43046e98dd22104425c8d3114a1f0c00d851106ca14640098367122a02142c5807310123712420c6e91082212a42dc07110b5212e88d87c306ca0d9ca378db110ca2304036888a90831ba41f38013003602143e186fb265a244a37dc7c306ca0d9ca3746e98dd222941b3836b24c61bec12a894f02c6082c3e180650302245439d87df107625741f18943265e1aec8d8483b8f86451a37dc6e90036004c43a80810dd222941b3836b24c6253c0b187c31076257437d91b9122920ee452836706d6498c3e18021004a0d94009846f122a251c401806f12ae3714ade84290842055475046e98042192c37448099b8e0e8c6e64805874a0ea47fe48038f860d941b3836b1ff23fbc1d28dc88fcb3ee41d28fae8f870c04449478b810a3ef2284c865041e1bec27a85090ff2241c39995bb0f4a23723a1c02108de0094009941302aa13dc42595b88def36ac1ac46e98e06161433c46819d2211ca284c0dd236513e68018d968797354c284420d87523e020ebc18d030e244445695dd2b7a11ca0d7c64b05d1))))) (q (q (q (ReplayFast.packedGroup 6 0x14250813b028b139c274895301be2e6209dc87712a6139c27484ed1786001449a84a102762acc275849f03d607cc6b381451146074a0a2c4e709d611e409c85850f75037e06f80fb0872051423f8d33058a33a20a2cd3d058a33aa09dc4e709d2254c5cc8aef0456037e63a847f18f63ac421c80fa800b139c4a98a150d3a139c2748953173224b449484ed17022bbc2758b9309ba058c0028a59067a2d3c10583010d0e06343a98b170ea2051409d88a702920aa425e90b50fd21e4c06f81e08ea3139c2748b99031a1a1c10584eb1726058c36f84dd1a2a1d44499873a800b13ac27389531726058c2748b9910ee05040c480050602458a002c60f00091d4e07187532379254e274932d12a62566180894a92a74cb4a05849f265a0bb443b86d50d9a1b6c35b860f0cf1128e4d984a31355254655c84a31561128627384e909422e645d184a7171112864a884ad09422e724a8cb8f09462e1a4a5ca2d142524d627384e9122f24345d18b9909562962486c90d14be128c52b490d894a12c45ce4901a1962bba462cd3d059e31ea07dc8a701f6313a453cc2919e60b0c64748a39eb61122435c4e910d6226644c84af28c5226652b84a114a5222628e850f0ba9220e27384e909da2dfc5c084a514a121de27384ed07d121ce0278c9090e3002c988486f8a5a14c4647486b89ce296427390691711218e32386450db22394941485f869a139c380868f120d21761be837b00164242352c63909661a92183c307275121661058ebf02c215749c3862e8fc7082c37a90788853095c04343ff823a10a41ff47ab886e454a034c06929b2256403488c50fc62402034c0690f56161443847ab8f560c5400c801112a51eae11491e30f560064008808104b2157442c8889122e5174486485990ba21dc42c945d10d521764ac806f114e226410794228f57006400882ed12a51cf639292ae85e7417c3888e0105aa252a03fc1630ea901a600c801100d201fc179885f2a9621ba179c2f300d221cc03f88770de21cf412c8065062a0bb411491e310d64ebc42c473d80fe5542179c06900fe144c28d82f30b0e095a179c73d10bd01fe034822910b201fcaea886305e6255a03fc069003200443d5885f00fe21723d5c2ed0cee01a442c844d10c6058412c8065114101a603487ab126921868f183148f571eac03489508f5701a418d87ab060e255a3d5c019002201fc430887c8e53380c71482c51c7101a600c8011010201a2131c161114101a632c878112b2098c03488a310fa179412c8255041e1574176815480d308a401185130a42089c008806f00d2256c7808ee11dde0b1c30d8e5902a605640e581cf0346107c7018efb11063bfc4ae90a71de60dbc3d687ab0e522074957863b05021a742e9495d8a261484a59833f0ba9256e037895b1ee656240a981590396107c71c8283250a11147db495b80de0b141678f651cfa054c0ac81cb083e38a4141928520ba3e424acc2291299098e13190fa92af08a44aacfa91de20b147c74953810209524a8c5130a36161c438494f8422040a4a6cd83245236ba4a5d2a30ae525267478e7d058a39624a3c31d068122de31988b6928b0cfcaa649438bca05524a0c1f103d24dfa49fc0611d6d24f646581d2927723cc0e94937814a16b413d49338f1a0772497d447243d249e07980269247077c0c04921a49a045a48ec0991801246e2bf836711ee06823a3d1a10e8d24661968344922b1854489c6d90d9619e2488c1490602058c487d39906a5242e8ad94548aef0124095843f02b115d62d5852689ff15dc27f8574920f155ca74401380264402482c013286523f600995b684df004c13741078026041a47dc0132aa923e6009950e877b004c1de48f7802654ba387c0130e1d0676009819c91eb004ca5f48f380264772478c013296d23be00994bc91db004ca7848eb802653d2474c013235d239e0098f2091cb004c7be48e3802650c2470c01326c9237e00991e091bb004c64b48db80264fa246bc0131fd123560098f5891a7004c93b48d1802648da466c013216d232e00991ea9193004c8d348c1802644e245ec013225121460098850916b004c86f48b38026434a458c013219922be009905290a7004c42945db8026176a456c0132091009e00980268a4f004c29342d98f3a1e643c4878d05b122ae6f38e1491531a842804375806e47dc1ba48a5aabe3bba441cedf163e19721d6c38707590bc6178830511052286105949c913f0c6441b95f0913b07c4830489b884231da44bc5e52bc1225637894ce91271a34a21488b841e2a9a443c0dd22bd215e37a88568beb17d441f42ad832e0ab2442c03d2b9122066948c5c90ff14e4ab64879841e513a43ac013052e1e0489b43ab8bd20eaa205c5250815215e18693c4907f169c845478f851a4f5a3bfc30d26a11cc6181883e8e330c048834637874e4d4a317c30d26c11536102920a810708ec289851b0106044487d858d04c719dc10ec4f91daa3bc41218d82810708741408083044e1cc210ec8d50106031419c940507ca16c43c0821d127223d442b891b0dde0bfc34184e50bd20d543d087990f361e5c3be928b105a474c8aa8e690a9a1a8c2cd80930c6e18bc1f3875912561c6449e83b88107020c19f88d481071e0419e808304c623d21acc5350b6d020e11d8019044e) (ReplayFast.packedGroup 6 0xa826bac5a30a4d354e00e81729a9707fc23b88a302e61a7c224446188c211e269ec6db038606e46484d338652028407e4d31865207fa694c6ab0d620ec268ec66f0cea0ec2681c6250d3533fe98c847899f70e74933845f215207fa67bc6cf0dc21852679c5db1fb908366d28cf3041a369a679c3a3074a36a2675c5d90d12149a674c8eb0cf1339e2ad88b099cb244c9414cdb8c9619e266ac4d709b623dc9d642fb85f6134a667c45d0761071e36886c70cf106f60e381bd03fd332e32c831a99630e9c9c54ca780ba3b1a64bc53f2b9932460b981fe991f494413e4c8b8252246a63dc5430bb131de47584ec98eb011c0664c6f8cda0202635c45f0739319e96b929e98cb013c2a5930698c3546c2c34bf98b0a095a068c6d501a125ce2e0861492db04a401348a597f222924b3c96d0292052c4b3496d92da05044b94c5b98b6384c2958e1098b714c429b8e5098ab43e49734c4f842a064c0e94c4383de07d409b4c3391621ada616c5e328c930a616482cd1e01308e78090431fb1306e0ce8498982f23dc24a4c0f825a05ca603c3290529300636b849a97f30b3cac44bed9ed63efa5f5cefb1eda0a147e84be98a6e00025ebd2651f4d141601a850497930a242ca909e973b0d7c1b18fb8836b16540da4b9b9d720b3c793491b8c420ada00cc017003200542bc891a962b2c545cd8e4905063e0a5cdc2850512388a249c49311392dfe47b849a866b0cd413f4367869a0d9c1d84b1f90aa460c6b34b159c123c8c1438ee4957f066c0cb802690a713144294aa78e06161489f4a63a67e42ec7024a57842a1b5251ec5552699004e2a18012945f14fca5a4a2d864621524e4c53d2719259643a82a287ff18641ff49618a5a416a4afd27302d210724aec5392281256e0db81fe92b30104250495392a62564762842d1d4d256621084231d59254ea288eca92971bcc9c2907724bd251e05081fe8eeb08141808774927f2b6c49ed35916c124d67808fd7049a37021e0c3c3078216a424c49339faa3ed41d483a31b7e52947df492d9c6a38b41d483a31aaa529471749298c260ec2002c005127d241e0028906919b001449e48cb800a4832462c005276d22d6002959e891f001424748a7800a56b2354c0050d51228e0029388910700148f645c1800a170243bc00527dd21ce002953a90df0014a2f486b800a347241ec00529cd025e00280968f770014a824793800a53aa3a9c0051efd1d4600290e68e1700146bd46e5800a4362119c00504651b7e0028df887fb00141fe4621800a188236dc00524891b5600292488d9b0014466469f800a4962342c005119519b600290d68c1b001441e456d800a19b2276c005116913ae002860c89d3001485944e7800a41c2250c00520e9111e002906c8763001437241ff800a07fa132ce93290907e60029505263907ae00281b720e90786002893f073d03ee28b850f0b1503862a7880080ab0c3c23c4005800a33545e280fb000a33540f580e103c2323c60b842b145e196433b8cdb10de01546358441123d015602a800519aa13b460d83a30f521c44730856c81c303840f0cc23059e3392070c1eb06c6001466a84eb09da323c0f08c6f18aa305c87a8f610856047466d8bc910de091c439802d01c21e9c4218c6b17da11042858bd681c30884385808b00aa088482f88010e16352c0708265052e322cac98c5a82b70a2497140fb8942340c07d8ce7000a335463282cf185a04a40e781f919ee111c024815a83f312842738cff03f2329c0028cd51a0631941678c2d039e13a427580fb19ce359c67d842707622fe414a89470ee50ec62508c6501f6339c68182cf185a04a400283b119a9139e250800519aa340c63282cf139230b20fcc4a11a0631941678c2d01f6339c19186db03f20ba490d43b188864aa207dc2a9076203ea26ec00b242112861d884a1191e0b3460b44a185920b2c62743b1800a0ec466a44818f661f545f543d1850a304a1e3c29504e60d12190c2ff0602273a0fec04102a507ce76683c683d713a427580fb1ace231462141e18c32186c0f08c7a81c316542cb8c7501c2316a0f0ceb118c105168da938c80ff082c03f40df8cee0c6a002c005028a0cfc06f84e912b2037c0028145067e13a4993894a828b037c002849f0dbe1b540fe86cd09d2220c49a86b7042616c42e6828f0546051425295ed14b505165cd8a57232a2c5206fc0df09ce077206fc1e109ce13a45cc8145169e063406f84ed170213ac5c980050dbe07f419f8ba30dde07cc1518b1701c617a4667847f07a207aa0f9c4e7067e2e8c2748b99031a1a1c13083210f1a07ae50a87992495078627380df09d22e6424f86d50d9a13b449a86b7178607ac66741dd8416285206fc4e7000a3ac40a28b4f03ba2e8c76884e917320cfc06f886a83bb139c2748b99031a1a1c2768b8109d62e4c36f84dd142a058c105924b0f421e640f092d50f1a077458b4145800a0cec19c893482770bbc59d400589d213ac0a28d67000a139c4a98b9915de13b409d90d50d3e07ae23f8cca828b001427384e912a62e64577849f0daa1b3427686b7094207ac0a290d5027507ae00286cd0daa127c35b84a11da2051209dc1eb027603842408c8b050e316a09dc685051204ea0f5cc0f17d2301c142847f14c504ee63a847f18f5001627484ed1786)) (q (ReplayFast.packedGroup 6 0x2a3c5558a8727622aba7b0d17b156531ae0028c6b03fd3a460e38e910f253b36766827a92e73a5c068870302120a048988f5724a24fc44b94e9797de33741448c5c996326f49938a3e865332c41a78f5706523d92658c34f04f221dc2d58f60991f2d7c5b28a4b0962447c5af49cd93a22acc5318ab68e1f2d8c3198b6481a3323c068947f1fde0f9c084908b062613c474b89cc81a33fbc3878c8f02120a042ff80f901a232c418d828119ee49f4830832305c941868308c8099630c4c6588265139932c67788fa71b623e747d292690a6e32c27f7c70f07ce042483b8fef211711e418d9318a0f30c9475f507782125424140913117a141d6a348fb481a30264113810b02260f9489880d104f6002c28a839ea0e32fb4a369469074a51f2836cca119ba0a1462e50698aa6195a7f7c837063213c2387cc8f02120a049948d81044e3fbc286851d2a121c3c93e86ff06860c8c17590fb062627345eb4fef991e0f9c08484790502360418d8fef17ae0c8c84490469fdf0d049308278991f0454086811107ce04246c08c8f069a0ca40ff831b1fde2f5a647c1111b0204241408c8f24fa33dc1a1882120d13fbea0d8836991f54246474fe7997a2f341d48cd681a302649528cf301a138be71a8e2d074638ba658c02f196137c66c18ef5074a3bca515cefd1dea0e8c7794a1f8502314483849fb8c1e095a4f8c5c30b9222c472348b38d56167c2ec45f593f6287c4f893b114550426084858504b20444084858504b201ec6f890710bea0424381858505020f941f38609022a527c0868fef17f20bb41878d7b0686554c1a586d51fce3efc5e188b31a7a3fae37d905a9be304242c282590bea18241408d3318a20424381807b022a04340ff8df1061e44c47ab923f07620074752c64902e537c65fc810891b73ea473f82c71f1d1ef674587bd1d0517d6084858504b204242c292831b02089c1f385a705021c0c89f93e727464fc4006866907ca005400e85bd298204542fa8bf9061e0d2c0b9846b02b23fac268845b1be119a6a60870321420cf44898f251b861c3c46b88db0cd12e0659d8b93162e4ec45c041099d4a042412c4509921a1422084d06d02120a041f384790226042c83a831506960d0c0b886d4a0eb184c3058315069e05c432a91e31d7e08cc692506d84aa3a9608881099d4a04247a0c60f04b104261408ea50c220f9403d810920e23d04836810d022a0f9c18a847902e2478c9e4901ea0e332849238beea0db095c0848253281657c2752c1091b0124a67b38fa7050e38aa459c07d00f6237c05388b282130424494913122d524a6084828112523a9489886110c12168c62882271eae4ecc1d8924f062a56c42e4864e9d4b04248988ea49ff300ec72c4ea58b460a049d983e71eae34cc62886110c123fe2494c257021215ec61f4109a26224a41f3927d19ee04241408479062a3a94834c27920c318341a1492982120a0449492a507ce0c8c43084789b3314dc6cc49298212094c1408f571e46182c1f38928a0b74cb45af41098212043ea058bd682130a0412a807d044e4acc04c92a5021e04241f38fe508f1414e33b9542a09707d4152504981424cc2821d59708f140fe917815ca07b193c1754929925211e432a831488c7118c1d845af8b5e149a811d44909ad174e29f85d2a04305c48f1901fa6e607fa1a3c57906ce13b41a34c7d839631f280ec1f908911a5e29c853d28023cfa19bc3370d261a5a80bc50d09cd402e04d83dea01345246124e9d885a3a72803c53f29ee411435886ab10793ffe29f8c609ca3311c27644e9869a0ec42748e509b9f3fd46e783a51ffd400e23c9319208d34c669888769ffb13749124ff98762045423081fe9fdf1c0c03d8f409fd7237c0e945d3916a174a7f4c69f08393d5e2d58f569fcf04b448d4fe591c2176c0ff4fbf8d324d5a7c1c8b50d353e060b881fe9eff25647244f7d8dfe18526d3c1c51b4d065e0cb81ff025a0cda7b5c46b0111354e00a8d529ecb07fc7b0c2e107611d3e0a0874e9eb30cb49a790ec9eaf0cac13c4f558f76444a7a9c70312293d066b795a7073d3c8e0f481fb022d3c8600283a09dcb3afc04b81a09da308540e94ecd8a1a4172762c6d1064e0baa6e3c6ad1b8d3afe089810b03fd3ade2f882970f020d44759c5c30dfe17243558e478c9e0ec26adc9d1028228ea6accd591ab60ea47234eb188da00141ce4eaf89b6135c21a91aa9d5b506c0ff4ea9a65a2a8a753c4791d4b0c8c8f14e959cf60ec2749c6fd0ea531f663e93da9cf7195423c4e458be20a5c3c083510e0623ac1d84e4394761e5454b4d599c8639141d38d589ce710bc4a94e6192a610cc8914137826e009a72bce5d222a254c1618e949ca31a4c29344ffa3aa19442934391872213fa725c51d04f91a06340847a9c9316ec2248e2388b211e2704c3a9074e40248068423201538162a1861c9bf313f427b84691a95379e3dd84489bb7243400346978d2e149a206c8f7081937363dd8dc98d3e444a6e3c6b3076135c66b8842f08623fda6b8cff10866401a6b7c907073d194e3298eab1af20e9475946538ca60ea41d18d708ca735bc1d38ea48c9f194c32785269b5f130c24a4dab91ee36a60ce849a9b4f31340668173012d36962d483b09b2f11ac4514d7b8d5634720eace5d03aa0ea469d4d77ab1e) (q (ReplayFast.packedGroup 6 0x2992596c2b308220ad2534c0f9010608ec65e81a30e4e1c4468783e50bfe1bec93385470ade34ea532c8cb18d61bea429cb7716ce2d24a2986830c72214a524c36b09d129165c08b5e8fa729245328a450fa629a2246ccd5091a2272584cb4916a22cb458493b116a917d62fa8a06948b29140718a64968723848ae4b2796862eb459393b1176d214e3778eb521c91a6e891833928261a6c42984c502a241528b5cb3b142a21645d0516391ee18a28afd0fb119d01d660c8cbd18ba14f403a8bcca01302a48048cf68dd31ba418a448d891a135a7f2c07d069a09c47f245af917a16ba62bc07d115a176c34f846697cb0bb499647278e4e1d7c4428c5717c94576050827ea2b736ec7a4823f1df512be27784ae90fb4c9c43e4f099e12135a8a6d1232652431c14a4a5f8d3e229a257d537095a12bc52f5147ab420a52460c5c90dfe230445891d4816b02d45685141822a04340ff44ff89fe0ec289cc8ef0ad944de38188fc91b34cb446c48a582722292895c259062144a69be82b2a2470f9c04190d698af315c057c037015d446e23980890df642b415b816b08cd44568e78884a20f13e47784adfa65a2b7a881c8ef0b81440619382b4a1f302ec0608026a1eb0c9c4354f81869e133c0df8f8108e543b63558e929f0706547c14a578696295c1a150e7a872414424384d0a1bf4cb457750db82c24e024f3d32d13cd3e0e0f8889d03263e0a39dc1630302147c39d50d9a6064232581d32d16050d5637a8354a1af45ec5774f4b8dde3d2a425c84b069527a6327855a86170c2c18489e8a1a749e420c8fbea19b3f74939839a989f313c1a1491184162442504c309061628227a8cf51048e3712865cf690752368a7f7cc77225528e65548aa3096228e27acc19d092d30060f88c009d2b07b405388ae97db05c47ee836a89371a6424d4807869e22bc01381ff02620baa26ccd5303fd0d1e26b846f09b104260ce952881a300741fc408381a20a040418bed1eba0d1c3818fef02123a541f28f5b100e19e4325864907363ef4a3d8a9a900f0a040418bed01a23d6c403860907ca3a541a387031fde04243378f58900f02a44034f599eb6044c7ae83b111663d640f086369ecb001c55e4e9582220346140808317da0d1c3818fef02123a5430480d10a86381445991590ea60f9479190fb076219247b28a9a913f227c7e7483f856e4572068c28117da034441f50bb93ae0be4549483f9d2a0a040418bed1eba3fbc08483e507ce3c8c96981e11f7a20fa548c2f9152132463368c909d2b0a040418bed1eba554c1a387031fde04241f283e70c12527c08a92511ee2499c50f8e95076219e4176905b06960d0c0c983270d0a1bea810d17b17113a5604183e5021249441a38fef0c96192489895930cde3a52117c22f22a93a56af8824b1eca44425f6ce9517da020c2e483470d56170c3818fef02120f943048f5b1d2643ec94786470c9223ac1cd94dc9d2b04445f6cbed01061aac1a386090b92170c3818fef02120f9479183b10c8e1924475839b002243eca8094dc97db020c2e485c3068e1c0c7f781090c12529c50f8d7b19d1201e4038c24913322645cc8b890952296251fcac3153228fc0d8c6f5036118de87d8fbd15350d1e1f3828101060d1c2a188b30c6e1824041834f0c223a521a3c34720423fbc0848265063649a21a3c63720423fbc041828117da3d7408483e5068e3ef49a6839b0caa55725f6c0830dfe170c2e486ab069e020c08483e50c120d1c1d88fbd27c2193a44fcdbb074e3eea31bc1090c6e20dc8108fef010617fc07c83191f4a3bc42988db1005e3d0c5f694971eb6381444f463781060f9c35590211fde042418c86ff021220dc04180f91b6249a47d28ef1005e32e423c844b0c6e3e7422e8609076142de32684e88ca319442ad449b8936127421a9112a167057c97c91b113a142460b188a09f1f3e6c7cf8fa31f1e3e8444d8ef0a11738e478082831ee5408608880830c120454086808307ce287c845850f2122408423c50918106042492888372262564c848508b81060424a53861107ce287c7f7828111660ec4845861d08f2195444f5091862e57c2845c5c30c9e273418c824aa0ef3bcc7db82c51f2141c61a681fea0d3436c6d950619c5a3bcc1418f689fdf183c0414e25850a0a2471241d783ae11e2632c8af06312fb61238c6492e7176c4579068917f19b49de46698b5609e2076c9d10efe2ada068c2150695020e08483e507ce03443818fef010603b433486150bda044c088834f050251fca35897317da0e9c41fd0fb068f45ec55140ed81060344381828101da026489f93f10c29020e0688fef0c960d3c1f281090502182c2bc883f1b0204440899149068e3bac05d80c1037641c475f88af010622fa7f7c0d10e060f9408482810cd204440898fef19ee44fc30a85ed27ae51fca3590fb12e62fb41d38a9a9fdf042433482810226044406883e5229215e441f906d1dd641c433b911109e10d1e2bf870328b60d1a41fc28101a219a4305883e92e725cca564eeba21a25ce99e81e0907f19ac381822725660d9c2e085ab190119a66c080ed92e603b411380d10e060f9c1409329227e18542f5883f27e24f9c9d18215001a19a41a540ed81a20a040768e971fdd384670882871dd503b678180ed1ead3fbe30585c09ecb) (ReplayFast.packedGroup 6 0x3b4482e849f21ce3d92196c1db0e0606c403a834f1ee2182487a875283b70c6c0d8c32d00ea0c3c23c91e300ea448c0ed8293065a0c3c23c86550222031405482ed069e08a412c858108221bfc30688f1067613fc623849f000e29645a781b1174110460ed9123065a01d4187847902e203141a790790689076e03a834f091a0cb4187847902e2448c20885cd23c608a40ed9140891b3d04208c075065a0c3c1a79123280a104493e848d00f601f408a810d052a201c0508eac8aeb00d495a448d84b21046891940500ea0cb4187834f0af6160430582950c261c6c16f86210aea0ec2196c9fb06590d1e9ec88e8865b0bc42c28ce485e333fc03a423da292097a076cff11ff60e946e5407580ea03b48b590472659076e46f88e1068903b603a832d17f101d6076883701da01d417887f280eb01d40ed91230b9a1bfc47786b7047a15fc2bc80c50cd644ec804860b09d908f603a81db0cd615fc2bc91230b9a501411e860b1e4613b211ec07501da076c89185cd0479076e89185cd0dfe0cb448a40ed90a6044407641b390fa233a076c34703b606cc2ae832d220e03b455b8641151d0e2e19d827e868f076c0d9860b1e46448c03a85cd280a440a0edc1b3224601d419691310c16076c2e686ff11760a520edd5090b9a0a5419d889a8367448c03a85cd0dfe0cb430a8cf724fa53040d9811124d2244c208926d0226448c06180bd018a173423d84790676176c0ed94ad08ae005c6d78ee4836701d437f91230b9a44fc30a94c124fa0cb448981b32652173419d81db295a0054a0a829483b74d9c85041b3865a01d437f91230b9a18542f5891324fa33dc89f811506760cfcab787d280eb0d1c03a8836810704c40ff407583b60e2c32b810b0226182c3ca83470bea0f9489180c3017a031404180f90cd645242bf8579015201d436b8a490fe61f4436b90bb138e1c0c24688f714d224340fc8473226a11243fa81390e9206cc5224075a176452405485c11572402403a8139219e28da1c5c65703b6182c3ca83470e060f94891857f0af20314532866b07161702534c46b0bb6297c233438b8fa20bc447b848d22b60c241c54a659832090c5e64a498af21c0ca98910d03c2192400c889c948b26f451bc2f9146d0d1e3ca8657065a441c1a391228f2b044432bc795106e195c429c32d220e0d223cad12303b6195c30794050c26182c335836710a629148ac887b04c21e5418490bb1c862ae23caca1513fe286c3ca89c0948b076c32b860b1e46184c891860f280a19ac1b385c1068a504c4eac0e5228d214e89881db0afe195c1f285790c163c8c2e087d12246183ca0288f70c2619ac1b3832d10a6504c07289d513f316ac14a49d5a322448a429c48d10a611ac44c8fa290d32a444ea46578cae21a441b42f785ee27da434c1db0bea195c11ed123052a19ac89887030c1621a492d8c19047a317246bc30905ee27e232bc1db25720cb42fa9123052a076c89883e50c26182c08a810d0b7a22eca84956b052a32e492888692b4209fc2a98657067246947bf48bb8cd632e4434c3b124a256822fac60f03b50d269968ab283b7076c0889123018a02a41968d7f1566356c55c90cf14750d1e06295aa83b7076c8918339068e49f41a4832d0dd221a2208c87d22bd0d1e1a38349065a35fc89185f503b50d260ed832d0692104493e86e9106d104641b832d04961fcc89185cb0b8a23ac1a683e50c1210442ad88d68fe70bbc45d419b803a066c3f946e98e0619e22fac3390be90d2689181db06721ba419681db2246092c032834d0692301c08a810d216607fa1a4c1db22460ce41a6832d0b8a172c1f2860908220dac46b83491bb6233a46bc70311d613a2208c7031d21076e208883703b5226e928827e83b71044196824b265a076a434c32d1afe17d2429d32d14891f4e9288f71010a11e4336935d24ae0682393c4b116c91ba6196824b0beb20dcad54411a2460d1c20880c5068910463818615227e448c14a8345282a0854928914c868f448c2e585c50e060cb41a38d7f19d222ec1778956868f0cb489185cb0b8a1c0ca538ce8865b4aac188886922460cb4955833b0622096419691230dfe173489f8615280a04540868315052a0d1c863432da5560cb4088912a83b72a4c5628ac303b62a62196c3e7065a1ba4188432d8622094c19683e522460a542de810d022a33dca02913100ca2f9418a92830bba17ac5a181ff02be0d1c19c8fe50e4e17d43e993cd0dde2c9a1a3d129282a354c235845b23d2151446b432d8822448c2e5861d0622094c0328be5068a0c541f28727068e11ac30483e50cde0d34a4f82531a3a0454086832d0d2631ac88d434797ca019439383150cde448ca4f85cb08e627141a3885303fa1bec856844890a71c0c011919714910d1e18a866f0e060d1c30490ae8e4f2ddc5038f4b149d104689183e5062a1044235833922622f942fa8b0904162e045bb8b3525122db2208d123062a0ce418885b117ca0bb423988530c12448c19c821507ca2cb433787030cb2068c2e5861d293e01f403d82530476020c2ff80f9021a2994534888321c2343c65e8727003a008c09584110e220fe447285470ade33bc69f8c831a56226c69b4a69842a24ec76885251f0529960869123067208541f28b2d0e0619642e5861d293e094c0df81cf14d2)))) (q (q (ReplayFast.packedGroup 6 0x254e2f6855a891b53244a9843109193b265c28b1316fa4ec459b4e9fa4260fa269bc6dd0d9e19e25c0cee31dd92b865388ae30ace2b8228ccd370529021692885191ee2021c08a8085294e2e043428c5d19720b2c6704b818a323dc40dc81fc94932c9c7d240858a3201047b881fd010e021402d94a706360c4432581b9170114667568e9f0cde0c4428c92552526143c0438115069e4d049b9866c90d352c45ac45199d92019428c8a4910d241448568d5a9ecb43fc28e95749ab7076c46d486990d22cdc1318a0e94930c4428ccec9010e3ab452482ed1ab60f8c27b9439155a2e2c5be8a0f16b215a428c4d5b85da0d3c08a810d149211cc0b891411ab64144a1c84891bfe3e042694a5f8926297a764cec91e9728dc7564ec99d923b961888eac9d933a7c2378ec91dca3ab2764c0871d3e0d3c2378a4907d23dc4235811500ba52b41d0851712923b2416e82b91a3a0ccc68c4f41856e2522772c2ed20b633dc1f283a31ad73a0c6b58fc09d93292403295a90496057c55989d1156a0c049bd4131826204b483882b49d6b0c6c756cc290e9d3a7e524858f19ee2c9e5938f89156a159455b4e478b4a0f12721c3231b01275e99689d699cb1bf433c4b09a68e33945844da59406050452645a58b4a3692562c28115892e061a78b809bb700ec01b8dea98ab165c62a4dcb82823a22614cc291cb236be1658e8e9ad70b3c77a4d5d9dee0b3c7424d5b971245e45c54d3fa0a210644a44cf799ee3bf25c0cb8105d534de1358344970301045c0844e9a6704ac0fe4d2b865a0ae2182ca73060a27822c4c589294533fe3a9831099ef3a2c1678fd699e70d3c32588b4929322944a44cef8b1603fa672d3471ad610bc8184b3196d2280c586887d166133569d28318986b0f4c61a926699630d3c7234c83941e0c245564b2d807a2cb22c5c5150a1a162a61cd32d16e52fb623791e8976f0174a56451984161462531caf313c2298c5774bad8db21b4c31488dc958b24dc6c04a938e1242ba203c407182d235e9968a93158a436c4eb486991ae21a25c0c2150d092d9e50f8d2896ab2c4c5c58b3710fa283a5a8c53f0b161454a514b498a2e107259ace2d00663a02596c0371c052c9e54d8b630ace2d82504ca091ab92c2680c843120292aee77a8ed52ba61e9a54ccef315230b3c7db4a698a16546a532c51d2ac9292600c808690771bbc41d4a458c421d1a009c76b00250d9e38183668fc70c343f1487d841621f251bc25301bd27e69f08cf287a314dc1e8426f8a1a09ba48ac30d2795216e42d88f48f2b1be43ca490d806e40ca468c76b11a121463b5885091fb189488048e9807a49aa473c28f1a65233e242843b0a1a0f1400e850f083522ee2e485c3003201a42934237844208da44dc0311fc121f62f295708123088c048475584161d52429c01907d11fd600c93448f171e2caa847f3850e4c023e9c289213d1e562b494c28e9f39fc77882cf1f511d2672c8e71050637aa3a3c5cb003201a447288bd0ab517d67798fb5051238b22d7ce591d1a0a246f5430b86163a7a1f3c01900d216ba1f2cfb71de60b3c74042f79f220b14779420193a22adc5578857147500661f3801883b7496c0d8c30905ed01d65b28b63149628045ae82010e9d00660ed870322460f942e680750c960d3c3068019036217d489f82e506760bb43a38749018602f417590fb036622ba3a4d12300ea06c400c81db0c960f942e6834f0c1a1c0c2fa913f06761d243a3d3412ade02121f2d1230e8e0a4c1f2478f915e0baa1f2c1db00ea0f9432580190e934ca417543e58e8e17d403a81db0c961c0c1a783e50c121d4c3a485170f1e2fb48a0478f9f0624623a4c74905da01d40d8801903b617d43a3864b26820f9404280412246172c94992671fd51d2603a80192baa076a3a3c5f500ea076c32580190e0606c489183e5298244fc30a82e52b2a07b40fa817102da1d1c99494130f1e3b223a3cfdd010a495402082ed1fd517d630781db00ea192c00c91230bea030c05e867709d517d603a85f503b61c0c30587530362448c9949251052a44c4ad0469b86020bfc4eb45f583b601d400c905289d70b9c9ec88ae85e349cc2c6401989d60bc40ed870300ea0d3c3259123018a042c05e8229018622bc08981ff0262232400c861524da44fca60811101520f940d88325026221540d084951226127c17690fb281e4cb46588a8b15760e1454c874718710066381860b00320ec2275c2f103b61c0c27586150bd6448c89f8075298217d41f281b1069e0cb48a68657042a003400a801d02a60d146b794ed21f63c9454d8d5b0ca513ae03a81db0c961c0c1788229069e13aa2fac1db0e060bc403a864b03620d3c89185f5227e18542f592510caf0a54196827e8beb1c0c11484eb91fa448c305857f076218844fc8526891b1094739901283b701d40ed8cfe865b0c8c14a42f180ea0d3c89185c5091a1c0c17880bd0452030c45785cb0c9e0cb2246d12305e201d405e8229018622bc2e585c50c9e06c4aae432d8c123afca9c83b085e3448c03a832d0c1e171411482f10b96193c3744411a6520ba2178c2f1065b448c2e5807504521714327834f03b60cb4473862509d50cb689181b100ea076c38182ed0b9617142e68229069e0cb4969860921f618843a9832721ea0d14826800f0d36) (ReplayFast.packedGroup 6 0x3d3c11f8dc093630a4c4d851dd88d2485a4d8d18d23ba1c0429f89b11e461aac8e949b1a31a477438085c70a7e01a435586770c0e26a66588314922b26c448a89a8a3bb46348ee91eb81fe19dcaa251e5aa8a03fa8f0c10b24a54776149918d07e63c8c8edc6770c0e53dc2a98d28a3a719dc41e51cfab324b7243ac875053d46fe2d8833f229946f631c8aa8a37713dc24644638f76118a8dcc2191ebd46d67d78fb708463ec28d9d2132b1a0fb28d7d15707121dba4afc5171ace257a8d5c6f90e31469e12c831aa34b4f6c61cd42f024e049475f4a4f98724cb452751a1a22e35cc28b8b7ea337115c20c51979e024b8c7db4851a2ae2144a46829ea32b0bac1885191920a22c431446e38dc638028c6d0fb04b22a6a8c0c1ed064a0baa8b5cefb25c63ec204fc09f07f13f761a7839b219a1e4c7ee839d0a2e017c199515f85ba0b7c587c333113a07fa527cb0f232a293a1ccc47908720e642334927869e478c9e483d90c4103be0778926a2b322d4a4d83b0a29b2d845259195161519461cb865081a3105488980d127352a262f285e3151144b62f28848a03311b418d4c9d801a327280ac5530d51118ea8a848708c6405278ac7f10631300e601842718210cce0ff83331fd1188e34686229bbf120c29d853120312a966ef912d1e292a361268dd2950b2a344e78aa510fa2a12815d0f11bbe09346eb50158f76445a807d3e524f53c5ea6f8f169e2b3c5478e4f17a01e108c80c4ddf9e72540c78b4dd7a0624054213902a9ba7377c6e984231bad451e50a9393167500860b08020a263065424b4abda65a2af2896c42d08423cd2773c08f1dcd409636886d90dba13fa806c5a12a5104c609882b686630294198827e8b5316a48644ecf9f02136a755cecf225a3b0c2138eaa9bb33764812900d074e40625a0c30305de2d025d1cab32b3a2ab2257c4af2b662e8a698c09507bd33a67d38f9b1de2056c7154a8f87b607824a3cfb11b760e947dd48ed9e8a015c7d54805813a251a3f3d3b31a610d9e094886a80a7006403480530e0e0d9c40287e70b8a172c6748a8e8fcf20143f3836700a600640348a8f07c2182412e913111da0dac89ac1a903b544c61b3880504ba014c1f08707151e11b43f38f5d073619e43258fbd22212a3e1b3825d151d35260ed81a91f79333e1cd839d0a2a3522402c36704ba2012404c46d0739201602983e1100a1f9c1b387070c2a20247de4a8f9dba1f9a404d411035211b441b480586ce097419087e786ce35fc12e94971535114e229880510111f8e21686a1199d0d9e3f1866b0fce182c2c281db069e57540d7816906cd1f9e3f1858500a611b400c83e12a6236c4a3794fa8fc709543f3855d003208744bc8ab713a22a6c23b806f26321f8c5475123a08e4c6423b511b8fc62b42883c8f12141123e22c848e8fcf502c02983e1043a095400c8979156e274454d8aab08d21f9c55751038e0615fe00c80b5a7421852029c57f016a1c0c66d857f04ba17fc0ed8fa51f3636c47a19269292e014a6d3c39708e52cfe06780cd002a369a4ebcb3f05f2286a4bdd3c113bd235e9968a7c909f28ec05689788aff02d42bf834f2baa192c0d781690c160d9e381801900d20d9c435457f816a16142bf81db197115fe30580b50b0a19ac0ed857f0af2006403484ed220e25ec75489d700de235a2d2c5a5218105be0b7884ea17711ac805cde7242d3fce71a83a91aa902d680180b49bab02548054ccfa17620c205ac0b5292e333a6e2c01912f1333e05a825d24d22a6a05ac60f016929b600c8996816b02d412e9269129525ee996897a9297525c75440b584aa02d2427c0f3284902d605a847b083e0a0400c85ff109e0faca3783d31f3636c47d394871f3d213e23c93190aba00644a540b5816a182c3098a6d1f3632e47a18fa71c5611ec23c8ccf083e112c90994fd21ee51bc4278f9c816b371423c93190169371600c8bd192d236c2536c2550032542423c9107263229b42788bd1242653f4a378ea8816b2bcc57780b513c1333e22589291eae333c7cd8db11e863e9ca378f9d109e572a229cff308a6371239cc5970e71252ea7d8b2f16c628044a58b5e94db25a45364a9795662ae451d8dd5152d3a560fa8e94a203027c0ff50e78d1e0d0286dc55b09d1014e0188052a19f45ec53e50b7803201a496e90b7152942ee8438358956349e41a244a5956628ec55884a5000d42ce04b80ca9ba357540ed4d6d9ba20b3c6b6509f80160e82848c5412a5541e695b822c960b15a458250719aaa00260048db89e67294c05689a69dd3020c15b4e1ba3ca0f7a70cc3a129c249026a8c01907d5297e72183408edb3ba470682871e65093e52f81fe83534c641cd8fdd0ab20ba20b2c16503521db2121ce191aa2093c1218e1a9c7f36fc6c182891aa9386671f8d57048e3862829c083057540ce105944ea0270b047774fe981060ae27bad35515692e0626b8fe908912b0ea27835b0dea2eea419c66d01ed0b0e4198b8105860b3c7ba4ac195822b0a804c00716bd3e0e7c183a08757082c1d54ffb916a03fa7f5d4ed19cf311c6734fe5970a42445074fe1800e2bf27c8c14b029227027c4c2dd064a07fa7c1d0ef120d3e060e481bf03fd3dfe0ce849c9ee307140dd81fe9ddb0d3c04192229dc70ae49b7886a825b009c041c12d0105)) (q (ReplayFast.packedGroup 6 0xce4057830f05420c940eb8f84864b0d3c8a0954911bd075e0b481d685430c3c1a7806505da04e40dc914102be0a8419287550c5e500a192ca1910da18cc50d42a180ca2804150862f16f10a86500820b23ce05e2057c125067202cc0578a65056902be189814d062a196414781250346044407c823b05760a0415082c31a76351472e92a1101e20443958767110a02bc45542a185760c946618313029a04940dc8315021a045403d82a0864b02cc189814d0502049418a8659021a045408884830476552488a81a301f2111c43988ad083e022c394837520ed0a866cb8872824b02cc1a2834d029a0c4c150812505ba0c948a0412581660c4c0a6807d022a04340928948854302cc1a2834d0626053403e8115021a04944a48a651dd104960a981250942505c36e86cf03f90536150814d06260aec42c883310be0c3c19c82b30df520ce1898859029a01040ac883310fb11bc1f9486d9f6e3f041d18fd690670c541a7883285430534189823b01660a0442f8659061e445442c88330541217e0a683130166216418a834f067220cc42f894890674894268c1c3037219b20a6c31301663ff40a6830f10b20a862688948829b0a84436828f069a0c4c7fe80b310b24b5c18a887511321b64369939f2302449c16e887d029a20cc9a54899869a101c1a691e31f7e11e423b84f7201521f61ee81ff09fa0fca43ac4fb0e1121b6059834490c3431c1ef44d194ca0ada150c28f09a20a8242fca650571075e0eb84cb14ca11dc15c91e290b3003c9bc44839bbe120c78e852d1e3113469859334849f116c22c824e846f023c11b449d971a283c42c8b36880f0b7c19383b085770c4c5db84070626017415d91eb05760c4c02e80b325f60e84235839f269a4b14aa48085061e568c33a84072b1a03e411d82810b6204441e9849d09a2068c46f91411a1e2d5465e8c0300022a92268c31325f64d3402e839f022a03ac0fe449d89a237fc42f849c85770c4c20380b305760f8c97d926685770c4c05984070576117c22e831300ba4bec532839f01d6045418a8709069e2c3c175485f8dae4502404cefb1cf23ec232dc34d0565173e73c8fb2880f0c4c02e8081008202cc03292fb07e646cc96283a109ee11a4236848d141e2d644d38b13171a2e2c10480db0bca242a199c26d10e90aee97d92c283fb0d141a6891881670c4c0428407061e07f415d80b30cb6043408a807d06760cfc8948332880f07f415d8313010a01f405986d90cb60c549038219232204341f1936f0dc20cec19f8fe90667505c37d41fd85760c4c042807b295a02ce199866f0626021415d807b01660f8c4048d2908de5634187865b0b62044427b833f011232f45aa887d16120e8c5fe40b38cb602cc199866f06260214694855b057601f435a833f0b9e07f4203844883fb416401181fc8b9f07dc239808908ce101e95e86fa81670c4c04282bb2b1a0ccc187823b01f20a042d8811107d20f4c6bd834d197a343c14786b5067e101c20f846b2586145c15a80b3182231741628bf4816700dc1bb87b10e5a1d9c05992e7110a3b9a203cc01197a11cc044889908ae39845aa4333880e0ccc380865b067e293c114886d0df5101e15d8d6f066711e4199822910c10aee32d8313010a0aec1f98407061e11b423785cf07da13f41ee833b067e022489486fa8b9f155c96144078626173c32d82bb07e62edc36585dd00d216c417683ed09ee17dc46e83d5067e0c547fe9567124e217c22484071ace1bea42fca0f1716082c30142bb8626021432d80690b8e173c1f9894511d60c3c23682bb198634a215dc05d2586020428b885f001e010415d8948928b0fcc3808069149d196e4a291bf240a474c1898085061e16c41f1920b26de11b4370821908de043427b8b311dd2524432d8e56a4170a3c98551d3928a0c4c042823b0cb20a0433791d2a37f3a7c8df5205a46246fa8e9d1151a5125161898085128a1b648e9920500fa01ec18a9207043246441f1936f2832086437086d9021a201c00e833b067e3fa40a98948a40f11e493191e306762152902d1bf266a25128c8c0e90ed601f403d930b062a09b44034945928a1c0419f8a4f045221b44a44a4f8b8e173c35589a8928b0fcc189958d0b620bb40888333128a293a199c5c70b9e0cca82cc5cf20b2113c8c851fd80d2441447c51eb87c6202288acc19197a335c62e8ce1222a25826b7cd6f0625474e1898bb7236646fa6b7d2ef0e02017435583e31add3c8e22f847893633f04a728dc086270c4c8f58f2306270c4c4d88fbd234e19d47f391d304320f8c236880907361e4c00a801701ce001497d885f0d1a504c0d051d384b243ec7b04ff39fe638b2791c3130a7e0a4c79186ab0d62474a8caccb10621194e3298dd890fb291c4e08a5b10fa290a329c2cf0ca50de61cb847886270c4c33b83132a8a0de4189853f0c0e551403483338d561ac44d4431393623ef48d3831304b219d433783f325f629941f684fd269a0f641ed8311232a1d4c1a78332923307fc48c83b0a19b478c8664313851e26c42e785c70d6a1aac358833f07e60fb48ab831308de022423681d50832096487d848d15590c4e0348fbd293632c412c831290a3455c42851e5a9c203c407a839c87330e6423d518da9963f3a428c8510a164db24d8d18d0cee26c48f251ed9e02) (q (ReplayFast.packedGroup 6 0xabc12c8d6726520224aa080750e361dfc04482ed14c6360452f834b1eae1a7439890228eff563436c82eb14be298a38dc01904320f8c7af954504f6360400c84691bfd01d61579541062a09646b380750efe0064aa286570e351dfe00c8e9e8e63127c99690251f1901d612c82af1ace0a5426e9541062a418c994855d00320f8c8dc88d3221a16f4aa2827f0cae0bac31e8bc5230601d4398894717511cc6398877f13813a9e2d5827a98c314fc0578c609acf0abc582c1cb234923268ee8476855f232412c8019160a0abc29f90070d564f442b642af960a232412c82af1ace19dc0f9821506820c5475382ed1b023e4a6b3d2d304321c046b383410d1e4cea6b3c4cd03a52c1646482590032476c464833b04b20abc9948019052a473c46983e90cee484c14a80192afe551418a827f002a007469591e305d64a6c36c95e691a70a5419d9329003208648dc8701022e431c07289d504fe15b4286883c91930abc99492d31192295c1a581e703a613dc0f948c984b20abc36f932900320a544648215249e21ec19c80e513aa09fc863856d2a89232612c82af0dbe0d1419689488e8319dc12c42af84b20abc46480190cee11e4abf87410629232610c83e31662452400c86770f1655fcaa29007062a4324a0788c908ee1d060b887409193086423488c90e021324992889302164072464c34326c60d2c8c18449018202ec87c8d67115e1a7c76280e927664462157c259003219dcabf878b017a030c18a88af055e11e43a0d1e326e63afa157c0bd018600643c58677062a22bc146930b052603141f188c9068a1c0410c8019021613dc157874091930f8c10c80bd018622bc1468ec5055a2324469940f1f12478c5824f939f262bca7efc6c31fbd409600c8b9f23562852811c9fd29da39da80fc36328ed4036aa3905ca017150c057417380c205ca802c047229646dc99b850b08d23c827f7c00b2a013f8e37c87549b0b21742348d849f27006456d89e115e23de61058e1106a50cbe16e832e9dc7478c0b8832f865e07fa157c2dd01063b8c157901e9e7f2ea42da8ba49e7b4b741c4833b15253cee27b94389e3b123478dcfbd16b1339e22d8dc895df001c5774b338a6614ac7eb4a058d6e27f467349f5966628140b389f49e3308540f94ac1a21e15ca46ec8dd15823aa278bc32310d93c1629b947523e13bae48383a09dd32a6c55b8ab5155e53445554335814222742d583349583237456045bf8b2e16fa773c0eb10a519962b286649d9700642c74e9795de4f1c56846978d2e3c6a142cf791e220a148024d018bfa34a25f0cbe11a013a469fe93e29d07439c35b4e73891a40826ecce5f14e1362e8bd8afc865f02841978e4b1fd135668f291ae8b7f14cc2df908720fd2dcea568fbc928f51b44a386a113612c16a98825895c345ec80d4a7f8a2a4d32248d2ff15c229fc582420d9b1608341418d588267114c6c582cb1bb1028e09980a283e700645b940a3814612440f94e6d9abe0f2c1d38b149cc3397479d85331e793976298852d0a563cfa34ad279221209f434a84949caf143c82e4e259e6e40c41628fe291bb4cb446e4e118aca3c125bac5430baa4f4453495010b42002c91e4b73a7f2045a46ecb7316ea23725b9c56b0ace2dca6f1c8c926512b069968ac09abf357c7088e251abd36466f18d79059e36426ffcaeb15e62b6c57894d115cd2dd62b48b749bf33f647cb82c71d19377e27483669baf072ca174dd383f24e5c20e4d9780d21e3a6bdccfb10ed35d600389ac95a7001c56949e9a8e23bf248dc5c90b8627a40f848339ad220cc6e048f3989a23ca32dc65b123535be7448f93058e3f4a1e0c3c1092d0dae304836b1175358621684211f9935360dc81529313036c07189889a8b3efc16f90ae9757137c27184e5175534ee64e83c2896312c44d948f3808a056209bc8f3026d343e314874689b309fc8ae809d09b1128e25189ac8ab70ec42ad88f69887135c811916286e73f242138fd286e30dc41b949f19e2e375a151c2a3188625922cdc59b240107c61a789f083d707c40f5465f848a197a587d2cd23f919463638b0e8bc3531c24f85e08bef17dc32843318b5a0cc267dca1f1d2d146e28d913684df1dac13749198b4e24624b6c22912d92ff61138d74926301a400c893097eb11bc6fc4bbb80ba33ea5bcd4791fdd2cc62aa8eea963734dc74849f18dfe27c20f5c1e303d52c3e36990f48937067c24d426385f2098a2f0c36d1ce5177e2ef85e110012c26378906e83af075c28791169603178c58d4a8d8872466a527d32d160126ae9968aca92c705440a7802692c32a948158a8d1e2d2516acc893692330a749d9490ba01a4404aab465f8cbe258246ed32d17752266364902486e300dc1b8487d9ba643c2231c43d08c521b604182b2832311fc4d540a78322029a42fc34f05be22d2419c2cf1b0520466a78d4d059e3582407c9631d951fc6aed83448f0f11bc1bd4313815e0c4c2a1887d06f518be9b981d286270c4caa280ff0c0e2512189c31306350dd66b48e8b074e3a0a189c313015d0c9673682cf1da90c4ea4f82588577462c05742a19f923a242158fd2824b04947e741d79ae606548d0414d9b8236ec2118db8824b36ec77d87871f7502be1898a37062602bc04240b38fe20c52057c313029a044415d80b3024a) (ReplayFast.packedGroup 6 0x23bc47d82b112521d5657589e100fe2bc231ecde90272072c31e846928162f5c343caf315d62cac4f0463d83960cf438084cd02723274a05818d12523c0c35b418da8162bcc4f08aed15ae2ba437a8635041613840c68687125e0d5c3aa8bbf15a21e640ef863d240527d65b089f51fc62802600d0e1228221625fec03525923e4a5fbc035005e35525f0cf0312320ec25aac677200d2d0e95791d918252cae0b186f50ea92b9e0fa8e1a958f04443988c651d7d2a9646f8084952b19b491281d293af457c0984973a15a49e491348e39e0653b23a9c7531d490fa66a883e890a7384443c480986124cb23a2c30906b51bde105863f061a2efa349c16329251786104806f0dea0c34a7992748a3f0374858851f0e5d171e03d80848b573a9c1d84575887202220acc01100460562282d49f015d105615982b5003a392a209d3a312910eb61f195a48757111c6a688a285630bfc18089d08173374476e4001810a01f405c858320ba000200fd44d112d000600f80010aba0c041d582b107590fde90989ec875b1be437b401f803e077610981dc8757006450b42b18bba1794ac689ec84e70c0450a40ff997a2fdc631947319490006158808504a602e42c18273022208ec07c8001011603fc77842b18756105415886e125be579a158c08504760eb412980b90afa160c139807d00f604441d5841507ee39e41139213022a043400f82b10be62d0c68c86d9083e11cc62b845b193a36721fbc0f91c7a00d415883d51fda1414395876507ee08b2158c2272bce02942d68a95239e0e2401388eb0d260ac42094415875a089c1d5808524260f2412980b90afa160c139811100f6006407c94ad2b4654f42ba8cbd1c7a3fb4276803529de10547fa4575aa7a02e4ad1808500f652b4088857d04a608ec44287650e5615d45fb8671269a0cd48a0457581f214147cf441594ca2ff21d6c08504a63bc21d5c01f10a503fe1fb83ad0aea3882000c0f9010a08ec08883ab022a043477883f7075a32947108f7b088e000407f88ad0346107ca9343ad992638aa1d5cef1075a0fdc64983aa87ef14ec29e8ff6875b3dec1678e74875739041678dee84e7044400c82812be2100c5eb426fa8120a52131cf9b1cf23bc2087cf111cf23fc207fce790a763ddc6498e3c81730064aa2808504a603fc05c853f29ee181c2e88553197234a205cc0ff010a006400f83e924260454086811101720a0495c95512afe01ec03e8253052a043c1ea80a507124b7c0138c3d12e63cf2087c3c901f23e9c7cd8ef11c563e7c01e94ee81ff007c0428253200502e60428019003e0444aa294a304a6298c8018bd6803f006400f954501fe528c05c40ff8032007c042828107c64ae4129823b1ca6502c069cf9b1de23e8c7d4842d1cf1007e1f192b9021a04440428253043201ec03e823b0aba019400c80f90afa160c382801f044e09842de846d01a60a04729846f0cd636ac147869704c6164c28e85ab04e6169c13784150b821d4c0878cbd01fe082c6018d410bc22a945f081391e0a000417c84b3238a2caa131c57d0b060a3c2de82271b5623ec13183ab06a20d3c370834d04fe007420b865b0c510eae00c83b110de4dbc314944b11c5098e36986d706561894ac695d509b103fe00c8b5916fa283c59b8b8b0e8a2e12069c08504a60434088807d01a633ec10c846f11063ab2069c01f003202142c183e3262a15f423685bd044e4ae403d807d1ca611bc6d58adb15ce2ba45758aed070e3cec1fb8d731f71007e042930b0e0a160c2be83e30222094c2ae8065003211bc236866b04c616c407f85a107f24aec3e880d31a02007c64e8cb10032043c1d58b5481ff03fc23683e326161574032810f942228044f683ad141903fe032808504a604441f192b90afa1c14985846f08da098c2d8866b0032394c11d810f050203fc35585c7067e17f46808089229a3a4c76483ab82920c0461540ff8b62006407c80ff1ff629946798cbd180210545aa8aa518062f8429e80011926275c2598caa821f4c2c00c94a30bae52546798b67021d098e6c0829515b627845638ae715d20eac575410f84c62b4205cc0190b1e094c088810f022200642c78253257208ec07c8dff101211dc98c90471f4e3e7c71580b91de1202600c858f0476107c81583e31ca6202482c86a120494166a058f9f1c563bc42ca8f04a0573ed473c8efea04b3edc73c8f009bff00642c782530aba019408883e30b7a0a5400c8dff15e6278498c911aa0471c0c05a501d80324e8280bc5552af519ce33986130b1d108621089c89f2700d41164079805e01e27c6c7bb09fe10727bac4f71aa2394a0b9c45f02e53b162e680ae9b6b017491248c18bee230253cc96914f236d274fc5f711ed3826745824d1ad1359e7018d55049a38d2248c969092236f2550c969129927c65548a9d094e2a8243ec87d1c1227c2630c06f10f92ea6994811701d221da4eacf7514e52486a408fb491a7039c490477f9f6e37041d48fd68e833f8c52747318e8201d238dcfe316c101fe37c807e8e171b24acd4075855e006412c906318c20abc12c8d6720c64ca49698075042a1c2c9278f5f1a32039439881f300321c6caa2910d04f636045748af315b618d44d8473184b2359c03a924f01ca08547af8019052a0ce44ea827f282a145480b4075862a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc0888c6e83c306a40f08c6b000a145c2ab85590aaa07d4085809517c20e7446282b504b6115c01f82a28c7b163c45f94968c6f01d426684fd0c36074c0c7833d067e034438084ef0d3a068c23686370c7a02146e7845301da3c3c2c583ab190212f43f687ad102e2724343c3d11eed18f638084cd078611b431b818f01a252c42c1857d0cd6311c4ab84ec8c6f54c458d461b81a206ec2efc3ed0b2307bc3fa87c31549063e0c783ec89231adc494868b0d1223ea1e1c075099a25020c7c18f06e711bca05418f80ea13341ac8373032a063ca05846d082e12321b9c07509fa13340e990550216044405d89411d7e31ac7de878b115e09540ed43598602283a068c4cd00ea0dcc4a083590d560cfc38080d10a7e1b949e884e6831b41240e940d186e6133403a894106b21aac17184fd0e020344483879303c21174473885122b10346266807506e60d64355833d067e0b8c0c68de901a10eae6b88ea11d3a3a8a068c94109fa22241f683ab08de11b4068848d0786042c38e8fe911490f0e44481d326e61bec5ac43ab87da250427e83ab08d20f0c0e9818f083612349318b41062a21a21e1c94102163fa44a443ab89fa11dc46484492442042c34f437386b20b8c27e84cd1e26527c0dd92d307d90d66355833f05c613f438084cd003218242e185c90c1e01a465883591eb63c4c8c592931b0a239c234846f062a411c12f8d7f2be229e21acc075099a25042e486ab0c121c0400c80690b8606346f4807509fa133469484ff11d60dcc0e981ef03f20d621b9c6ab0e02170c30485c9003201a427f8d2911d60cfc0c68de900ea31347c68359917211da171c3e307c206346f48075099a0cfc19e888905c607bc0c788e722ae0d642348b7523b90d66444918b083612345748b8b134e2d2c5c3859116250b8e44483e309fa074c62681f1857225220c6c07509fa13342d0904103a64b4419e904f02a321544a4407580ea05440f885a1031a0f8c69d418d80ea07c42d0815109fa0b8c04f92f30786003419f8883192e06341a78d3719f62b5465c42e383e20f84171833f11110b8e03a83d705c64bdc65a8ce10582063465c42e380ea07c42d0904102a213f40ff8ce7209e32741e242e199ce07fa0f8d06b00ea07c419f833d22110a9e890837683e30cf40a881390e021334277869d188e1adc0e5867b0dae1a343448367223a07c4112d1b51ac20dca0f8c1a303e212f43f487ed0fde1eb440b882f044a0a9c7db8fb51dbe3da2153d0f710fe3f62112c7d51c7238b47148bf11c62387c71b853906ba089430d92990b2e0d641b7865d0c7e177c2b28b0883e3068c7d88fd11eda243491d4151899a01d40e5833d0e02054462386b70d160cfc884846908de04e41538ac50d0d054603a84cd0872413c0e5833d067e44240dc844508de11a427e955702662f0c1df9581002a0f841f1922502a2063467d825709210546aab80151a9634a448582e104b63b74af8849080eb0cfc03a40ff90b24382077c257010901d607f80ef02a2072c0dc801909fa01d429085130baa1f0a03ac315069e0c6c83581a305c601d40f842e3869e03e40458c9d01ca107c0ff90a705ba41dc394820d965a47dc8e8407580fa01d20f8c34f115e450403a415181de0f8c23680ff08de4bac1ce84fd099a0cf464e8677003241ac09c81cb0372054407e86ab03e20b8c1d5820d13e90eae020810d143e0eaa171c01902721d520f8c67700320d3c1878e93010a525407481ff02be1d5410681f082a311b44718d810ea903be07f906b1bd213f438084cd031a03bc0f681f502a211bc236867725d6327447988731ae6228c18782e311c618f2171c6ab1dd618da0a8c0ef01fe054409981ed099a063427e81cb06362a5412c4151827203bc07f815102be0bb40f882e3174a26bc2f08a1685c737947f18e11143107c638d8a0082a303bc03480ff0e02133418a817108ee054435b81cb0fbe3a5442d8f5681df133407f818d0e020b8c237814f01de1adc4fe86511ced03be171846f067a03fc0778517209a49cc18a40ef85c611bc0a7815109fa03fc0c6806903e20fb407781b903fd07c630481f106290b8e07f92eb244a32740e5833d099a41ac6f482e30d161a2413e911d0d5618f66c08adb13c2261c6308ae885c74bac9128c9d067a13340c684fd0e021adc0dc81ff05c618f41ee836707ba347412c8f148c7b01a41f680f70c12170c2e48eb31c8a0c52171c60f16a906361a792f1062a11bc33b92eb02b3489412c40ff82b21c040c680190c12170c2e4806901fe04a432d834f19621a3c1b340ff8e02056407f818d0032182403485c90b861aac658904712a906360e5815911120cf48268a6901fe04cc0c690890c7a4d34171463da0d604e4a0594b116c22d6c03f8a00831b0cf40ac80ff026641ac6f48139208e18f42348c9d031a03f4af8463da08e29a44fa94b12586525a099c60f1ffd03fe0ac906b0e0211bc23692eb193a0cf407e81cb0266183c29f8c9716a219ac94d888927a208ec45a904d03f60f7c1f680f9125e03fa099c1590d5606e423784fd25d611b483581390e0219e469b864b0c8e19144518eeb117607d4600813313e9056638084cd0c7a0564494492f86020bbcaea89f69253071c35b41598c7a11bc64e815908da04e438084cd0d6e238c0e5868b0d12) (ReplayFast.packedGroup 6 0x528c1a8810f0d2203bc90982ed1eea5634074807b1d8e559c82486d900f601f4032821901d20d44113834104ea315c4038bf51fc90a46485821908260a4444c8f5e9217241c209490991ba3e92483d21307d123d680585d088270a3c20948f38afa097a209c5a304f6043caa085a30825226628285a491032264440410fa4660cfc087833d2385043e08780e924660cfc6288075042a168c3559049067a07fcac5817108f23a4c5d48001010a0c3c489410fa46603a419f8c51042a168c47988f5067a21b418881db221203f4087800d193a11148eb8f8e91eb23d419e958a91eb03a419f8c51042a089c7af8aa5000201f403d8ed11a7a220c235831501dd23ce35a92328fcf168c147953f0fcd23c6113927925ba3d622c4c6770b1123be2ce85fc91cf03a446848e3aa8225b2462c20b29061dd2460c6f90dde2e9a45fd057129d0e2e1c58294885310a412e48b187a63dd244dc8b109cd0b8e2eb83ed07e60b8c0674003875214bc00148398bae0fb41f982e321f918f696d907b0c790ef685f83bc895711bc2c741b5811e47c40da859505122ff42558f048de314c43e487b30ece204c08c8569211d000e97e8003113515c629a90d8847308ec04240798c1e2d4203bc2470a96013c01781190eba417c11c875f0e221d9439085310752343403b857100f21bc441c48bb857a3e6245cc3d325e521ce2fb846d07d118a62d0848521fe0efc00e841b114e143c35786112575133674f84fe86d714fc3038587202a4bea0ded427259e016402d81bc84671ad44fd860904660cf430786ff099a17242e1801900d21aac658831511d60ec444e81e903a6096490d84391b6a18a41b542338b9a08cc1a683408467183c304801910e60fac119801900d22302119c609003221cc2e485c300d208cc440c8eb08f121ce307860913f617242e1801900d20f8403a846910e6246c11988eb062908ce2e68233068121ce4e282588c9b0c0450044cd8b9a19342668019019e133c7ad89408c9b18242e680190192033c2678871189a17242e186ff0c1e01a47ad86ab11723e348c388f904b11036326840c903f07bc0f381d28f53161423d46e1975a0f7a36ec81f16250bce3d382f30f5116e6054906b0b72317467082c519691b3e11d80851101133600c86d70dc21b3c36e8045099a18544398c2f04b2489402e887123ae343a439c4cd252241ac0778052899b21cc1a784cd20c633e4029487391764acc11d8019008a22fc8369149197a317434b88850ec2033440a809b10e522fe2bd8585187d22ee2bd8585047630fc1408019229232f462e8697110a1d8440a851110e717fc663908f19b914460e5851090d33bec71982891fa1214622291e88ed3091c3b48e008ba714fc82285d30b0d20be5c38b4b166e49bc5c2429d853a0a523f7c09d17c11e4e4a88ab28ce3023c95845d38ce219ac2e94755824e353238dc73106351a46398825e8d0f18844eb463d806a0a0c973412d84524b7c052812c8c6f354c402462f8d920b7c32d461b8b3e33aa306c01d001a09d44b245df886625722d2c00101dd164621c91168b17014c2c745598aaa04ac8cf8457082e143c348953107b2139a2abc5bd014a484cac944f18c963392266c001010d0f46242838883d7137402c800b03d6070433643c3838a2a3c7b843ab8b2e16547c342e79c8e007445342a380322e2a142d17510f1063612594972bd503b603a83f280f3013c11f807881a30064043805280eb034407684cd0e021adc03a801900d223bca60407580ea0c6c06880ed099a1c0435b801900d223d203ac4cd01da034438086b7298201d426680ed0032034438086b700d223c40434075899a13f403a80ed00320cf4068833f0e021adc344828513fa0a8c7c282e7031a19a40349047298223c42788bd085cb361402942a3899a13f403a80ed00320cf4068833f0e021adc34482850dae27f40dd82a300a646dc023846905ca2cfa1b7c06f12f10abe29b9078850b18bc62682b8831b0344266833d01da0d444fe860d031a2762076c0d100ea13f438084cd01da074c19e8c471a4a25220f0c37b06fa142c84f40ed81da07841f180d100ea1c042668c47067e0cf41e18c4d10d625220f0c3e301a21c0426691b7008e0cfc62389fd0d6e11a444980cd10e21b5c80685a51a6103b6068807509fa1c0426680ed067e0cf435b86d70d161a240c681e1236e452c8a48047037640141f6846f0a263afc151810b01763fa44578ac704aa20dc12584f11bb1078607684cd00ea13f40e983ed25a64a4c2898aa4831b01d427e84cd067e043e640818c81db0fb407680d100ea13f4266810f03760f0c085811118d60784157831a83c31c04237846d0cee1adc3118f1c821f034403a84fd099a16440e940ed81a201d427e84cd01da177c0e940ed81da06ec1e182a3021e0954190410f867e06ec1e182a301da0cf40688075099a068c087818f9afe097c54d410f821e163c2c5846f19020eac2788adc821f08ec087846f0b0615f43358c4707562424276410f89de1a74aa283ab0d2e320408784bd0fda1eb41b78f0d031e3fd2087c285021d063e3d6881711d21a1a076c33d067e034403a84fd0e021334277869d0346063c30d81d3078618dc31e81e10546114c0768dcf2a8a3c3c1d59001190212f43f68817059e0f4473a42a389fa)) (q (ReplayFast.packedGroup 6 0x220c0208045022d213600c80010e62163a25fc219097e067c23b927908b607fa391cf1f00a21c8a212c537109a08b2150c2a1084a3a1c2118e8e985f32c432d4c2b9e5e06ac731431f830e0c7a612cdb11f4a0e9c7ce4a1f840a2902212c2a1084a10c47e6414d829a36ea03bc077143d0b9e03b82e6821f01dc087484f80ee213a334c0770cd1307e03b90528c5301dc31444cd80ee133260cc07721351d4603b87508c6f01dc31b469180ee1a422e9c0770ba51c6e03b871a913701dc44d436b80ee0daa2acc0770ab1134603b84d0878701dc1e1480580ee2012608c0771d611cc603b8730960b01dc5824c0380ee3baa197c077065d1a1e03b8686980301dc7c44bf580ee3b8a5d4c07717512fbe03b8f1697c301dc6734bd180ee3942436c07710d9101e03b8406979b01dc6ef4bc380ee374a2adc0770ab5136603b84d8849f01dc1274bbf80ee42ca231c07708c52eee03b8ece891f01dc247436780ee0d9a5d6c07721752e1e03b8f82970301dc7fd4b7980ee2e025bac0771fd12d9e03b8e46810701dc0414b5580ee3e025a5c0771b912d0603b8f70967f01dc89c495780ee255a59bc0771a512cc603b8c56965b01dc8a044ff80ee13fa4a7c077129d2cae03b8c90963701dc5984b0980ee371a576c0771e412bae03b8de695cf01dc75f4ad780ee31da56ac0771775256603b895883f301dc0fc400580ee0012466c0771199232e03b88ca916b01dc45a48a780ee229a354c0770d51228e03b88a2910701dc4414ad380ee4752437c07710dd21ae03b886a907b01dc41e409780ee025a3ddc0770f752b4603b8c3c8dcb01dc37246df80ee1b7a38bc0770e2d0ff603b83fc8c4301dc31046db80ee1b6a34fc0770d3d1a1603b86848cdb01dc336456d80ee15b2276c07709d9139e03b84e6894301dc250444780ee111a1d8c077076107fe03b81fe958f01dc6e642e180ee0b82217c0770dfe1a3437240d18cee03421dcc42f07712b0e8898ac180ee4dbc3dd4a959cf23962547c077100a09fa53cc20922fd29cea7f88d093cf01dc97580f71105276637781f68b8301dc2e0497d80ee276244ed4570aca3f7a430c01908511f9e15491e286670034199476b84aa1da600082568e8301dc68e473d81d21dac8ff8eed04da22b412a42ef85de27da262c4c508e51c4e7ba897c868f47fc13683468667007419946cf8b1e35fa32fc1a302823e4450745b9a86a1cf22d5d329035d097603b86e504b9053624f8dc1029a10c42168d690aee36ca2d4c07724da0f4c29e83e90b5231ac22e84fb113914f61e98cce8a630fa412283de8a5f4b7443044d58476021487d43b9885a3a3a0dec07703790eb601a853716850d46104916124590d3e7998ae8869b152c3b442bd8a6e14c47ea426780ee24642d54245a03a0fca0fbd5591a2907a61b0808f0e2504668f4825880ef07dc8358267197229cc65e8037015207a460c8267197209142ae8c5d19f604643af871101de099c65c8cbd03d2157460c8fe7179a197c164807684cf0d341768c1903d2152c65e852f0aba0d3c15e8c5d007a09041338bef19f604641a887650ebe17fc3d7871107720c5432c8573198633841d6887f15a6279c16781610e810ee60f4855d057a099c67d8c1918ba090465e92e3198636d40fb434d8502099c1a680af0bfe0d4660c81e90a9632f4297834f18ba0904442875f0e224a8c2b7434d99ba32f45f7828103d214bc60c834d06a2317414a8241110a4b743b08cc7102a2ff494a91c8857b07a42ae825925e1099e054826683d307a40fbcc1f19c20b3c62e41e999ae0d440f481f7077233743f38ca10b722fbc65e8c5d0a7a1b3c01b8cfb045a1d9439588650346183c6178cb5069a0d0453c82bd015e034a1dcccbd18ba14f436785b917de00dc67d822d0ec220543b287af0eba1ecc09c834d06a243dc20f820319424b746638bfd036a472404785950772068c668869d08fa1352101c53d006e08b43b287af21ee1d8440a872b0eba1f64649820310c929e61a692a694e730942dc8c5d05963042522c52f23e51d2e02780310a5e152c1d48ac084cf16e46124203840642341338edb10ca304c25986eb225e1d2c8614a1f83de06540fc49fb8df24f7243bc23b10ed25f606288df1da121dea7d807100e625aa1dfcdc512f90b9e24283bf05cd03861af80e08dbb2d2c5c78b8b0dba2ba2334c93710ee19a49f3895d0761233e20f90511e76519a1c0c8cf08760e04006800f1ec906f608881bc93b330e481c499d822226724ebc4cf098e50b24cec1eb24491fbe6178c8a836b14dc0da41fb83f61fba0f5c5b903d5259629a908e8e8b082c3a24197869a065a206c52508191b362dc86cc92371c0448d462f8db218ba4aec6d915cd1b5e18780848ca31b5c328491d802624722e5c5cb2015004e00c801292b707042dc895a92af0b7c5224951a06a2b0a4a7c53f16f1123e2478f5492832d9c6c0492f8b724692206c5170819246e346942a91bf237c969490d8b0a17349ef490ba17226722bfc6ff0afd2266a6090a0909f09e413e904b100910fe0678d808827012421f91428523213c5394275a91609d473584251e6909d621184311cc5043e39883108027242c10c841301d20d4408782910026021408b88d32b161b3419189488027104c485829114d203a444480130b46) (q (ReplayFast.packedGroup 6 0x104e2728f0b0f921cb401a8289059e4b0462281a30825174e29982892a2d167e3148cbf19c6123c01b950d0b3e33321cac4e509c60e522cfc6df0b3e123c2078ce30a66139466485d318bd167e2cf8cd28dbf18e4671462999c618e420f859f19c6123c83586290dbe1cce63f82cf18891b7e299906b09ca3c1c27b915307023c94a54850f001e444c22b873305120b3c36f473389be32146368bc7074e2d7a314cce3083e41ac314842b0d5f0b3c63c43938726346a314c91f1881167e20f8ce3085a108c218859f1a1241ac620459f891e338c350853309ca167c357906b186e3054abe86288dbf33c461d46af85c6138c26f8d051862115c6b98b9312362e5a2cfccbf09ca41ac8a991e9182a31242cf8bc08c5330ec2e9c28919e1167e3dc846289cf312c051cce3059e3222002c45707a60e745d580a309fa0012247c2e319bd12266398c7f070231e2231c2890241103e27084df090a13dc5cc43bd89120b821b5cca90776341a171c48f197e103c671853905c60ed42168cd319c614e420782e3076a109ca8e836b077a138c26f8463188213dc4958b93096e115c62483a3186d118e6718539081e0b8c1da84272a3a0ef426f84f709ce24ac25b90930c123364666846307463312171c2e317e1139e30886af0bad103e2078cc8896f14fc30791f914d24f4444d436b881e332467182e3077a103c2478bf106d614b425b8cbe86d70dac2738c0a86d70dac3148d2d09cf183c29f8c9714d24f442cf84e686d710cc2188d111a1614fc307836b0ba619ac9e88b368c5318a429c83b48c533444307853f192e4f442cf95450ada0b3467a44b788660ed2247c18b1842338c171840f2316107c27084df1e5a123c1678c73096e31fa247c2cf17cd103e2d083bd05c6338c64b840f0a86419c5f88cd918be32fc662803507460e348a7841f085a33343148cd2881f168464b85d50bb22fc466c86df179e103c65f818b0ee1103e01580190b42325c66c84e109c6137c1d490fd229e01d46668b7116da1014207848e8dbf006403486110c12168427184df293e4b5c65f955707f230d434683e1198a13fc1d18b6c876b0ed43df91d08c7b167c2e09544891f1824308848e8a7b115c29e438d8746006c84a838c877b0ef41718ce300d22fc462f82810c7a334c79682cf18420b2c1628cbb196e172c05781290ca217143048611185d18f631e8cbf0a860dfc399463d89c2137c43f842d0f5a39e43f682cb096a32ec34e86df09a90ef61718ce30026006407c828117e2328c62f863d19920ef405782cb19750ef62d09591003203e4a4f85432afa36b45e792d3198a1ac435a86ab214a33643e386e522a6003400887f5077a555a31ec4e50c790b8e149873d0f0242f497982e31eb6137c45c811107c61a445e78fbd19b2317c1268aa28e7b3d6c65f8cc905c6338c39e87810bae1a74403841f19460eec3e287150fda54443fc8ccd086a334a403c10b02261394403952507c62df2403c883086630823fcc4e109be12d23fbc42d08663112171c2e30f030a4c6718019019e072c3b8cc21059e317a39ecce3123a317c0228733859e30822d5cf0b20ca25921ebc03721c50e3e27284e300a20e941c74399a44a016c1cc80f32bdd09960ed95431db906c617681b104763b7432593d9010a0f5c06080bb04ca22bc27582150032042c07d86d516e90f5e11d8edd0362021417685aa8783125c1eb83c08e3b1b4c936943c8ccb51849cb84168c0b1dbc29745238e0e1852151c0050739094603782090fee1fe439f8733030208ae0ef8a78835b248c93a417f8032148c0d689ef1646082c18490330df21e743d0873f0ee220d43fd8b0d0ad201cc8e0869304a22c8458e846d02fe2c941678664835b484c135822b010a148c07487f50152504c15181ad1406270c50e8569185906b637c83090e8a1e743d0879f0e7e1d3441281ad0c0917e629180190bf20f8c5c58a0f0df21d143cf882516fa1e545ac4605949a1e5453045f9845603a413580852826022426d95370bf23a24511814114cd17e6a9b8a0f0a460c24003452384d62ab2115c26b04562ab21acc5e3232508ae00c8b8b0a460d6417f822a86b3084c1058a228457283c5ac944f0f3a1dc41ac80730ad208aa291c35904d60bfc1f185f90e3a082c1028605138620ac03a87a30a4628a238ecb59289e1e7c412879516f918165018795143917e600c8a2516d2082c1a9879d0e7e17e43498bb28bf30064512820b06a61e743b88b6900e611b4a57822b845609421acc01904d62bfc53b89e50df21d143d0879f0ff6209456e879523822bdc1f18afc853f17e438e426b84d62c4c3c08359120e0f8c07480190c0a1cc400091e9194e563414f86cb00262d642a2893315d24d6c27b8a048c0b0f8c00c8b5909ee13ec5748b8b0032379470886050bc62df2302cde50f3e209437c88490c0a2e342d8935b0aba24a224ec07508e50cce398825484d7127458987810e7a09ac3b5830f021d09ae074829f04d6004cac686d3066653b41a245f98cbe294a199c4f724260cccac685f924ce03a436c8473022a2cc239ecb1324260fa458980e9053e031443d82150f02237c3b582ed0666563403e81ff0bb6220c76886d9100e09ac260882e893b1e04589847b093a0864074873d2b1a0ccc36c8731100f01ec03e88069107) (ReplayFast.packedGroup 6 0x1d41f4921304f2004c35886ab014e0f544a0875308c109e66c08ac527ce09e453f95e6876700643a14395803201d41ca8ed1067e4b4c0008085154a089c290851304ae0bb4ae188d8872b133c263821500ea07cc1f4808500fa01ec086833f067a1ad45aa86b3072a00741d9905108b6105a1d9c17f1b160a5c3348d80872b1ad43e19021004e1a7c828439393ae41421c7cedd11b50e362a48f4687032d7c3938a4a86d737541f442e38526006417180cd008a18247ad8c6700a61d04626865112910b8e00c860f0526319c12c80190526182430788711eb6319c029809501921d04176870309aa569c17184fd0d0e2522171c3e91baa233c1d0846b15790a9e1128b58837706ec1e141c18d422b944c8806f13d506de22b8476820f00bc11f822c814701d404440999f7a2d7a01dc4c1032a085c0e9400587022fc40028393000a338c99c91b7086e00ec3578ce301460264a8f40a385c6028a04cccb319c500ee04c8005236e10dc99c803b22920b8c67184e109c6312c6248c41188a18649ca8da1187655f461b4099800a46dc21b933900760b8c67184e109be02645e08c4b1882311408895110d424e543eb81b71875026600291b7267202640888107000a46dc21b933905c6338c27084df18f2322463f95110d424e543eb8c73036f1faca9081a30971041e1678ce2813300141718ce32a322f746598bda807741ac002c38119c60ecc002841f00762fec6858431265630c201dc005083e0ecc1c08ce3085a1fdc9958c08800b00ec00283b3013200c42028107038214440db41c18766026401d8031080a001408382e3071e350a0dbcce30a720ddc3d387b305c60a9c69783bb17e632ba083c3b3013200ec0188ce3020e070420987d5036e54441718ce306d60a9c66f436b85c6350c69a83b50a7a349a0e0c099007600c467185390f4e0dda0dbc2e319c6347c1538d20820f0b8c6718c45054e312a04ccce305c6344c1d98d0b272a341c1c08bfb000a14440838ce28077001403483b307020b8c671803b17f6344c6858bd30d420dac9ca8d07161e0264083c3f51861026627084df034606dc0e084b90cda1fa43d987d5013254440838d0886d700ec5e983b31a160e045fd800519c610c42118c31071a342201dc0050766338c1b5803b085a109c3fb8bdb1a6a0e369128d3300b601644ad403b86d600141d982e30076350c1c68c4518fe00f41c7c3b50a22349a1c6c3b32a3e338a01dc36b05c6338c1c7803b054e2f741718ce300760a9c002838d1a8e28dc67e82c919110e3601f8ce300760a9c171838d239634821c7c00506d60e3c1718ce3191230545e38ed3244a1fa402e8c530e1a0e54636438f85c6338c01e82a7189626745ee436b99c60ecc1c08c09085a101401e8be6800b0014207838117e1001600283b307020b8c1b58bfb1a26342c6188045071e12148eb8d08890b338c35084e109be54443eb87eb0972068c497438f876600141b5838117f630c40858113083e220a1b5c38119c6123c1b5842d084e1fdc6048d35008a475a1b5c03119c610141da811302160a9c69385a91a3e0e941c7909500350a9e29c82a6800b0dac1d98005197d10f633b884c88270e941c790950bbd00160168ce302721fdc29c82e309c20ddc3d3870d0faa0e3c74d8cdf19c614e41bb87ad0fda0ed47698d351a4e001468f436b82720ecc671836b0fee00ec202840f82222f3a202cce30a720e041718c0d18120a9e1538ed286d70e045fd811117a5026604d809906d50ece1d98cbe87eb0b3c63443b3880a544c202843d037a0ecc45883f517820e9461b43f5881e13dc1718ce308660fd420983a517ba54345ec441391620b8c6718d212a1a104a1d9c405037a103c21e84f719c612141d98bd518760e942198d1709125434691448989c6137c21a845717610ece20784e309be0ecc1da950d17261f0421987b5178231041c7952c890b0b8c273443d89ee137c5af441389ee0b8c6718c371a36348421983f5076a345a207c03100762f02202c38117f62f145f1838105c6303401d8ce308660ed45ff84f707ea543460243f589c2137c21a848517690ed61d987bf10610e4e20f91b68703338c2478381006e5434666859f0702338c2478533076a137c1c983f5081e30ec21e8ed687eb00dc29983770f5a1fb476987a70fb20ed469383f5058a33b442a8a2d063a3b6c656439399c6123c2cf8381006e14cc1bb82cf0f5a1fb4769839307eb103c63f4393806e14cc1bb87ad0fda3b4c1da84df09ca349a1c0c393197e104c2cf848f19c60e042bb83f5182a311476987ed102e3b7c1628c1d145a309a1facce3082632fc1c985770dbe0fd420282cf091110162cf848f05c6338c27184df0d423b4c3f68817059e3b7c62c8389080a246c314438187ea127c965838109120b3c61d4393997e104c2cf848f19c60e4c69195110fae1fac7698d2725961b7e61d82cf18e50e4e65f84130b3e123c671957d0dbe0e4c39e95110fae1fac7698441088a1cca39ecd1b072a32621c9c4e322a647a448f8d3907262f6236fc7b70e2a1fb4a888ed3091234d416792cb188110165c78405172d18a63148b888827167c671848f082632fa314c4e109c6137c5c984051731139621a8ed68827139478587c50fda3b4c38a951109be18a469a841318fd18a627b84411711)))) (q (q (ReplayFast.packedGroup 6 0x1f4c2c982f312910c9616783248703196c203886a864b3bfc3508b6500de286a174d57920c60eea101c6211a5507ae25190a312e212c44d641bd80b22d0203bc0772572094c2c2860f047600640de847909ee319c05c41bd80322164305861304a6161498c865b208e094c4aa407784a6161411d860f257201dc14a81bd08f2006496b860b0c2616042bd83e9242642dcad083b108ba0e6410141bd89ee02e203bc60b0c264ae42c28019007e06f4a13805b03d60ba423c847709fa11245df80770cd90ba600c942703d6094c2c29319208e0ba2179c6210a4d0b261648dae84074ae4307823b0bfe0c9410182f31c5a3ed477987d30b2a165ca1c90511f5a0f447b442f388663c0416482e884070c9417992b90c1e08ec2ff855d1d023a3472c8deb0fa6080c2ca943920a239c41e88e84864b4ae404b82e905e608ec1928329952a3a02192d2b9064a0b247794325a572183c11d85ff1cf23bfc3ee8739204a3bdc77082c7239e25141968eee85e74ae4129860f0bfe0a04179809717ae36042d785f5128a308c83f87a705921ecc7018ef71dfe3c2c2ca83c90fc63dd443442f38502006463342e984a61d3a16fc38120110ace29c916482df05bc1f4429f85be095213bd4ed08f107ee246829e82cb13f410d4159a5c63bfa0a6c00d1c3904ce76e890881e719242764005800a1d5a076c0050d89025e04b8ff91de5025e01e80391d01008e01181cf012e3ab205cd40b17ae034a046c96d09d5008e01180ed012e0234011806904ae183c88340a78dfa124204bc02301da02e401180970b92170c07980690c9e0c5204bc6ff067a0cfc05382ed00ea025c4fe849f03920fa490986691b022bba04bc33d067e029c04b82ed011a008c0348075029a311c2f8849f099e4f9c6c08fe1129204cc8f4915304b1053658491071ef904ce1c99438814f029c05c808d004601a403a86ff026617242e182330d56182427f84708267023401180690266074488341338dfe4dd430a40fd8a960bca079c609166d02e633b833d011a0c3c01180b90566216412c40b99292025e19f8023012e13449124097811a025c05c81cf188e4a0c05340b9812e02340118069039e03cc88380f3012e073c62381c3067a072c03a80b92a8a213a079c259011902e66c08a62812f0234011809703163b140e181b90d5607fc05c80f302660962079c1ff01723b1412c860f0b064f442b640b980b6489204bc023011a01d4053860f07d603cc0ac408d867e0234182807521bd023604b833f011a053407e833d03961ac41b3958f017257c20a7c1db035e3b7207ec0970b3a1b4c36586d9029a0cfc046802300d20cf40e581c3029e111c0fd8a3101fa57c476e8ce50dca253a07ec0850b3a1b6413b80fd052e542c9098c9d2646163c76e8fa51e8636c40b28f9a83f7486c0ed8954829f02340e586d9029a0cfc0fa89192be20ba40ed414d829a008c03a8244829b025c18890ed0635025e19f808d0396025c0e78c47029a3604188831b1d261bf40fd414d811a073c6238097010a0cfc011814d029e0c4418d8e930ca22a820a6c085067e008c03a814d14ee2bf44c591710f321e341da894d00da27920a6c08d010a073c19f814d004625a204bc08d03960cfc34e81a3067a025c19286fd06163bc47d48fa71c5600d429d83ad1ece44247cf867120e50c9604b833f060a02340e7809700ea0c9422290630d010c9604282dd9de213e40694097811a072c1588bd6811b3ab406f8ead0766023437f86fd0d62025ca35807505da237204bc097038a0cfc19e808d0dfe008c03a92a5190214744a4839516e9025e04686b107661bf461185af059a0c6c5eb408d9dca0cf419f802300ea023404b91c31d6e4c84ac74097812e023419f8c4703f61ada04bc08d012e3b941d9833d067e008c03a81c90d6a1ab416e8d7b27ce07d40b48e93065221ac1c742dd9042484c1f7408d89aa025c77283b313d202141d9874921160b5419e903712920b3c19288551c063b846c182210a963be4046804f203e48d204bcee5067e01d4011833d038a074426a89491d5a30a442a82dd0542025c63a844915790eee7448efb059e3f4a0fdc6d11eae07ec15243b3929201d4011833f067a0aa442a904f07763ad410783c30f321e341d98ead0cee13521e1c35322e20bfc53e43bb931e260c4c6924322e10ed619e8ad90552215485a904f15f50ece53d8a6e872b03d41f740a781da008e1d98395014e008c08580bb0182072c5a083b5188e0444087871b115e05a474986fd0a261a348a58bac876b008c08583b3014e2d0419e81cb13fa02ec0608215076a145c287852517a222bc823886d11b50ed61d980a7067a008c0e589fd021602ec060821516ea13ac6ad931b00450ece011810b018a085400c8889067a2dd40e58948872b008c05d80c102162d0410a88830706176c24e438384522522053c1d10047085403a80a70046133c8f481f280470cf4053833f042a01d41ca924f25a62ea407380e503a6008c4b183831b02424434884d5219d008e1ca821525a6074c053802314610e56053833f00ea0004a4f8085072a089c12b8d8105da23621cac10d010a01ec03e80a7042a24ec36d8a3084f30c0499640a7814e493c03a8ee6814f01d419f90d7067e0ecc1ca8215010a01ec0dc810d0db61a140ff833d067e) (ReplayFast.packedGroup 6 0x29420d3c8eb0d51060652e8a5914b6060437c89c10e8a1e7439f83090416292c34983c28303297452c89c114b628ec1e88a4b03020bb41879033148e1e743f0846d14aa468c1f741818786069c1548a4b14b627041f581812baa291a0c0c16304160be432190330f3a1cfc3f0845503010fae0d382a91382296c10595d5148e0be40aa85dd0bca0faa1f7c3e314a1069e4e0830114b6270410590330f3a1e7c39f8825034e291c2368a5502c6060403283ef0aba4f0a1f7c155112e17741f5d58d1485069e4e090330f3a1e240d383c287a3296452e8a5b12e2292c4e0846d14aa058c1808350878711b452a43b98b6a1a9a1dac6eb1046211ca9a43b38766008caa0923e87670ecc75643ad80260eb21d9c3b300260ed420183ad80120eb21dac3b3002614fc1d643b3a47e003400985a3276600740118153004625241888165065d0eb6a20923e868f004c8b94325810a36f2139c0370a6a1d943b0872b0f5e205443288310966304a135c001003209ac426942884d709ac1f4800107b219dc14d826b04e651bc82d427384d645ec13942fb81120854441429b80020064a55873120c63ab2135c019064a09ac1f1855100320a6c14982fb07364dc4000833285f713dc6238001068e1cc417d434784d60a6c061810b018a0f8c00c858f1d2211bc1d642fb89ee09ac14d80c30216031414083e30db2000411d82fb068e0eb4237904728de57aa1d6c29704321d4479d85f885f7006406193eb018a0864369936f27fe11bc236875116964e6c0fd429b84d608641f18551000200647af88ef0bfa169c14a426b8032000421e9429075a0bec00c829b04320f8c000878b09ee11bc2368c47076609ac08589191b0109ae623821907c61b4c00c87f527d60ed4135829726de4f5c36e834b032e02ec06086d5115e20fa1dacf3b044a075c64343b3803203ec748829701d217e45a58224875b006419242fb80320a6c1f1800109ee0c9417d83ad15b50bee10c855105f50eb6623894715e90c969e985410f0d0bee000839f27e62c6c92788d285371b2c36c88b5294506f671d801f159503461ea83e8818f0bec739405f80be031c84080be818f006404a805f017f002412c4095a59a016c0de405f81a20b8c00c805f09aa50bc38186150bde02d47ba846f27be3f6a02fc2e30e06034430a85ef00be1c741f4405f812a021417180d10732031c05f87030c2a17bc14d805f003202d423784fd236e279c33291bb1e3503365828eac812b006402f8c67064a19dc04a80cd08de03247de8f3b09aa2a72066c2e3064a006433b9022812b011c8db935f019a11bc04a8530864b006402f8703075a0ecc02391b7019a11bc1928678876700646338052875b0064633914900a50e66381801908da02d21c9c00904bd0e3e37988be80bf017c1718703003211bc1228615250603468a480d080c31c0c00c806910e60c44274886b23c5017e8db930f00be19dc029405f8e06017ca5682e30c29017e00c806100be2d04966416f80ba05ba192c6d906d50bce02c83de855f00244304145868a0cb41a54077876223dc5b34009828a183c00c800900ee21a45f58efb1fa62fcc14fc2cf1d1101de2bd860f0b0201dc00482af0c26182c14f8281003201a417989491d5a313431784e910d50bce00c80c8853f308c16782c50b5e0a7c7cb82890e510a7e00c80690fde0a7c5e642af80120a04307801900d2051415780770b0215ec2ff8d831dfe3c0401887e30b2616542cb85271dee3b8449b85f1014a184c3dd86952b0500262ff860f00ee0abc00482f31b063bfc78080311152421c15942f38012051477d41b7877239e2004c2f304760abc4428761102a1d943d7800900ee16142ff83251cf222a49718421083e26c40db8fcc864b05147e985ff04760abc4428761102a0bcc73c86390a010bce30781451fa208ec15788850eca1ebc01e82b30c1e3f62174c023019d0abe157800915310abe004860f00320ba415782810bea41d4740804525c10ba60048ef2855f051400480770c1e0ba47da869704760bcc646822d0ec220542ff82af1f610bce00c8dd685d3002474042af91523eda0a2c009055e110c0a28e8105d200245488145855e107c11d82e90032183c22181451cf20a0498f85ae828b0ba4157841f0012183c11d80190d2e051444282cf05024c7c61142e989ee183c00482af086a110c20f8585012e3bcc77f8e591e023be441887a70faa4da41ff42af89ee1ea20f5c4810e4a4b020c8ce8d1fb20b3c77f4009a0c601dc2c0860f0af608ec00c80690f8e45243d59579220e0ba400482f3055e06444d98fcd0d423f2a0c8c01900d20e4c0f58c17071e06441928f2b059e3af21c9c2951b02261a1c7ce8f184606ac1c78fd883d7006403485bd07120f8447b81ea871f2fa478042af8476183c03b90630f8e45243d582e900120bcc3058613003201a4abc9107206e16042bd82af07263952157c2af071e384a1cacdf51c1a0b3c72643938c1e00640349107229238e41c7c019064b1a844d942af859e16bc157400980122042179c2e92292418c03b90370c1e08ec1928e8f0b5e39642ff853b045a1d8440a88a91d190abe00c80690bfe37ec35082af058a164c1798dec864b0ba430586130c1e00640349579220e452483185810af608ec1928f011c72006403485ff1fb2)) (q (ReplayFast.packedGroup 6 0xdec307905d0022145cabf864514ca13b414d846f048906ee71c9063097237aa0ccce390e52380c04d82cf1bd5026e0948a3080c7170422a4047808e044402380952131011e83580472292026c12f81990306008c6bf8063236e11a454f89d112f201bc2074199808e452404d8d7f04be060c8db84690401026e99c806322923d6c8db843701360664a6083f2833312548519520813700bc8a4804700c63d6c8a5850d21820fcc7a9927d048a0fa41ef81f5274d018e0179149008e026c11e8d7f00c6309475440638136011c11e91492296143c8db8437267200bc1f4806324f2032c0e3849903da066413240cba74a20da031d14b0a1a4304af3891300c5026e02391491afe1a440c183e3003246dc2348ee880c71a4476e40478196011c0c1871a808f4ce40dd80cb008e1a347ad94ed0e35011e0dd804701964524017820720d6452c8db810b0a1e144c21b809b03da018c0ce409ba4f2042c08980470e622b9c24b809b221613544578317183e087c72f8a38843f19641408124840f032c0628f5b0e6200648a4906b09aa27540c841bb81961cc40dd8183063507ae05d88af168107866008b7483773d6c065873100324524017906b22964ce428690c123c2311c1dd84d50f25032e8a482590195060e23791b6819746dc3ef91b7086e3d6c99c8047229200bc0c180cb07e602d4365836a8307452c2868f5b07e602a4a6080b521461b9c36583e921820f7c06a84d52332371208fc3b1064e21aa017c02f023e060c220891f23163f2a0c1c1830a86462c82e800b043e081c0c1854320ba002c835949f002207ac10f8275037613841f085ff1c0a0784007827d0742300c23c8d9b0a8e19643288363101e0b0c7128619098e088c296859b0add09f610f845d116a176413a839704f907ae0c1854320ba002c0f5821f8d621aac601845d295a2cda0f5c1830a864174005949f0376047c01781eb043e09d4146839d09aa09641f0957d053e49e48988a96853f2e1c19c8916851b060c2a1905d0016087c13a81eb002241ac146839709c10a361cf827d91ca17bc310894884eb4bec2e883a108ba22d210fc1830a864174005918b040f184497d83a108d211ac38441eb8306150c82e8011001622cc2eb8bdf1eba22f41d0845d0c220ec20f4c5a30c3a0a3c11985d483c3047c7e681e120d6047c1678e8683c3047c77c4183a0d6060a0ddc49122a5060e0178190823f115c21b81e0805f00bc94985132a4652a402e804310a216c498784b10302130401792930a2602148f495230946117c59688e1022a16c4286850b00ba0e7c234846b261e298c14a9213151d00be01791b7123e454c42e83c906f6142c1be800b0742115c08f845d269a00342868529298a16c40c18e0d2afa0f6c1ec8f27037609d46158f2f03021a846788b8f05021db419e827c830700bc8db891f22a621741e4837b0a160df400583a108ae047ca6290372afa0e540c18b9a837713dc5848bba83070a2478585d316b21bc41678ec2823f3cd48178e4d1bba118cabe875d043e409a017c02f1e02047c220802f1df5047eabe81e9229610dc0178ef90a52107c1c284e10792047c77b402f83d2452c28580470922110421b957d09c20f6c0f5933705020a340c18fcd1f920eac26a86a1084a00bc6dc418383d2011c248914b0a16111427083db03d64cdc26a8281079255f429481bb040e3a3c0c1875d0f663d8c7e3420783d2452c285844509c20f6c0f5850f059e0b149b98e7c8377111422081e92296142c9a684e107b606ec287829f040d07ae9a681bb03d5081e407937303d72b9c0b281fe83d30edc22290370922110421b841f2afa13841e4849d040e0fec747811d035606048988fc7011e11fc0f58481124a2d74144872503d2365403380b087f7107c1c28533023e3572103c5b1070a316c1038e0b023e3852103ce390b62316c1c2811f059e133a08fc6a10c32165423f8f630f8a1ecc40e87150fda204c32e840107f612d425d85b70c7e047c10391a8893b40dc24e8df71c9e0b3c707449d86c616c424e8e611e6e39946c78f391e52047430c8595011e3b641109208893b12746f0902920623c2c8418462893b12746cd91f0893b1d743d98f0b098d0ede2208445086e0edc760902d059e3cba1dbc437088a0edcabe8f27204e0b3c75c43b7883e10dc2228441092212741ca808f0b2a16c472e903709be3cd461586a109c20f241db87c90f8a1ecc39687ed102602c425e80f909de0fcc2ff85b689c336141f444df836a09346dc44cfaafa37ca263c4c7059e55f475d44c7aafa3ca2260c5af184621a40d584b9859e380a258c2151275128e949850b258512767988ec3059e40ba248c5410aaa1f1c22a800b08d64a6a247c2cb11751226a07848582d2378a132c2b904c9118601185d688ab16340048586887b14dc1448bfc884314dc08344138c723a3a01ec037006200f46a7440f881e0b246b6440f9b0e42146b1414b8292052c4df4405a69a06ea1ffc4f71bf90fd617683d104ae0fbe1768edd07a2076c1f5c64b0dd10f4600482b087871a741a5430d82c60824037851e83030c3400c8971149606042f089c0861b06044e0830d0dea082c1ad8a4b1c22296a13cc58f00e60c920c0c9c104f2297452c8181138200644b88a4b00de08242368a5502c600644b883e10a3e) (q (ReplayFast.packedGroup 6 0x2242ba846f00c21dfc8c68fbd072e245cad782c50586253483b83a91f29018617682de80230e540928049015e19dc0208011001a002c4b1806108da0f841fc839d1f7a4afc008800d0016258c02481d7054d0186008800d0016258c0208049072a049405786770b8a172c4758019001e11cc48381b9038602fc188817103fe03dc2f78060824b0edc1ca8045052a0104024800f001a002c5e286750cee19bc09295a106d60ec42d38b73280e02241b2846f0335049602283950cee0edc17680410092002c09c85190372070c092825916e60a7426a81ff1552273c0af89d8824b01141ca83b70a32070c0dc86770cea19bc0248dc30cb20a04020800f040604948f2845f03fe48bc8954125802200340058963178a01040248fbd024a096426a855b13e10ede1ca8045009200440068023076e44ec6e186771ed619bc8f28fea876f0cec14a95a1282a1d021cac04104aa010410e83bb008201241ca83b7292d0e560228049072a0c8467443bb808a0e540208049001e014c07d8d2b071d0e560208049072a0eec2c5866b00a651e459b8cee8777010412a41a9835220da1cac04900820a040c68395009201041dbc39707570b2c3bf43979de6360c1d48efc872b01040c7438f92aa123c8098f0086df1c1466d436b9a56147432b436581122f1421c8207156109de325858309d900f6323857912a500ae01e8c8d1b1200ac70341a18e060f8405a419b8a12449201ac0291bb62cd47928ddb166a40dc8f4803508de0684489819b1bb62cd481b802f07d2579c1789098833711ac2378ddb166a40dc1b580350342071c13b8913086e00a49498513010a066c1b283f28337045403d893b1836245c1c48869052a066a0d0cddb166a4ae481b40359bb62cd481b949f0052376c59a8f25206e0e3c96b80290102216433a803507060dbc3368c07034242741a2436fa06e376c59a838f006a2fb410d4035a06e0e3c01480810dae00d41c7821706de0fca01ad0370cda4fd401a438fa06e376c59a8029010a01eca4f94a9022a0e3c011893b280a313a1c7d0371bb62cd4a4f94a9021a045433a86d707060a545f7803487073a0c1a5436f806a40dc6ed8b350dae006401488591cae0ada01ac36f007200d46f682c51d1d0dbe72c803311550dae81b8ddb293e2cd20d7c489035d0d8e1578084867b008c0c042518dda0cf41808250867b0c048bc833c84a30944938433d95e200644c34327888e1b34456811685f7061c90e42f392de01cc4d142f180ba0bca161c40920f90a7e3718842853747949d98e18851b107ca1c911d0449083629085130ba904be27b812e8297022473f813182963692097c26b0489022e042800104ae022c0988a630262022c0978111021a04546c0831517ea11e2098c1310116045408681110dae04bc00c819b184636045708bef033f3bfc1628f968337022c86b4131822a0434088808b0dae04bc01189591d2e008c6c08e991291022e098812f0116065e27b87011d0504c61a5808b8222008c086808b05f613dc627408b821a008c04284cb0b4a11bc18a83430432300403e8c4f0eaa04c420f81a3025e000407c906b09061f0c46690770e52022c106413189964882097c0850ed2065c042807d0032175c011813103360864a4f801311120c541a086b50d560ab4086812f03c2478c464419b843204342504197826200642eb80230dae11bc0cd41318032175c011949f002622240cf85a5021a04544ac828d0dae11ac09883410d6a1aac0cb8fbf242d0a3600c85d7021a04542d2949f1112008c4ac8013062a0d0435a86ab03c23924893419f810a00040cf825683f713c42eb419f88f600642eb80230dae066e1a080190bae008c044949f00262224042807b00fa1a3c0cd86b507062afc456884b026a25ccaab81fa825f00642eb8023021a04bc23484bf068104be00c85d7004604bc0cf8340825f00642eb810d0432004c0ff8157025e1f341a0884b1802169213ec1b9038607fa13acb270b1e45ba132d4fb10ee0dbc4e8421f8a2a143422a40f38a820dfc0798eac840f1bf444940f3840e150482e800d229219dc22a8551037646cc42683f301e60a54ad084fb107903ce8a4854106fe0dec079867708aa145c0dd884d07e625249b98667069506ee33b8009063503ce2a0905d0022002c0dd8555295a4a6c07984548377081c2a0905d002200341bd914904ca087c22a884d0a2a154c13a828d0e020ec413e8517037509f61c5831b10b646ca0ddc2650a820dec82e800d0022081c10f84550aa6213413a828d0e020ec40078651099214541e280230d3a45247818d8114820a6c00483ed0792081c2a0837f229206ec13e81ab22490a6e2a0837b20ba0034008820704ca087c8a484550aa6213413a828d0e020ec47818d810a2a1a3c539800f0ca24a4c2c7831712d20f8417891e320e207945e1428d8a82417400684550a2a0f140118207252645241f983e9017e1dbc1ef838b04f603546c08901051a2a041488975071e29f2146cf0722b509f67468e851cb237ac29b8cf084eb10bc48d83f2843f1bf42b6821f11261a2c1e24265840e15041bd829b264a091210fcb3f08de57a2103c54120ba004410388d50c1e087c31e94b2847b0b3c1648fa8843f150482e8011040e235410f89050aa62cda10fc54120ba004425b42078a82) (ReplayFast.packedGroup 6 0x87c2a0906322924f4c78382e0838319dc0dd8fff2aa2087c0e181c10a82418c8a493d305c321d41a18383062a3e14203903c838706ec33b884d25c907060e08677037621342c7823b1ffe28dc2ae82ed10ea0d0c1c1831507da070c170898515c648ac5a941c3832628f41ec83db080e07fc0e1894885c326c46f88b071cf10a1e9159196838319dc0dd8fff109a28dc7db8fb11f6a07046d94273850e09ca133c09d04cd0b4647a85d68517091c3a540e18442038201bc037051501160628044812b171c04a42cd8df21d120d8c1f503610b16287840c8583145c62142bf8f762f0a154c28716850a2e143857084d30c04462424f8dfa24a20fbc28718a907661278ac6836307945f04195a44a134426e418985820b3472d41859d1e3e6415f88da82fb1cc418c40ad815a26bc2da89b282af3cfc579413f82c607da07ac06f2bca02ae0ef8350813f137400888e280d70b14033ca010206285c04f8a1b0dd622440ab8a0f01ea0a040be896b041e02ac0c2818913da179431c930d003e4674a6b879d0f421e6416f85650f0a1cd43be82ed14321e948748067061e01ac3f985b913ee04fc64f4189820605f49184185820605f450b896b07da274444583f68157040c0be896b07da03d40ab8a0f013e286c2598103142e45b43d090c501561e6c41686eb0d4a027c50d916d0f321df40818a170502223444886c10d0619fc33e919328ca27fc2d9855f23f61d6c4f6877904d243a20bec3e302ae283c0818a17141a178c0c2818102fa51944e8855d04b2086403e810d23d21d4479d418582ae283c07a8a0d030a223c38994c500224a5c7ba8224830b040c50b85e313a205f62b4879528ca20ac0c087a30362379207ac09f1436040c50b89e10b6a055c50786eb078603d450c86310aca0ed441a86610d7e1b0c30086a281eb278407a896b07c6283404f8a1b0206285c2da85e3192a526441481d90f2e459c0be40f58e0a085c04f8a1b13c2040c50b85b50bae055c50786eb041e21043e794d70f36283436085dd0bca20b41dc86a313da127c253842d084603d4509846d032a2b1cada901082af0dcc237815680cf019c06c927482af055c4b58103142e214c50c41578206285c1f18a0d08de2864a6882d0813f040c50b82c500ea06048be879d106a027c500846f08d22864508940b1129027e50782e5141e040c50b80750302027c2548a13123616c41ac8a0d07c6040c50b82a913c206041ac8a0d22fa1e7c412879b0ef61be44b5828b251a09848ab89ec813f0aa44f08103142e01d40c0917d0f42027c4b580ad2189027e03a81810552040c10c82ef030a0624509891b2722055c44483e3013e0b82177c103142e01d40c0917d0f421d3410290eb141d0b9650a913306790b168bd8a14855328040818a1705520b1476e831b067e06044fd879d106a081414e8a19113a225450a82d188d22842162c2a90562040c50b82e5067e0a7423782d0853b0604044829c8553040c50b82a9067e06048be82c512d6081437c8a01193628341fb82df8f3e20943d087350df2430c8f787a485a345e450a42c58206285c154833f03020b148be87a10ff609d48e08a1508de11b450780891a7d0b16a0582d1142a286419f8181040a040c1628a1685a30cfc50c8181040a040c50b83e3141a28042f1856528160552154c103142e0bb416f8075030227ec3cf882505ca286415483e3141a28042f1945485530b9418a896b05ca28640818a1705da0b7c03a818113f61e743c282a9141e197c31a82fd05a21f9c50842a985be01d40c0810309920b9418a8a19142e0bb44fd87990f1a1e7441a870106261adc19d867b13fe0c7c15491e31422225450042e585be11bc1768103142e01d40c089fb0f421d3450782bb0a9a246c50942df97ca2852162c89d1401040e0818a1507ea4cb2081c01912d6083c0818a19058a274476e88190f421cd416f42c5858a00644b580dd0206286437a80bf00ca502c93a410380320f8450682f705ca040c4b580dd14022744132888724ea1cbc35e87cb079e0e1c0be4103803225ac1f08a0d01ba280417b820f061e27dc0818a1b21ca1e743f091a302fb11b45084103803225ac1078075030205f43d08735020602b448689e085cb0f8450082f705de09d423682e5138a52c2172c2e508a50bde1f782ed17f10bbe1778a1507a24cb2177c2ef00120064043846f0cee454c02942ef80123b7400c896b041e286440c87a10e6a274400c896b05bf280444382c587c22832145c0ad05150b0e2579536853b197c73f4275a0d63ab2101c65b1cbd062ea4f854306f641740c58437008e41c400c8265293e02fc0c5c54306f63c1c0c5802f008e03cca4f820325a61a44768818104ea11bc1f4829d1afe3d8213acb2704ea3f3a14ec2ed25a63b440c083e320b60d241ba889f0356359a101c543008e41741bd8437293e41c4079825904c904961a180230681018618083031469012608892ce808b0064230404186020bba014d5851f7e0f12008c041072a00448d38049008a01841ca8011214e0a04014800f0016049411d80092afe34ac18a80b305aa478c20f929b204a0bdc1bb8e791575075e6d98e791b05049606f839481ef3c047ec8fb71c7224d40ad406180220e540208049015e02fc18d4011872a0104024800d024a3b1433b80112276))))) (q (q (q (ReplayFast.packedGroup 6 0x4464369812785e20fa2057c079034e17342e5802b001202bc1bf81bf0022006410d84a107d20f6c0a9812b024e0224aa0844f1ffa110c1e08fbd033506fe03c81a70b9617140578011003201a4044846f089e550418a864f1b2d02be03c81a70b8a172c0158009037e184430480af08de11a40eb91e5062a255c0f440af80f2182430881bf034e17342e5801900d200ac00483e9015e218c187821b0406527c42c81d50e8e05cc1ed81fc84070bb482d81a700f20fa43048611037e17342e5801900d200ac00480af10c611ac3a0821b04060754106869916f2135c48b83db113d083603c81a70b9a0d12101c079005602bc18786090c220024a80802f001e080a0f4c01900d2193c81f41d780f2182430881a70b8a172c00c8069135202bc27e81bf08d213dc03c83e10c22182400c86d103ae00bc151844909260afa0ebc6d1037e02bc27b81a700f21824308802b00121d1c05f949f15d502be03c802b015e069c03c83e90c22173430481bf0b8a172c00c806900560024440847903aa17dc47241d5876218941608aea837f09a403c81a70b9a462c9569566834f01e41a5802b046609a403c801900d20d2c01582332316182404480091e76069cab340b3805602bea4f80be80f302bc03c83f2815f00ac39885050115021e2a58a4480f3021c2e5850d05a201d405785430a7e143c2d886b500f2177409284fd07da0f541ee85fb2306060410283b3051a425c13491dd06e63ff45b9949916c101e6043853f00f209640154079810e14341688b37015e19bc42c80790c5e02ca057c0870b9606fc0154087815e00ac04381bf81161cc2043c5d70baa168435a807511120fb41a09183010e462c0d8c28d04d1021e2ea85a10bae1ad403a83412306100c38088b3111208342378341116a16840158fff062a217c32a82ad109610740f786e106a2300a03cc079062622247ff86ab099201d4380802b0a860fb418a834108d20ab412c819523ba126c1ea8d4480f300ac189888900ea3ffc264834103d2150c2ab8259230621640ca91dc805701e40d88313063600ac237802b037e01d403c80892316033c04381b108da13dc0ea81d71e762d620ebca6916a20d620ead18b16a220e4148834f12c210640ea41bf837e00ac18d846f03620aea0dfc1b10bad06f672c824d1d1506c601580df07c206fc383807900d21824092831b0622101c18f864b19e613dc17590cd17be11bc63d81b1010e06f20dfc311051e01e403485cb01be182401587070b8a465436883e10526173427b84fd20323f744a990db12ae1f441a282eb1d2a00447c2402b805601e41f9402b80f20ddc26a8387037e18241bd8251010a075c30885ff1eba0fa490983830a1a150c18d865905c60a0c20f846b00562514133829b07bd0a0e5d1918d05063f4a1c3c66f20850e0e0df8f5d0c12184403c80690bb2186c45a874120850dee03485c30b92220459b41d7893e0ddc176808521f6367a0e4c05d180506fe0c5837709aa01e414085cd03ae06fc043837705da07220ebc0871746107c13281d68393001c8c68aa2837f184403c82450b8a17342e5837700d20bb48ca837b09ae0ce40e781bf039243bc681831123c62bb437d8ea886f701e403485cb048a17143089195090e122c1f48377099a173426287f086ef06ec03c83130b1101e600c8079015f062c057437588f200bc9994079803201e400982ed0b624c2c26a8ab5225a212454483e3265a2a2a1b9c01709ba47720d3c61107d24ab426985c90b86069c266847086b311b4237918b1fe64b0c71742ef8d161a2447d81c685cf0f7c1738466834f17242e181a684f302244b38e7e84d32d6400fc2791716007c4d386f900d601bc177818106b20bb493a81df04d10d6603582ef06020a72177d02100ea2e3c00f89a704f22e2c18080f4803f05fc81083e316fa038c81083e316fa01ac105817f04f22e2c8bb801f0f4215943cb8b8d22ce0bba13cc06b060200644d3806b0bc22e341ac827886cb15a44a14279a65a2e22108caad04222e24404806a84232d641088aad00d609e44d3801902fe2e2c2f28569100509e613c8b8b06b30f845be830d05df11b45c242798612222c0128b1324262df2108caad171a09e400c89a716b201c41088b8907c22df406e82ef0e3d084600c89a70de6084427a87ff0f46558213cd4af155a01ac13c8b58813b027405283de86a3017412c433faa660952195c001010a06541298eac863f17242e188eb166d0a0e8de8a9c805700ac83089e909060e444f48ff3072e0a0c865425194fa272c541825114e10bf610a81ef01ca039c4b181d285ef082c807881885df289c55642e98fba3bda172d523274d0b8649b93f105e10a9e6118e7884fb09f426e42778aa630fa0e2c5e5293106262be8276830b236c0c282cb0311070e1f48c1909b50706596845b257d06f67de82a6832f006417440c98cee06ec4268fff0aba032401181c1032e008c17683f12426287c52781bd0bca26aa0e0c0c90386008c33b81bb109a3ffc21f867703763ffc623884d043e0fcc27e84fb109e0cac35b40c98cee06ec42692e50cee06ec7ff82e10d2e070451b887506860e0c18a81a3019200ac61185f510d2390c216837723c61eb423c87ed09de12f4350819e8193213406481c512923004a22840685c319dc0dd8fff2aa2) (ReplayFast.packedGroup 6 0x15454d407d80f60bb402a83e30032135455a807d018a02cc4de89d3014227ea059c3e300aa006426a8ab500f60bb48198aab01431e7c41287a10f2e01541c284d500322ad454d85e3235a515455b846f00fa03148db897d119e05fa03ec3e3021601f406080bb13f22d0203ec3e300f601549269019073901ee03d807d0aba060c32c805507c6000407c80a11b623e6c1458f42814344d4190808b808e3ef203ec05507c6000403e8fa5064209d46a4407d80f601540858219003203ec07984f708da11bc5a58225042101ee00c80550b1e0f8c000804700f62824524407b9f7a06a4a4b405580020cca009c05515bd0006088808b0026000414a802901dd0156a278e111605009e49f856502ad004e113808500f6043408a8065004e13dc0098055064e41ac402815f044a01ac134846f28162282009c115021a021403e802707c607a42de84fb09ee089c03d800100321a7c456880508b6004c20e8ac104da022a009c013044e36a436886d303b210dc2a2855a80ab009c042807d00aa0df40e44055804e13dc042807d044e01ec08884b108de16940638013044e021403e811101160c540ea8344804f089c042807b00fa043408a8055014a0e2498b85ad0212009c568816b08f202842458741010a01ec08a810d00fa04b40528227064e0612050c10d044e021403e807b004e045434f88f103ae126202ac3e9018e089c042807b00fa04440868115037e01540f688df11c20674050860509ae0c9c01780b280ab06fc1f480c7044e021403d807d021a04540008019165a07043b795e90da63dfc0fc80b908f2244c02a88a3181e071c48b8d6e817307e459680c7044e021403e8111021a04540b885db017211ac0a6808b04e20d1205cc08500f60fa400c81c12bd207e4113807d037e1b4c7bf83c9018e004c088800108f62e7405c89171f763f447a48fc31fa63f3c7198fc90a922ccc11085951e1618648e640b98026089c042807b00fa08ec08881151276111418a80b883f300640e095e90da60fa43b78b2d02be06fc06380651e120ffc0e3846b02e2230403590472361071e1f485f3010a045400084791226022c02a833909b1070659681bf07d2031c042807b021a0454000802f269a117c28a92131b4e071c0e084d90c6e3abc19c827a838f112445181c180aa03ba0dfc227010a01ec03e810d022a000400c869f115a028440281c108b62cac23c80551226071caf48da903f9031e0098227010a043408a80190406081496e80c70d3e22b405088050382116c623916903f207f438095e8818f080c102810d022a008c042895900fa06fc1be81c90b76158496e80c7283a0cd20e4d1bb04d106fe101820525ba043408a8023010a004c4ac8227000208342a2844909ee3dd410d846b0dfa06fc4ae8ce500aa1ab45f781c90dc106fe101820525ba021403d807d022a2cb486390a9037d086e08681150046004c4ac820d08923dd427b80010a8a080c10292dd044e11e410d90c70a5e1174584421b88f23c8c0b8886d0dc10836101810d022a021403e905d0a1e2dd40868115004625644a44205821a045401180850026022c4ac822700f601f4000801904da009c041869f040a0834a548c47236508362a2844911a2130c7ba870b08161a245698d58840b04540868227010a01f403d808b04da009c34f8083052e008c009895900020df40bf85452376123446884d3058a11ca101c33b011507f68a88465169107a66538ad4838310d40e041d7821a1b4c15241d584de23844578b2c837f0064a5095e8833705040c041878052095a0b0c361046d04d60a4841281e342248a340ed84d61702059c48d089209a2031c12f00c502be28b851d0a1e2b5cab5407785ee4624028807680f3061c180820502c20aac16c83570d721aec3c882fa80ef1bbc9dc927b0dee18fc29693050a9218ac40587110e1a200433187fd0bce03b201ec13510d500ae2288352805300f40148079005603c41d6402980f202cc057803d00f2006430886090052072c4a48c4d070100a60158079015e00f40118f5d033600a40df80770e1e422a0dfc0af004600f47ae8029005601e4011823b050e01de004807719ee0f941d181bf1ad500a601e8079003221c401441bfa69a0e7c1d083e107b6115c5aa941e833700ac03c80af004600f45ef801905c60c3c01480bf244a21647a040f1807a02bc90980790be200ac00c8d77054a02fc306819303ce03c491292811eea074a01ec079003200ac0c5803d032a02fa01ec293015e01e401e83e9042e3dd430480190c2217142e580691f0a207c343903d037e0c5201ec2930079049e45381a6807b01e430885ef015e0ce400c803d10b221ac0158029129201de00c9225017d00f601e807880bb3cec134402980f200a401ec0bf005500a60578079003201a4015800900b2016c02e8fef00520c3c01e85cb0b8a193c81e87470c4e4f2413e8b55281900f60158029061e016403c805d00b6005401e93a52aae049a01ec19b015d00a67f7805900f2016c00c819500520c540df802b00ba01e400a801900d20c5401e88630e06172c0ea860900ed075603c81278c12049a0dfc0af0076085c237846d10de2d540d3c48d04d100a602c805b015e00a40cdc2170daa008c1a14029802e02bc0118bdf056e005402c807902ba48fc09281930052)) (q (ReplayFast.packedGroup 6 0x39fc007807280f3000402e871b008a1b44364800304ba39ec30f956880bb0174000869100ba0114325800303b613541a4405d808a19ac02280031c450116000804501660174020800d0006000400c807901a2135c458848b07621c2403d85c11f7901ee0018041191d01e602e80410006024c21a87f080bb0114020803105020424006800301f201e402e809f00f600440448153083e102448b8fc31f623f447138e3280f70604020806b000602348c1807a813f04240188001013d017603c810900620114000805d013f504c43d80e5280d017604f80a1008a01040188109001a0a5428c805d0a8a56840768eca8143011402080310212003400180190a8a0a542c1826b068a2a4c1c4409f81420e24052809f0a2e01e400080410006006405888e70e6209fc9f690af11e61c22058c001013e0284058871b021e145c022932911ce0bac19893170e8102c600080310502003405881db05b902c6000804508210286018804502120a5204fc079021200c402294050a4e00049698041001a024c85f8389068a0cdc9df809f0891024e0008045265201040848089028a0614175810e811f14742868515021200c4a02800125a601040068b7f011e561c1a2941305fa06c2046c04100620004046408f82120004018851d00820cb4826808d801e0d1203dc9171b9501e602280410062042400180011e320f1a022c0310082031400180cd05da01e41b4804480f300040874045808200c406283450216044c05e80c318021e3a020c04128160112020c04505da010432593d901263a4c1778031000201ec0a7404180820116996808f0006008c0188109003201ac5cf818100e640cc73f87a12a8213743a6804513fa0cec5a7807916760044046408f80021cc40018023138e00645cf8ab301760fa203dc16d0909011624f806b03020a740a095d709862e62018c0030062023c03d8ba1003207744a8879d0e7e298c000871b00d601140c0814110ae39fc5c98b052be23a64078407b811e4cb2018c08f0062042437e80a100f6001a050c0310dfa0424050807b893e01ea050c031004601ac00c8003173e1be438c8180811f00c4084800305da008ca0586fd1d06127c88f813b0d36113427880930311020ea05800300324cb4075806b16be3de45d0407b80463a0a022c023006301ac18080830212003400080f900f63e9c7cd8db1069600c429a81a3042a01141a180c7022e38ac18e87b101d207dc3968f67016224dc0478f9e80f70424001834b0686064c03d8c7d21be02841148931127216d46fc40a18182042c00081eb021d01ee00181dd00020064994924f183203a48bd8b9f203601ea041c0030002020c99481f303ce295a041c1090172044c0858109001a000463e834314ae02846fc946d010630040b94109821200a43b54109821200a400680010032162c4338a2f022204340d781da8223042400c8b50821b042400c8a2f001a0004014946f021209ac1a38019145e219c00680010052162c2d881af043a2a12084c111052600a400093290212053c084810c822300a4000825f0052000c00c810d026607ec0ed410d800200a4086800d0006252a086c02904950426014800104bd03ae9968b9e818f0f5c4138d5681772d7c1b29213162d01160118045017302847d340b3842a000c0f940a180060064570409384d6244a03dc1c516025262039c19b00d5017605e826e801f0854a0980c503de074a006c27500060004006847b06ea05f2006c07b04ea19bc33a80010e6241ac017804700520bb400183e901d603cc188805d1e4a3c1c220800f001a143423981e303ca085417381c30bf60e2c1758a5f11ad0176000800307d203ac1e4805d03e60004398802900060fa40758215052a2a6c72f832d028a473c62383de80bb00043988311206e00a4176800301f2235c02e8ea91cbe0cbc10a8e830289003e7928f070882003c287847300e6498a03dc00101e643ea039c3bd083501767368b1507961c8c6af400380ba000412a82b1000501562b28569156d000e001805d00f60f8c00c806b0416015455a8b19170601cc071873b172a024c3be8799103211b45d24093845e4c6459e4055841640cc3d0879f0f2e209402a8aab150e578c44b8aaf08da2c9a02ac3650f2a2c42001c05d00f601541f18001003201ac5858b5716c2038c10580b30502000c54d80a106420b342b3855d0ac62c9c3ce87a10f3211b413a873f0f2e1df45ad918522aa39a41178163069a024c96a8f51048605e40d28370800702cc140805500ba01ec58583e316ae17a4035820b00322d8400080f9047609d432681551f3638ac0018db08167015402e807b16160f8c5ab85e9016600645b08adb127e01d40c0917d0f321df473482610c9a57c2059c01916c201ac105864d0c050176000873100b9028600c806b15362c2c5b085e51005017618d870500f60f8c00c84f708da11bc02e906b06fa003c561807d854209a202ec31b08de13dc03d83e30002017433b846f08da1c141768219003204e404481b901463044050806b118209a443e807c814304ac561407d827e2d6a03dc055043200047af405580f6015400c9309000201ec03e808b014202e4059806a817300a400c8075018a24fc6c940b383020284000807d011601ec02a87df12fa2d640a18e091cb10286000807d0116) (q (ReplayFast.packedGroup 6 0x1c843ae905f0e1a3ed47b48e811f563d146d988ed0b2e0d7c02892ed21561f6c2cc8167012205d4002402d84b2001a00cc1591f69001e042892f019e0a04014808f005a038415e8047012e08b4003808b07ca20cc67b8d6b250a483c4904007811e02bc24f80a9116213dc036801900be3abc0038a3e81c3011c01680291b32023c0578085125e033c1408113012e08b43ae87d501c2049c4d893090ce613dc097801909b6135c20f843508fa20cc3f281231d360e0473e412781c2023c0678281005a00a46cc892f012e08b43b287af02e6049c4904173850200a46cc8097045a1d943d7875d20be23a433b831705aa23b2070c08f019e0a04016892f012e045c0148d99045a1d943d780e11d024a7482889c881c300a46cc822d0eca1ebc1678fd91f6e4a748288830817f3ebc82892d8805b023c0578085125e033c140812b022600a477f8ee11cb2165c05f91491daa3c0477984331b0600b40148eff00ae01b445885ff05d1015e77980291dfe14cc77a8df10bbe0b1c3d38eef20be038402b861718e102fe042892f1cb2023c0238d831de60e5c05f84331e0102fe77980291dfe3bf4295884301fa3b52047c0bf1e02135406780bf010a24bc0958ee1015e045c047914902f1023e6c1808f02e610d413441799de60d746c181731daa00a477f85330b2e088c72c82811df218640bc87770eb208c42a7880d1dea405c77b41799de6360c01692e8817f24bc05f4173a1a241a421991ec824f438c5488e80817f021405f400785da001a057c047005224bc057831b0cea044c1a28c4729da1a345d68126815f02bc067833b125e011c042812b02260c6c33b81732032434c20b81a682e70bb41618d9b28720b6a000c00104f105c6000819482db0004172416b80020bca056c0010159059600081a0814f00040b2406980d2029a07fc00101fd05760008cc082ab0004122415380020efa0a7c00110ed05360008d74828b000484c41438002548a09fc069186504ee0008988826f000448a413580022162099c00104c904b6000896882570004a83411780024b3208ac00125ad044e000910482230004912410f80d2176a067c001019d02060008080821b00044bc410b80022642084c0011301040e000899281f300044b740f1800225da076c001130903ae00089b481d300044d240e7800226b2072c00112fd0356000899481a300044dd40c7800226e2062c00107d9030e0008986818300044db40b5800226ca057c001063611bc02f83f280d30004034409f9f9e3ecc77e8fd51ede38d4139888480f701042914077836a3f12036c00125c9018e0228b60803301b403b819700460064882833b00c650bc04f40638dfe01b4011807b032e0cec35680192a0e018c0208893016a1b941f383e90012006403485ef015d02fe8f68833059e434205ac6e500324b34882800900d2548447c81cd21aa014c04f871680c7006437291052552018c04fc50f03e101ee04f806d00ef0f847ba406d817601b402f831a80db0214020805321424524a60405d80ba2d7c05a83e1000201b4660807705da01141a987a10e6a099403d406d808a017405f8aa30002267c503806d00ee0bb40118b772bca077c45040bf808a01dc17683e100ea02d4000826516ae20ec5b240b58002265a03dd0b116ad01de000899706c601140818a9b061244f202ec04506424cb2022c041016a017403c8707191e010405a80790e0e0174022936b00ee01145b18041016a01e438386c7008a4dac00c807b017e03540ae40bf808202d403c86e7008a4dac107835b0f421cd40049387020901ee4cf869d0c6622dc03d8d8d1216266a05ac019008a4dac05a8a6d16161e8439a87a500ca02fa05dc0090082226205ac35506a6083c4d04077a65a2dda022c0090082006438180b5008a002402093de808b11bc0208045250617ac02f8aa709fa13dc03b814d280d01de04481311d1a3a2474786a116c901162ff8b6515b6040c022834a8097010493e404596c200240208019008a1c0c05a804508de2d64488846d16b50116022823b26d6082c8e3879d106a1f8439f87a311fe240c5b18b2f00ee19045ad93cf16b211a482d404584162d8402591c70f321df402080450e0e0f8403c8b5728b22c2a025cb6101824dac020801911fe240c4cb8b4716c602ec0c98b5b02e2011438383e1042e11a403c81ff16b24fdc025813481832d84004830f07d502f600083f28177082c40c879d106a1f8439f87a3231201b403b40b99faa3f5c3508fce816710147de40b194120dbc88840a586ea11ea050c5350f92206c006409f808215fa049c0412205023e21d903a811b0b5414f40838082175a03dc9a1133e268c4cc8213095a13ca03cc009227d017602080091041012e64e89e6808b45ec5af4041808202140048019005210a2020c0290316014a018c8fd0d6d003e11e8e7e801b000478595cf211d000e014942880030114000866b0105000600082590082003c02286d90d9200c4084800d00060004062941310f64ca4a02829501ca039c19c92dd04fe135404781cf009604dc465864b13990106084800d0a8a011402080310006000402e864b021e076c12581b311d603341e3405d821200c418d805d019a0cb41c7405d80820d12007c04508b2017403c80310006000438d8edd008a187c23a8591086a) (ReplayFast.packedGroup 6 0x11426a802b00820b2c022818d17ee00248f88761102a1d8c40e87650f5e14dc0258fbd178a463435088a9056621147d990770a0e159454682250c75012e8f8875f0e221d8440a853702b63ecc5e2916b108a140c2b9825919950116002804100560b2c022838f025236c4025823b01f634ac096404b800a418c7cd82632bd6109ca3780911f41011600290630cee0324984957f002208ec8eb8bc5044a39e483b8129014d010601580091c7241ac05780051b82010411d824926123ea2020c00520d63edc8f8902502b61d9c4d88091044a13dc45880a11f8d00ae004828900961ca200cc00500d900260c8800902e236fa004c04500823f540c88fd900120a046c08bc51fa200ac7da842d033e390c02884148013064402080651b2600248358018808b01040328d930012011c0c88045003101060c88fd90082067c025c0450502390c0924041801201047da8eff17961ec43b38697020e3d32022c28118f901068318190801300247da802ba0d60642004c00500ca06441b683a928da3f540488fd91f96109c77f80051fb20b2c7d39309019208ec1408e78800b012c0028009063600ac0598703000a19dc04a80e10bde01741cd8fbc80570024835813310650016029804b04ea00ac00280410bfe0fa41e480451b6636fc6db8d551c7e16aa029c04b00120f8402981331b61014e03583211dba0c242368aab021a0c34557402b809601e4029807b07a600aa03dc02b009601ec1f0917b013101ee13a8079805617bc0dd80790e06038203cc02b00f20f8400480a5063101e601581bb07a6012c7de805c80ef0c2c03c405381e6014a015c02b009601dc004807b0b7a0104002829480f70c1403cc12d1b6100ae0dd80bf001201042de8005052a0bb403b83af0bfe01e42ee85f109aa054c5358a75041e04ec01583cc80f3002418d870319fe0c6a03bc0050082360403b85bd07124b1c002804117ae0a0406483e1001201040b28cd480ef16f4140910907121a641f09317258e01dc00480ca80ef01042e0816480c70364082404b80120212002c009010a00140238052808b04cc004c2af000e002403c8906802b152c1c640098012005201bc5e100d500561c9836300130bb40228009002a01ac996807700c5002600a800901250056004804b0082005401b82af00f609640a28115026a016c1b58e7680f711bc08c4037802a0024022807b0bba0f8411d80410bfe24cc49680b9006e02ec06d8b1101ba01ac53c872f0f960f3c04f83cc81b7036c14c87830e6a1e9205dc041231d02e6020800907c201ec022892d1266005411d85ff020603a48c780e301ce52ec04fc385179228aa01bc1130089005602080151b0200dc57a84f7017500de02080151b02030c34e800907c2042402080151b0204ec15782ed008a01ec2ee8037041e02e4087809f2bca0d6c1d39376821f0bb409d812e8173278c03780b8821301141f08041021e00541578d8105da2b2408489dd01ba04be03795e4821f011402080151b02042408b8acc802b002403d93f1022a0962005c00b002a3b32073c5e9235a52e414c40b9abca045c57c409f8dde27aa03bc5e11741018e99680e6807f01bc05a4037807e17fc03182af05da00246de8037004601ac03780b5013e010405c4037801200dc1578181021e3f3c8358076821f00dc00492cb19ed01de003916e806f002401f812f0bfe018c15782ed047601ac6de8fbd1f6601bc04f918d000e3fcc01b8f6f1dfa4b1c03b409f893e13dc0a6403f855e002411d8041017e012c09883e902aa059423c83fd083e054404f803f23ea173c77e409f88f2054408a81550102043c0b782f126ba4d9c92b838928d6001c04f4151822a010c087816c8263002409785ff00c608ec03d83e1294a13dc08a93fb1f9e3bf47eb8fc5036a38d4167899d008e1ef2097c00900823f52095cf9b20d61d3a093c1ab00663e2a091c22504d101e63838078822f01ac037820b067a0c04a41943a822701bc03540fd840e09a207bc01505c10386020861480f3010403c40bf80825302059c0410a3502be3bf80f68153091c07e40a7805234aa04ac0410731024621c8558811f023c02092fb187e061c041808f005a0244140802909ee062c76e80d28123023c020802904760214367408f805a1c14047802906de062c0469213008216c40778259043a076ca4b8a84811f01043358b80811b0104062408b814e07fa02fc46f25d5015e0208a68809300a40b88eac805b010405e401f8046033a003c007000b017400f800700be011c0028029009202cc7de85ed0a460de41f44007803e011c024802d000e3ef41e980c4800f00140e5804703a250e4024801f00462d642248057000e24fa02bc0291f6a3f546df8df9215a01460468f4c80930254840402d808e00140e881cb287209a422480bd08d22c7c4a4401f800a072c02381d1287209a422480c9000f0ce40a84005808e0014024802c800b24bc0678049000e08ec1408117001202f40028051003e26c479d82cf0651007e00480bd25364a742349051003d014672c8ef31be23c04219929b08d2007a002c007001202f406780290d2e24bc04b804904760a040958113022e02a40028eff1dc239647808ed50b2e015c94d846902610016014822d0eba1f549718e811f6e001494d929d089602fa002c22d0eca)))) (q (q (ReplayFast.packedGroup 6 0x963d087350f3a1cfc1078025005603d201cc06700ba040c37c806f0602014a017c06f14f2077c3ba402b82ee04f40a381050202018c015401f9cce39bc11f8d78800b001401780ef003e00140178d7f0032002c13a80d307560014017818e803f0014017825f00323bc413a8397003e02c4016402f800a05c40148019008241ac00fc009228a0e5c00f8b64800b00640028011805a00040474005808a0cac004906300020044002802f16ca538c02491450492002c8cb86a122d500be8318df113620b2ca3740058022418c04880050245004619584fd0012418c0008041019245140088b65004212846f884dd07b64432007c2c9001d00ae06b80b6804b0824115817a803f000402240158cb2007a000c4f7000200548c580752ace09a2000c001002a028c23694ed0c4601f2000c001002a019418a8025067611dc38091e3124e13f442a81e107b6498a012c70100ea3a0a000c015000200948f480f304b6093c76e40258056000400a8701005e11b40348025190500be00080152245000600a80750002045c0a5402b802a028a00fc56b00a9005601b801508de11a401c81870c0e09dc59b401589921c040328015005e011c35b868b188e484c14a809d07150056234846f09920cec380889300ea007c015904702ba060403583530f3a1e6400a878d17222d3490f8b38807301d476e831b010a36c40a782008057057462389fd1126151409f895f005611240af813900d6502c487401f88d211bc03284c90e021adc345833b188e27f444980750aba0cac01c802b03ea28f40b483df003e55041e24039a08e0c546d88039027201ac049806f026d00e603a80731cfd00ae1758367007a1122012c6b70c46123200fc4c90e02246c99284490f76477200ac1630e7e050468a400b8502007c041800b019a001c005c025001600540044025850200dc1344015802a16c40128015083e007c07f85b10bea00ac2168e0310d202540e78180804b16bc21985f4802b16c4611400b801638fc004801f003201e44348c230d4200fc035400b82860a0495c91f5002a021411d8d81001206640b88145022a0a242d7804d00b23b5401990f31c863bbc08d89451dee058414b800a803f007c0118072803f0a040128ead00520a0401285af0502007a012c02300720222010c0230042009401d80d100a22dec37c806f00a601440688b7b00de0bb418482f9156e2d1402b8baf24262ca49c1873680af034418693191771014e105835b0f3a1cfc0d6403b804602d401180250bc22d92012c023004201840118057141603e40108853146900860118021141611bc5b5809f004a11b45b74025829201fa010c46f004600ec0108a2900de03aa010c03b00a6008c01282ed061e01ac037806d01aa052401040258076014c011805f004a01bc036820b206611b427b879d01823e8c39f90dd08623ea2012c05701f221e401282df1442484c4f9405f8602019a01dc06b00be00ec1808db08077017c029823b08de00a4004803b04d237046d9842d23bd00ee0d191b71b06355429b8bf7087a0aa46db8da30712531401d405f88de47a41348f3b00be0442029c023010a028402980a500e20bfc6d840a580462ae2029c0a100460bb4029809b13b6039437c806f015649d2029c023014201c406f83250ad2014a050c02316c901c6038816a800b11a419f800480ab015404d4005800a12aa04fc00516c1000e0028002804f0014013409b800a2ad204cc00515e1025600280ac812700144fa4091800a0242046c0052afd01ee0028b2680f3001449e4077800a163a036c005018d019600280c480bb001458c4057800a28ca029c005174d01460028bbc80970b3c00640499b821a846dd4037800a00e404780450012012c0248039011e0c0c01b863300a23ea201bc0050072023c004893f006e02d2028c0070c66308a024c0050072023c004804900a2055c1818fa90c66042c4f585e1127d014623780448093001401c808f00120114024804b88de055a024c00500722bd4319800d05da2bc406188790f3a1e1409c804105a500e600280bd00461c042648e830046033c01c8029011a015c234846f187e356402580492a82097c03b95931dba57c201cc051087200e2028c4c324f20492025c0291d5900e60028ead0052246c05e40179292001401c8f4b07ca3ab441983a51ad619dc064957f043e001c01480a7065a0a5400e801704fe484c886403992920f9467b8ead07520e8c4198d6b000a2edc09a862f023e13ec05e400d801a00e4756804b00a6014411c893480a300a40048f0100a23eda029c0850efd012e75680291e0200347eb80391f6e08ec029877f074635ac98788cf054d003601c8fb7214e3ab4780804b0476094c6e08f4f00a626c401480091f6e03241408421036e1d743b08fd30f66205400388b109ee38e40068fc680a708ec014800900a3056c0038e38809700149848eac807303cc0028ead0052002478089491fae3a3c023806d184638e47e981ab0072370449a8121087a1d747e3870d2afa0314abb8fc0807300140238e3900da3f4c014800918463c0401c8d99047247c40a28143026a04547a780150eca013417a872b052e049c062836b01ee3dca022c005017901060b88029160a00ae0158041008a3554394809b178a38b4719842d1cf208fc70b4045a0d6) (q (ReplayFast.packedGroup 4 0x169c0228053180e022a02fc005002d017602e832b04a9017612b8014801f003c8a2402b920e00aa02bc29706d50156007948e80a70a5ca034051852e195a025c2972b410126909802a808b0a5ca0a4041a47200aa01fc00f1df900f60078ef28077003c72c4039801e360a01bc00f1dc100be0078e02805b003c76a4025852e09fa00fcef9001f00144a4800f003e03cc00a400f803e03cc007825880470c8c20a4021813203b456789df12f621e494382d6803f001400f80071d59007e00f83e51d5a005c00595d101bd007e1f28ead0052007c0078009009620cc0de8020803f002c1f28023001e00941d4802d1cf2007c1678934805b107c8cd8eaa804b003c6c880251cf224d412082cf1ac9009620f919b1af9008e329800f800a25240118007001e010ca4f837d252600dc287832d026a0ae2011c00f06da0b24095401383ba004a007c01102e2003c00382390012012c00b83e50043056c6f540138026026200ac4d500d6026c005820b1ec200540868023034611bc010917701362a6c13488c3118e0092010cf610042008e0c0810d013601ac10591770f421cd43ce873f005e2a6a00ac06b00462adc01680e501e20054183402d956e01ac2f08a9a804701ac000802d00460c040c089cd15661294ab980fc805745ec5858039162d) (ReplayFast.packedGroup 3 0x964018823b007e00444a4800d001204d408a8025008e00640a28057001e01046238b64804b00b42a5822100220024295803b050200f404b835d0bbe021c3d386330c5a20045b285bf0b26000419d8037004a00aa018c259047600fc016854b002e010c01d89490022011c14a8a2d003e04740178033001a045409a808100ae013402481610b7a357200ac0051d5a00c406f80150063001401886771d5900c600280450076012c0c58191003209d41878675114a003c0188b648097011401f80050476196401e8097010e00b2022c05d0cee096402f805d022a051402c805b008a01240324045808e00a414a804b0e82))) (q (ReplayFast.packedGroup 2 0x1fca003c003001a00ec4a490ad003e10ac0118037024a0c741638029001214ac005809905da00f404b801700361dcc076802101520a12001c015000601dc03d803e80070014007823b1d5a094c00380150006087c04680f3007600f4016800d129200e483f804f014e0cb43d3801d056a417c0288234801f) (q (ReplayFast.packedGroup 1 0x322000c00300ba00a400482ed0016026401f800500260004013400580060174014800500120c3c4a4812500460c7401b8007008e0064017803500aa) (ReplayFast.packedGroup 0 0x10016021401c80030259000602e80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33272 : (runProg 6 (evenMask 217) (s33272,get4 s33272 0) p33272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33272 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7659 u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2108,Z6072,Z2108,Z2108⟩,⟨(R Z2881 u24 24),(R Z6902 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4064 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z5206,Z1076,Z1076⟩,⟨Z2302,(R Z6220 u82 82),Z2302,Z2302⟩,⟨(R u63 Z3127 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4554 u38 38) u100 100) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5412,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u49 Z2510 49),(R Z6490 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4784,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1762 u100 100),(R (R Z5792 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,(R Z6749 u82 82),Z2686,Z2686⟩,⟨Z3539,Z7458,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R Z7786 u122 122),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5035 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,(R (R Z6115 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6934,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4108 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5272 u100 100),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2349,(R (R Z6294 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3194,Z7114,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4596 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5490,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2536 113),Z6595,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7262 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z669,(R Z4866 u100 100),Z669,Z669⟩,⟨(R Z1815 u100 100),(R (R Z5812 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z6778 u83 83) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,(R (R Z7506 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R (R Z5079 u38 38) u102 102),Z974,Z974⟩,⟨(R u108 Z2173 108),Z6147,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3025 63),(R Z6981 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z284,(R Z4216 u100 100),Z284,Z284⟩,⟨(R u26 Z1292 26),Z5307,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2378,(R (R Z6364 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4636,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5636,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u113 Z2570 113),Z6694,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3436,(R (R (R Z7293 u24 24) u83 83) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z708,(R (R (R Z4912 u38 38) u76 76) u102 102),Z708,Z708⟩,⟨(R Z1919 u102 102),Z5959,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2779 u38 38),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3663,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z5165,Z1023,Z1023⟩,⟨(R u108 Z2225 108),(R Z6184 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3092 u44 44),(R Z7045 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4336 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1377,(R Z5379 u100 100),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4720,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2655,(R Z6730 u122 122),Z2655,Z2655⟩,⟨Z3491,(R (R Z7396 u83 83) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z4943 u38 38) u76 76) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z2064 104),Z6030,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2811 63),(R Z6880 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R Z7622 u122 122),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,Z7735,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z5019 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2116,Z6087,Z2116,Z2116⟩,⟨(R u104 Z2888 104),(R Z6908 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4082 u76 76) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨Z2328,(R Z6227 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z380,(R Z4562 u100 100),Z380,Z380⟩,⟨(R u32 Z1411 32),Z5450,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u96 96),(R Z7224 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z622 15),Z4791,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1774,(R (R Z5798 u38 38) u102 102),Z1774,Z1774⟩,⟨Z2695,(R Z6754 u82 82),Z2695,Z2695⟩,⟨Z3575,Z7486,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7814 u122 122),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R Z2961 u122 122),(R (R Z6946 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z247,(R Z4116 u76 76),Z247,Z247⟩,⟨Z1235,(R Z5276 u100 100),Z1235,Z1235⟩,⟨Z2355,Z6311,Z2355,Z2355⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4605 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1481 94),Z5508,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,Z6616,Z2541,Z2541⟩,⟨Z3375,(R Z7268 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z686,(R (R Z4870 u38 38) u102 102),Z686,Z686⟩,⟨Z1834,(R (R Z5816 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6790,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,Z5123,Z984,Z984⟩,⟨(R Z2187 u122 122),Z6159,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3050 127),Z7007,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z294,(R (R Z4220 u38 38) u102 102),Z294,Z294⟩,⟨(R u26 Z1302 26),Z5319,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2386,(R (R Z6371 u24 24) u88 88),Z2386,Z2386⟩,⟨(R u127 Z3249 127),Z7168,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4668,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5668 u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2597 49),(R Z6706 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R (R Z7316 u24 24) u83 83) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z713 94),(R Z4920 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨Z2790,Z6823,Z2790,Z2790⟩,⟨Z3670,(R (R Z7553 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z152,Z4024,Z152,Z152⟩,⟨Z1048,Z5179,Z1048,Z1048⟩,⟨(R u108 Z2269 108),(R Z6195 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3097 u44 44),(R Z7051 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4432 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1392 u83 83),(R (R Z5383 u38 38) u102 102),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6420,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7196 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4735 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5771 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R (R Z6734 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3498,(R (R Z7401 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R Z4950 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6036 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u63 Z2826 63),Z6886,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3742,(R Z7632 u122 122),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7757,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2125,(R Z6098 u122 122),Z2125,Z2125⟩,⟨(R u104 Z2899 104),(R Z6914 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1112,Z5240,Z1112,Z1112⟩,⟨Z2339,(R (R (R Z6240 u24 24) u83 83) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z7097,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4572 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5473 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6559,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7234 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z4798,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R (R Z5802 u38 38) u102 102),Z1788,Z1788⟩,⟨(R Z2699 u100 100),(R Z6761 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3593,(R (R Z7491 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7850 u122 122),(R u1 Z39 1)⟩,⟨Z924,(R Z5053 u76 76),Z924,Z924⟩,⟨Z2155,Z6131,Z2155,Z2155⟩,⟨Z2977,(R (R Z6953 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4156 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1280,(R (R Z5280 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2364,Z6344,Z2364,Z2364⟩,⟨(R u94 Z3218 94),Z7141,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4610 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5610 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z6624,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,(R Z7280 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4874 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1885,Z5839,Z1885,Z1885⟩,⟨Z2753,(R (R Z6794 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3641,(R (R Z7527 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z996 u24 24),(R (R Z5157 u38 38) u102 102),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z6170 u82 82) u83 83),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3061 127),Z7034,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4240,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5343 u38 38) u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R Z2395 u102 102),(R (R Z6386 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3253 127),(R Z7172 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z503,Z4688,Z503,Z503⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5683,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6715 u83 83),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R Z7333 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2003,Z5980,Z2003,Z2003⟩,⟨(R Z2800 u102 102),(R Z6828 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3686,(R (R Z7562 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,⟨Z1057,(R Z5198 u100 100),Z1057,Z1057⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6202 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3114 108),(R (R Z7068 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1396 26),(R (R Z5387 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6446 u122 122),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4759 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1734 u38 38),(R Z5779 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2670,Z6739,Z2670,Z2670⟩,⟨Z3510,(R (R Z7409 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z749 79),(R Z4962 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6047 u24 24) u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2841 127),Z6892,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,Z7648,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R Z7767 u122 122),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2133,(R Z6106 u83 83),Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6920 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4098 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5254,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2344,(R Z6271 u83 83),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7105,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R Z4588 u100 100),Z406,Z406⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5478 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2532 113),Z6572,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7254 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R Z4861 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R Z5807 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2712 49),(R Z6767 u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z5063 u100 100),Z941,Z941⟩,⟨(R u108 Z2166 108),Z6136,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u26 Z2984 26),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z273 u38 38),Z4188,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1286 u90 90),(R (R Z5284 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2371,(R (R Z6354 u24 24) u88 88),Z2371,Z2371⟩,⟨(R u63 Z3232 63),Z7146,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R (R Z4618 u38 38) u102 102),Z459,Z459⟩,⟨(R u94 Z1534 94),(R (R Z5619 u38 38) u102 102),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2549 49),Z6663,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R (R Z7289 u82 82) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z703 94),Z4902,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1896 u38 38),Z5862,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2775,(R (R Z6800 u24 24) u88 88),Z2775,Z2775⟩,⟨Z3649,(R (R Z7533 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R Z5161 u38 38) u102 102),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u108 Z2218 108),(R Z6175 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4298,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1364 u31 31),Z5356,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2399 u102 102),(R (R Z6391 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),(R (R Z7184 u82 82) u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4704,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨(R u113 Z2634 113),Z6721,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7367 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R Z4935 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2009 104),Z6007,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2804 u102 102),(R Z6855 u122 122),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3703,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z165,Z4048,Z165,Z165⟩,⟨Z1071,Z5202,Z1071,Z1071⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6211 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3119 u122 122),Z7080,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R u32 Z1400 32),Z5396,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u108 Z2492 108),Z6470,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z586,(R (R Z4775 u38 38) u102 102),Z586,Z586⟩,⟨Z1758,(R Z5786 u100 100),Z1758,Z1758⟩,⟨Z2678,Z6745,Z2678,Z2678⟩,⟨Z3525,Z7430,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z753 79),(R Z4984 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2102,Z6056,Z2102,Z2102⟩,⟨(R u127 Z2850 127),Z6898,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,Z7654,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R Z7677 u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R Z5014 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2109,Z6078,Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4070 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1082,Z5207,Z1082,Z1082⟩,⟨Z2303,(R Z6222 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4555 u38 38) u100 100) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5413,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u49 Z2514 49),(R Z6492 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7217 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4787,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1763 u102 102),(R (R Z5793 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2688,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2688,Z2688⟩,⟨Z3542,Z7459,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7793 u122 122),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,(R (R Z6116 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6937,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4110 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z5273 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,(R (R Z6295 u24 24) u88 88),Z2351,Z2351⟩,⟨(R Z3199 u30 30),(R Z7117 u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4600 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1478 94),Z5491,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2537 113),Z6607,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7263 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z671,(R Z4867 u100 100),Z671,Z671⟩,⟨Z1821,(R (R Z5813 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R (R Z7508 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R (R Z5093 u38 38) u102 102),Z978,Z978⟩,⟨(R u108 Z2175 108),Z6148,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3037 63),Z6992,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z285,(R (R Z4217 u38 38) u102 102),Z285,Z285⟩,⟨(R u26 Z1296 26),Z5308,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2380,(R (R Z6366 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3241 63),Z7160,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z472,Z4640,Z472,Z472⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u96 96),Z5649,(R (R u94 (R Z1548 u90 90) 94) u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96)⟩,⟨(R u113 Z2573 113),Z6695,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,(R (R (R Z7308 u24 24) u83 83) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u94 Z709 94),(R Z4914 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1920 u102 102),Z5960,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,(R Z6817 u122 122),Z2781,Z2781⟩,⟨Z3665,(R (R Z7542 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3998,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1025,Z5166,Z1025,Z1025⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨(R Z3094 u44 44),(R Z7047 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4344,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u83 83),(R Z5380 u100 100),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7189 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4724,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z6731 u82 82),Z2660,Z2660⟩,⟨Z3493,(R (R Z7397 u83 83) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R Z4944 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2065 104),Z6031,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2814 63),(R Z6882 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3721,Z7627,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7737,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z5020 u76 76) u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2119,Z6091,Z2119,Z2119⟩,⟨(R u104 Z2891 104),(R Z6909 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z194,(R (R Z4084 u76 76) u100 100),Z194,Z194⟩,⟨(R (R Z1100 u24 24) u30 30),Z5218,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2329,(R Z6228 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4564 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1412 32),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7225 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),Z4792,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1785,(R (R Z5799 u38 38) u102 102),Z1785,Z1785⟩,⟨(R Z2696 u100 100),(R Z6755 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3579,(R Z7487 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,Z7837,(R u1 Z36 1)⟩,⟨(R u26 Z875 26),(R Z5043 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2146,Z6122,Z2146,Z2146⟩,⟨Z2966,(R (R Z6947 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z249,(R Z4120 u76 76),Z249,Z249⟩,⟨(R u26 Z1236 26),(R (R Z5277 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2358,Z6334,Z2358,Z2358⟩,⟨(R u94 Z3212 94),Z7134,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4606 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1482 94),(R (R Z5589 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),Z6618,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z7270 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z689,(R (R Z4871 u38 38) u102 102),Z689,Z689⟩,⟨(R (R Z1840 u40 40) u44 44),Z5824,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2744 113),Z6791,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R (R Z7522 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3880,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R (R (R Z5148 u38 38) u100 100) u102 102),Z985,Z985⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z7008 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4224,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1303 26),Z5323,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2387,(R (R Z6372 u24 24) u88 88),Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R Z7169 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4676,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R Z5673 u38 38) u102 102),(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R u94 (R Z1552 u90 90) 94) u96 96)⟩,⟨(R u49 Z2598 49),(R Z6710 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R (R Z7317 u24 24) u83 83) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z714 94),(R Z4921 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1989,Z5972,Z1989,Z1989⟩,⟨Z2792,Z6825,Z2792,Z2792⟩,⟨Z3680,(R (R Z7555 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z154,Z4026,Z154,Z154⟩,⟨Z1051,Z5193,Z1051,Z1051⟩,⟨(R u108 Z2271 108),(R Z6196 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),(R (R Z7052 u82 82) u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4436 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1393 u83 83),(R (R Z5384 u38 38) u102 102),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7199 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5773 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,Z6735,Z2667,Z2667⟩,⟨Z3500,(R (R Z7402 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z4951 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6040 u83 83),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6887 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3745,Z7643,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R Z7758 u122 122),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2128,(R Z6102 u82 82),Z2128,Z2128⟩,⟨(R u104 Z2902 104),(R Z6915 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1122 94),Z5243,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2340,(R Z6242 u83 83),Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z7098,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4576 u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5474 u38 38) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6563,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,(R Z7248 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4804 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R (R Z5803 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2700,(R Z6762 u82 82),Z2700,Z2700⟩,⟨Z3595,(R (R Z7497 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7852 u122 122),(R u1 Z40 1)⟩,⟨Z927,(R Z5055 u76 76),Z927,Z927⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨(R u26 Z2978 26),(R (R Z6955 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z270 u38 38),Z4164,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z5281 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,(R Z6348 u122 122),Z2367,Z2367⟩,⟨(R u94 Z3219 94),Z7142,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4612 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R Z5611 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6628 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7281 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4875 u38 38) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1892 u38 38),Z5840,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R (R Z6796 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3642,(R (R Z7528 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1016,(R (R Z5158 u38 38) u102 102),Z1016,Z1016⟩,⟨(R Z2212 u44 44),(R (R Z6171 u82 82) u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7035 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4244,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5348,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R Z2396 u102 102),(R (R Z6387 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z7173 u82 82) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4692,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5688,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6716,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R Z7334 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z719,(R Z4929 u76 76),Z719,Z719⟩,⟨(R u104 Z2004 104),Z5991,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2801,Z6842,Z2801,Z2801⟩,⟨Z3688,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,⟨Z1058,(R (R Z5199 u38 38) u102 102),Z1058,Z1058⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6203 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3115,Z7069,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z344 79),(R Z4476 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1397 26),(R (R Z5388 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2477 u44 44),(R Z6448 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4761,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1735 u38 38),(R Z5783 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2671,Z6740,Z2671,Z2671⟩,⟨Z3517,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),(R Z4965 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z6048 u24 24) u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2846 127),Z6893,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,Z7649,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7768 u122 122),(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2134,(R Z6108 u83 83),Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6929 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4100 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2345,(R Z6280 u83 83),Z2345,Z2345⟩,⟨Z3175,(R Z7106 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4590 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5484,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7255 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z4862 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1812 u100 100),(R (R Z5808 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6775 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R (R Z7502 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R Z5064 u38 38) u102 102),Z970,Z970⟩,⟨Z2167,Z6139,Z2167,Z2167⟩,⟨Z2986,(R Z6970 u122 122),Z2986,Z2986⟩⟩,⟨⟨Z275,Z4202,Z275,Z275⟩,⟨Z1287,Z5288,Z1287,Z1287⟩,⟨(R Z2373 u38 38),(R (R Z6355 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3233 63),Z7148,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4620 u38 38) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 Z1535 94),(R (R Z5621 u38 38) u102 102),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2550 49),Z6668,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z7290 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u94 Z705 94),Z4903,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1897,Z5869,Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R (R Z6802 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3651,(R (R Z7535 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1020 u82 82) u83 83),(R (R Z5162 u38 38) u102 102),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨(R u108 Z2219 108),(R Z6176 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3073,(R Z7040 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),Z4320,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u31 31),(R (R (R Z5373 u38 38) u100 100) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2400 u102 102),(R (R Z6392 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),(R (R Z7185 u82 82) u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4708,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2645 u83 83),Z6722,(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3467,(R (R Z7369 u83 83) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z4936 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2010 104),Z6015,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2805 u102 102),Z6870,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3704,(R Z7596 u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z173,(R Z4052 u76 76),Z173,Z173⟩,⟨Z1072,Z5203,Z1072,Z1072⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6212 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3124,(R Z7081 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z354,Z4500,Z354,Z354⟩,⟨(R u32 Z1401 32),Z5398,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6472,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4780,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5788 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2680,Z6746,Z2680,Z2680⟩,⟨Z3528,(R Z7433 u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z754 79),(R Z4987 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2104,Z6063,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z6899,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,Z7656,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,Z7683,(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z5015 u76 76) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2110,Z6079,Z2110,Z2110⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6904 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4072 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1083,(R Z5212 u100 100),Z1083,Z1083⟩,⟨Z2326,(R Z6223 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3138 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4556 u38 38) u100 100) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1408 26),Z5415,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2515 49),Z6535,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7218 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,(R Z4789 u100 100),Z618,Z618⟩,⟨Z1765,(R (R Z5796 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2691,(R Z6751 u82 82),Z2691,Z2691⟩,⟨Z3566,(R Z7460 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7795 u122 122),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5039 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6943,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5274 u100 100),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2352,Z6302,Z2352,Z2352⟩,⟨(R Z3200 u30 30),Z7128,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4601 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1479 94),Z5492,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R (R Z7264 u82 82) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z676,(R (R Z4868 u38 38) u102 102),Z676,Z676⟩,⟨Z1822,(R (R Z5814 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2738 113),Z6783,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R (R Z7509 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,Z5098,Z979,Z979⟩,⟨(R u108 Z2177 108),Z6155,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),Z6998,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z287,(R (R Z4218 u38 38) u102 102),Z287,Z287⟩,⟨(R u26 Z1297 26),Z5309,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2381,(R (R Z6367 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7162 u122 122),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4652,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),Z5652,(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6700 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3439,(R (R (R Z7310 u24 24) u83 83) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u94 Z711 94),(R Z4916 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1922 u102 102),(R Z5962 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2783,Z6819,Z2783,Z2783⟩,⟨Z3666,(R (R Z7543 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u100 100),Z141,Z141⟩,⟨Z1039,Z5168,Z1039,Z1039⟩,⟨Z2230,(R Z6188 u82 82),Z2230,Z2230⟩,⟨(R Z3095 u44 44),(R Z7049 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),Z4348,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1389 u83 83),(R Z5381 u100 100),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7193 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4732,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R Z6732 u83 83),Z2664,Z2664⟩,⟨Z3495,(R (R Z7398 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R Z4945 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2066 104),(R Z6034 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2815 63),(R Z6883 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,(R Z7629 u122 122),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7740 u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨Z2896,(R Z6911 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1110 94),(R Z5237 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2331,(R (R Z6230 u82 82) u122 122),Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4566 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1413 32),(R Z5466 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z7228 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4794,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R (R Z5800 u38 38) u102 102),Z1786,Z1786⟩,⟨(R Z2697 u100 100),(R Z6756 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3589,(R Z7488 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R Z7839 u122 122),(R u1 Z37 1)⟩,⟨Z887,(R Z5047 u76 76),Z887,Z887⟩,⟨Z2153,Z6124,Z2153,Z2153⟩,⟨(R u26 Z2969 26),(R (R Z6949 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z261,(R Z4152 u100 100),Z261,Z261⟩,⟨Z1273,(R (R Z5278 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2360,Z6335,Z2360,Z2360⟩,⟨(R u94 Z3213 94),(R Z7136 u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4607 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1483 94),Z5594,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2543 49),Z6619,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z7271 u82 82) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4872 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5834,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),(R Z6792 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R (R Z7523 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z986,(R Z5150 u100 100),Z986,Z986⟩,⟨Z2209,(R Z6166 u122 122),Z2209,Z2209⟩,⟨(R u127 Z3056 127),(R Z7026 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4232,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1304 26),Z5326,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2390,(R (R Z6379 u24 24) u88 88),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7170,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z481,Z4680,Z481,Z481⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5674 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6713,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R (R (R Z7318 u24 24) u83 83) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z715,(R Z4924 u76 76),Z715,Z715⟩,⟨(R Z2001 u40 40),(R (R Z5974 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2794,Z6826,Z2794,Z2794⟩,⟨Z3683,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,⟨Z1052,Z5195,Z1052,Z1052⟩,⟨(R u108 Z2274 108),(R Z6199 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,(R (R (R Z7054 u24 24) u83 83) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z340 79),Z4444,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5385 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6435,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7201 u82 82) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4744 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,(R Z5775 u100 100),Z1712,Z1712⟩,⟨Z2668,Z6736,Z2668,Z2668⟩,⟨Z3505,(R (R Z7407 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6044,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2837 127),Z6888,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,Z7644,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7763,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2130,(R Z6103 u82 82),Z2130,Z2130⟩,⟨(R Z2907 u88 88),(R (R Z6916 u82 82) u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4092 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5245,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2342,(R Z6244 u83 83),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7101,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4580 u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5476 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6566 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7251 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),Z4837,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R (R Z5804 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2706 49),(R (R Z6763 u82 82) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R (R Z7498 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R Z5056 u76 76),Z938,Z938⟩,⟨(R u108 Z2163 108),Z6134,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2981 26),(R (R Z6956 u24 24) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z271 u38 38),Z4176,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z5282 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2369 u38 38),(R (R Z6350 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3223 94),Z7143,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4614 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5613 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6659,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R (R Z7282 u82 82) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R Z697 u30 30),Z4888,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1893 u38 38),Z5843,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R (R Z6797 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3644,(R (R Z7529 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z5159 u38 38) u102 102),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6172 u82 82) u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7036 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,(R (R Z4278 u38 38) u102 102),Z300,Z300⟩,⟨Z1341,Z5350,Z1341,Z1341⟩,⟨Z2397,(R (R Z6388 u24 24) u88 88),Z2397,Z2397⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7174 u24 24) u82 82) u83 83) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4696,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z5694,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,⟨(R u113 Z2623 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,(R Z7353 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z726 15),(R Z4930 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2006 104),Z5999,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2802 u102 102),Z6844,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3697,(R (R Z7564 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z162,Z4040,Z162,Z162⟩,⟨Z1063,Z5200,Z1063,Z1063⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6204 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3116 108),Z7070,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4478 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1398 26),(R (R Z5389 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6455,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z576,Z4768,Z576,Z576⟩,⟨Z1736,(R Z5784 u100 100),Z1736,Z1736⟩,⟨Z2672,Z6742,Z2672,Z2672⟩,⟨Z3521,(R Z7422 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4981 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6895,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,Z7650,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7770,(R u65 Z28 65)⟩,⟨Z811,(R Z5029 u76 76),Z811,Z811⟩,⟨Z2135,Z6111,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6931 u83 83) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4104 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R Z5270 u100 100),Z1171,Z1171⟩,⟨Z2347,(R (R Z6290 u83 83) u122 122),Z2347,Z2347⟩,⟨Z3177,Z7108,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4592 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6586,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R (R Z7256 u82 82) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z659 79),(R Z4863 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1813 u100 100),(R (R Z5810 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6776 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R (R Z7503 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z5066,Z972,Z972⟩,⟨Z2169,Z6140,Z2169,Z2169⟩,⟨Z3018,Z6972,Z3018,Z3018⟩⟩,⟨⟨Z276,Z4204,Z276,Z276⟩,⟨(R u26 Z1290 26),Z5294,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2374 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3234 63),Z7150,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z463,Z4624,Z463,Z463⟩,⟨(R u94 Z1536 94),(R (R Z5622 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2551 49),(R Z6672 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R (R Z7291 u82 82) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z706,(R Z4904 u76 76),Z706,Z706⟩,⟨Z1911,Z5872,Z1911,Z1911⟩,⟨(R Z2777 u38 38),(R (R Z6803 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3654,(R (R Z7536 u24 24) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1021 u83 83) u88 88),(R (R Z5163 u38 38) u102 102),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u108 Z2223 108),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3082,(R Z7043 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z309 15),(R Z4332 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z5375 u100 100),Z1370,Z1370⟩,⟨Z2401,(R (R Z6394 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R (R Z7186 u82 82) u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4712,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6728,Z2647,Z2647⟩,⟨Z3488,(R (R Z7376 u83 83) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4937 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2013 104),Z6023,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,(R Z6873 u122 122),Z2806,Z2806⟩,⟨Z3706,(R Z7604 u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z179,(R Z4054 u76 76),Z179,Z179⟩,⟨Z1074,Z5204,Z1074,Z1074⟩,⟨Z2295,(R Z6218 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z364,Z4512,Z364,Z364⟩,⟨Z1404,Z5399,Z1404,Z1404⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6487,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3291 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4781,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5789 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2682,(R Z6747 u122 122),Z2682,Z2682⟩,⟨Z3536,Z7444,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z755 79),(R Z4989 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2105,Z6066,Z2105,Z2105⟩,⟨Z2855,(R Z6900 u122 122),Z2855,Z2855⟩,⟨Z3763,Z7657,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R Z7684 u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z5017 u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2115,Z6080,Z2115,Z2115⟩,⟨Z2886,(R Z6907 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4076 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1086,(R (R Z5213 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2327,(R Z6226 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4560 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1410 26),Z5417,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),Z6539,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R Z7219 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4790 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5797 u38 38) u102 102),Z1770,Z1770⟩,⟨(R Z2694 u100 100),(R Z6752 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3572,Z7462,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7807 u122 122),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2144,Z6119,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R Z6945 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4114 u76 76),Z244,Z244⟩,⟨(R Z1181 u83 83),(R Z5275 u100 100),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2354,Z6304,Z2354,Z2354⟩,⟨(R Z3201 u30 30),Z7131,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4604 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1480 94),Z5505,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),Z6615,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,(R Z7266 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z680,(R (R Z4869 u38 38) u102 102),Z680,Z680⟩,⟨Z1828,(R (R Z5815 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z6784,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R Z7510 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R Z5118 u38 38) u102 102),Z980,Z980⟩,⟨Z2180,Z6156,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z7006,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z290,(R (R Z4219 u38 38) u102 102),Z290,Z290⟩,⟨(R u26 Z1298 26),(R (R Z5318 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2384,(R (R Z6370 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7167,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z474,Z4664,Z474,Z474⟩,⟨(R (R u94 Z1550 94) u96 96),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨Z2594,Z6703,Z2594,Z2594⟩,⟨Z3451,(R (R (R Z7311 u24 24) u83 83) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z712,(R Z4917 u76 76),Z712,Z712⟩,⟨Z1923,(R Z5963 u82 82),Z1923,Z1923⟩,⟨Z2788,Z6820,Z2788,Z2788⟩,⟨Z3668,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4016 u38 38) u102 102),Z148,Z148⟩,⟨Z1046,Z5174,Z1046,Z1046⟩,⟨Z2241,(R Z6194 u82 82),Z2241,Z2241⟩,⟨(R Z3096 u44 44),(R Z7050 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4356,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R (R Z5382 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6404,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z7194 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5770 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6733,Z2665,Z2665⟩,⟨Z3496,(R (R Z7399 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R Z4948 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2076 104),(R Z6035 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2820 63),(R Z6884 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3724,(R Z7631 u122 122),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7756,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2122,Z6096,Z2122,Z2122⟩,⟨(R u104 Z2897 104),(R Z6913 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1111 94),(R (R Z5238 u38 38) u102 102),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2338,(R (R Z6232 u82 82) u122 122),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,(R Z4568 u100 100),Z390,Z390⟩,⟨Z1429,(R Z5469 u100 100),Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6558,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7229 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),Z4795,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R (R Z5801 u38 38) u102 102),Z1787,Z1787⟩,⟨(R Z2698 u100 100),(R Z6760 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3591,(R (R Z7489 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7841 u122 122),(R u1 Z38 1)⟩,⟨Z922,(R Z5050 u76 76),Z922,Z922⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R u26 Z2972 26),(R (R Z6950 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z268,(R (R Z4154 u38 38) u102 102),Z268,Z268⟩,⟨Z1274,(R (R Z5279 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2361,Z6343,Z2361,Z2361⟩,⟨Z3217,Z7139,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4608 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6623,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7279 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4873 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨Z2750,(R (R Z6793 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3639,(R (R Z7525 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R Z5153 u100 100),Z990,Z990⟩,⟨(R Z2210 u44 44),(R Z6168 u122 122),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3057 127),(R Z7033 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4238,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1308 26),(R Z5342 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2393,(R (R Z6380 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R Z7171 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z492,Z4684,Z492,Z492⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5676 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6714 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R (R (R Z7319 u24 24) u83 83) u88 88) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4927 u76 76) u100 100),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z2002 u40 40),(R (R Z5975 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z6827,Z2797,Z2797⟩,⟨Z3684,(R (R Z7561 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,⟨Z1053,Z5196,Z1053,Z1053⟩,⟨(R u108 Z2280 108),(R Z6200 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),(R Z7065 u83 83),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4456,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5386 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2454,Z6438,Z2454,Z2454⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1733 u38 38),(R Z5778 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2669,Z6738,Z2669,Z2669⟩,⟨Z3506,(R (R Z7408 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R Z4959 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6046 u24 24) u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2840 127),Z6889,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3747,Z7646,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R Z7765 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2131,(R Z6104 u82 82),Z2131,Z2131⟩,⟨Z2912,(R (R (R Z6918 u24 24) u83 83) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),(R Z4096 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5249 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2343,(R Z6264 u83 83),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7104,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4582 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5477 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7253 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R Z5806 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R (R Z6765 u24 24) u83 83) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7499 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5060,Z940,Z940⟩,⟨(R u108 Z2164 108),Z6135,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u26 Z2983 26),(R (R Z6957 u24 24) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z5283 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2370 u38 38),(R (R Z6351 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3224 u122 122),(R Z7144 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z455,(R (R Z4616 u38 38) u102 102),Z455,Z455⟩,⟨Z1499,(R (R Z5618 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6662,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R Z7287 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z702,Z4893,Z702,Z702⟩,⟨(R Z1894 u38 38),Z5859,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6798 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3647,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3939 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R Z5160 u38 38) u102 102),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u108 Z2217 108),(R Z6174 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3068,(R Z7038 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4280 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1362 u31 31),(R (R Z5354 u38 38) u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2398 u102 102),(R (R Z6390 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R (R Z7179 u82 82) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4700,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u113 Z2632 113),Z6719,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z7359 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),(R Z4933 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),Z6000,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2803 u102 102),(R Z6847 u122 122),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3701,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,⟨Z1070,Z5201,Z1070,Z1070⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6210 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3117 108),Z7079,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z349,(R (R Z4480 u38 38) u102 102),Z349,Z349⟩,⟨(R u32 Z1399 32),Z5390,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6456,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3272 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z579,(R Z4774 u100 100),Z579,Z579⟩,⟨(R Z1737 u38 38),(R Z5785 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2673,Z6744,Z2673,Z2673⟩,⟨Z3524,Z7424,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,Z6054,Z2084,Z2084⟩,⟨(R u127 Z2849 127),Z6897,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,(R Z7651 u122 122),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,Z7783,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2136,(R (R Z6114 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4106 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5271 u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2348,(R (R Z6292 u83 83) u122 122),Z2348,Z2348⟩,⟨Z3189,Z7112,Z3189,Z3189⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4593 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5489,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2535 113),Z6587,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7257 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z4864 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1814 u100 100),(R (R Z5811 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6777 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,(R (R Z7504 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z5069,Z973,Z973⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,⟨(R u63 Z3024 63),Z6979,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z281,(R Z4214 u100 100),Z281,Z281⟩,⟨(R u26 Z1291 26),Z5297,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2377,(R (R Z6363 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7151 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 Z469 26),Z4634,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u94 Z1546 94),(R (R Z5624 u38 38) u102 102),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2568 113),Z6690,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R (R Z7292 u82 82) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4911 u76 76) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1918 u102 102),Z5958,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u38 38),(R (R Z6804 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3661,(R (R Z7537 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5164 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 Z2224 108),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,(R Z7044 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4334 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,(R Z5378 u100 100),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z7187 u82 82) u83 83) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2653,Z6729,Z2653,Z2653⟩,⟨Z3489,(R Z7392 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4942 u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,Z6024,Z2029,Z2029⟩,⟨(R u63 Z2808 63),Z6878,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,(R Z7611 u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4056 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1075,Z5205,Z1075,Z1075⟩,⟨Z2300,(R Z6219 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4553 u38 38) u100 100) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5400,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u49 Z2509 49),Z6488,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4783,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5791 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2684,(R (R Z6748 u82 82) u83 83),Z2684,Z2684⟩,⟨Z3538,Z7450,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨Z2859,(R (R Z6901 u82 82) u83 83),Z2859,Z2859⟩,⟨Z3764,Z7658,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33272 ok33272)
