import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 7453313361573549899818) (lf 57349)) (node (lf 417827) (lf 12214255640) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 1080973869785677896) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 8117477194329896861704) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 1597464) (lf 8707854095871248138296) (lf 2885787659)) (node (lf 102816619585683) (lf 864776895999770652) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617996332616565440534) (lf 666607518017028104) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 891794094777729044) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 12886237248) (lf 8707809069770579001418) (lf 10403094675)) (node (lf 8120639541) (lf 105565196386356) (lf 8120639541) (lf 8120639541)) (node (lf 138553297944732) (lf 828755794152849450) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 9003001981259928535060) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477269) (lf 1080943082922508304) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 109963645616186) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 666607517010395144) (lf 16040911047) (lf 16040911047)) (node (lf 3309885) (lf 1098987168514752548) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335435) (lf 3277173) (lf 828760193340211250) (lf 1335435)) (node (lf 466953) (lf 13422362648) (lf 466953) (lf 466953)) (node (lf 1071978770998018190) (lf 123159664394326) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306159701) (lf 666609713080860684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887580933094851559428) (lf 10469531676) (lf 129749620490300) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 10469965852) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 765688908842614796) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653533) (lf 765693304540315668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83417800140907063963435012) (lf 13826023502) (lf 1099008059235991632) (lf 83417800140907063963435012)) (node (lf 67623924949035) (lf 138550545711156) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450596896) (lf 134148203995196) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178773) (lf 882798990016725028) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 7084387473004291375120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 990866690986508296) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 134154915053604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 945857082320977976) (lf 9463472261)) (node (lf 1941645) (lf 123153356161048) (lf 1941645) (lf 1941645)) (node (lf 101553901350691461298454544) (lf 8043744299713359953998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 134706416615604) (lf 76969840787468) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3154255887) (lf 837768497676632116) (lf 8117477227315245695044) (lf 3154255887)) (node (lf 101167217918100) (lf 98967723868206) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139083) (lf 12818104356) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 882786895388966932) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 113262784577614) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 8855274924974350483510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1062960569982378058) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 101159096746020) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 9664659472) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 7896134310629814681664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868458) (lf 8117333079141820743688) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162451) (lf 118759604289574) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 8117459206319666413624) (lf 1122313)) (node (lf 1581201) (lf 6863008536317934354460) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 8855446081551400173658) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 7748524300655548481548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035172900632860393480) (lf 1008913531129298998) (lf 909835981749305414) (lf 10035172900632860393480)) (node (lf 1107989974287310998) (lf 1080959575597416494) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 68725718605909) (lf 115455096930340) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 972886381095862292) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 1080983764853276739) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 827461) (lf 630578717172793352) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 120952453562404) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 1134992876326060056) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 119860189937736) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 1098953083654209544) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 990899676335603750) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 882798990016872490) (lf 155659)) (node (lf 6778429477) (lf 100063611633688) (lf 6778429477) (lf 6778429477)) (node (lf 61028331806795) (lf 119860592590926) (lf 61028331806795) (lf 61028331806795)) (node (lf 7718199347) (lf 118756383260680) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 123158389325848) (lf 909834881834975292) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 9298023790048298139676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 882780300131205128) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 118757188206612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 963877535526600768) (lf 1098997069891141706) (lf 14161207443)) (node (lf 66524816023577) (lf 864790092555223092) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 882803389875388466) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 4026843172) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 85771570872336) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 117660227125306) (lf 1613893) (lf 1613893)) (node (lf 8121016393) (lf 9002677715489687502856) (lf 8121016393) (lf 8121016393)) (node (lf 3408193) (lf 1098989367538040868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 118759201669170) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 688152) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523123217) (lf 123159932829786) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 765688905285795852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1206980094371930116) (lf 963877533110681628) (lf 1062964968028782652) (lf 1206980094371930116)) (node (lf 64325524332597) (lf 927827293198991388) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564376776) (lf 945832893937762316) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609606975708) (lf 801722101559345172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99516339626117) (lf 14362894422) (lf 9003002015344788996178) (lf 99516339626117)) (node (lf 138001260109995) (lf 1080962874132299828) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564942040) (lf 118760409915460) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326229) (lf 118758664650788) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 8265006115321614434320) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 109964048269376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 801715503818391560) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 828755793682972710) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 1098979471933276216) (lf 13221601413)) (node (lf 61026049810471) (lf 6862972507520915324956) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 1008919574282502222) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1098955282677284876) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1008905283517022260) (lf 990899676335702084) (lf 9731956875)) (node (lf 1499191) (lf 7084387489496965791790) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 105015708942372) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 945837291111677972) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 119859854393428) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 105565330604086) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1062964968028889170) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 101160438923300) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 1008885487811330064) (lf 1564827) (lf 1564827)) (node (lf 4899528773) (lf 1135012667535818816) (lf 4899528773) (lf 4899528773)) (node (lf 16175177963) (lf 8117369107938839773192) (lf 16175177963) (lf 16175177963)) (node (lf 3342675) (lf 107756703416358) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899151881) (lf 981891930814890000) (lf 8117477220718175928376) (lf 4899151881)) (node (lf 1466419) (lf 8043600157037493141532) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 9298239996915272777818) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332443) (lf 945832893065330700) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035389081661512712200) (lf 864793393975787578) (lf 1062958370958999622) (lf 10035389081661512712200)) (node (lf 3825655861) (lf 1008901982096457774) (lf 3825655861) (lf 3825655861)) (node (lf 53332555767837) (lf 120959097602084) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969249) (lf 9002920916466635718676) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 123156242038880) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 8855401025763917086774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 7305541231908302716936) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 909834881834975268) (lf 3227955) (lf 3227955))) (node (node (lf 6510092321) (lf 819754091852234776) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 7748515291257270468616) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 945866977925742630) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 7748542331546732412970) (lf 1204357)) (node (lf 2617548809) (lf 900825483422728216) (lf 2617548809) (lf 2617548809)) (node (lf 100949364644900102929432590) (lf 138552290541646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 8117513223126915891208) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 990899676335603772) (lf 13624270987)) (node (lf 33538930286643) (lf 8855337961075482624028) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 118756383383560) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 801722100888158228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 990907372917112912) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 9298059832039456702516) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 909832140437930040) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 5369020452) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 95667175669776) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 12483231802) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 991345) (lf 828737101985251336) (lf 991345) (lf 991345)) (node (lf 3522881) (lf 129749620490276) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 8117450195821876772914) (lf 2483101701)) (node (lf 11745452171) (lf 16107044888) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 131956428636256) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434528969722038816768052) (lf 909804095509135372) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86321394720901) (lf 1008913529384468508) (lf 134154915053628) (lf 86321394720901)) (node (lf 33538661720085) (lf 1134992876326518812) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 81370236092436) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 828743699323617300) (lf 1056891) (lf 1056891))) (node (node (lf 98966046916740) (lf 15033720928) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078634) (lf 9298122882434240004148) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564909216) (lf 945864779774967878) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473689) (lf 828760191729549348) (lf 3473689) (lf 3473689))) (node (node (lf 516123) (lf 8043681215233716191248) (lf 516123) (lf 516123)) (node (lf 113812943986823) (lf 113262583201856) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 74772159709192) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 828760191729549350) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 7748515317645549535288) (lf 4764803079)) (node (lf 11745452175) (lf 7084360458003596869660) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 123153356161108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 7453313345080875483148) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 837769597188259894) (lf 8117513256112264724548) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 107758515421220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 1098959680723976212) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 1008923975214694486) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11658900734477227950108) (lf 864791192066850870) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 120960775348316) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1062950674377408548) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 9298167898639304491024) (lf 1564815) (lf 1564815)) (node (lf 5436416069) (lf 8855446067257749012544) (lf 5436416069) (lf 5436416069)) (node (lf 16980517101) (lf 828737103596027912) (lf 16980517101) (lf 16980517101)) (node (lf 3359063) (lf 14496006182) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900799099506311300) (lf 1134996725959720976) (lf 1098979471933440056) (lf 900799099506311300)) (node (lf 92487031319406406334308386) (lf 102265050841116) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995510293) (lf 105013293342740) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 1062968268711362572) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 963872585778118714) (lf 990910678565617734) (lf 10805715085)) (node (lf 35737953558553) (lf 819754096281436212) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839366271999406669852) (lf 134153237332004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050849) (lf 1062930883168305172) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 1135039058432458864) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 1008906380142968886) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 990899676335603748) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 98961684070424) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 981894675970031688) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 134148203872294) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 8707809052178392956970) (lf 1204359)) (node (lf 319497) (lf 1008911876090232856) (lf 319497) (lf 319497)) (node (lf 131405532684431) (lf 16107044948) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1062968268442927112) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 118760812396604) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 117658213859356) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 1098953083654496264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 81369229475860) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190542357) (lf 1008916278633300040) (lf 129756868477008) (lf 46731190542357)) (node (lf 1531963) (lf 119858847760436) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 108858027065404) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408145) (lf 129749620146212) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682637) (lf 8264952072126085890064) (lf 121506840682637) (lf 121506840682637)) (node (lf 109964384813188) (lf 1135009369000935482) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 909801896485879816) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 1062964968028782628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 9003001997752602951730) (lf 4630618117)) (node (lf 15771984011) (lf 981902372551442456) (lf 15771984011) (lf 15771984011)) (node (lf 12396716473473078771784) (lf 138554572243056) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104664461493) (lf 1062926485121433612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 702640716170477700) (lf 11678277678) (lf 972886384317087812) (lf 702640716170477700)) (node (lf 101716973740181) (lf 9298167905236374257692) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 118757188689940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 972878684514353172) (lf 974959) (lf 974959))) (node (node (lf 1677910035) (lf 1335416) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026805) (lf 9298167918430513791028) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1098987168514957382) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 118759201587236) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 117657408552976) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 123158187999296) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1062924286098194440) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 882806686598234150) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 1581231) (lf 8043591149838238384156) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 8265123247394833252438) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 7305793435686459179020) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 13087719478) (lf 1062968272469459012) (lf 13892968591)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 111057050353700) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598984) (lf 1008926174237950042) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1098999263142862940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 111055640952868) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 1135012667536113728) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 74772159889416) (lf 7584211023) (lf 7584211023)) (node (lf 3539287) (lf 909834881834975270) (lf 3539287) (lf 3539287)))) (node (node (node (lf 109960827576452) (lf 102265520603160) (lf 9002956965054864048184) (lf 109960827576452)) (node (lf 100617462112403) (lf 837755300651417628) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262509879316) (lf 107764958093380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846250203) (lf 801722100888141844) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 102265521111098) (lf 118760812445770) (lf 3422724115)) (node (lf 66524279136281) (lf 8264979113515059462196) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 107758515421222) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 9002956945263654748180) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 864770297587499024) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 8265006138411358617658) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 6567707497755597504520) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 108857020432420) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1135006070465789976) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 1135017065582329928) (lf 120410416439435) (lf 120410416439435)) (node (lf 8657969233) (lf 8707754990291166740488) (lf 8657969233) (lf 8657969233)) (node (lf 3195235) (lf 129756868476966) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 828755795293700138) (lf 90117)) (node (lf 1400995) (lf 100061195714584) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1135017065582624840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 8707773004689676255240) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 13086916632) (lf 9003002001051137835064) (lf 5033271307)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 74773166325768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 909808493555646484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 12885450816) (lf 9002956974950468698186) (lf 12013707411)) (node (lf 66524279119897) (lf 864790090139303988) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295900) (lf 860288695306485802) (lf 138553499295900) (lf 138553499295900)) (node (lf 3227907) (lf 93461307244580) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 6641530507245635469328) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 900822185693216826) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3326269) (lf 111056043720740) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1597579) (lf 3309941) (lf 972878686527619122) (lf 1597579)) (node (lf 1333096278577676296) (lf 109956800512024) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8781650092016033906830) (lf 131955757547606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 7231790286609372577804) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1206973497100812292) (lf 13087506460) (lf 134148203872316) (lf 1206973497100812292)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159866687688) (lf 882782499154460684) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664527069) (lf 765693305882492948) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840614172431630340) (lf 1335380) (lf 990910679370924114) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 927840484922605620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474265) (lf 891820484734795844) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227925) (lf 909820588183601188) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 102264245534736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47833655336967) (lf 9298167921729048674362) (lf 47833655336967) (lf 47833655336967)) (node (lf 7181262891) (lf 1062924286098178056) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 1062970465587003428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 118759604322360) (lf 10000343173)) (node (lf 15839084684) (lf 1135030259721961496) (lf 15839084684) (lf 15839084684)) (node (lf 12396716473473078722576) (lf 963883578008715342) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135041812513980596) (lf 882782497342275596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 864790095440904244) (lf 9002920942854914785348) (lf 5301739535)) (node (lf 134152768102578) (lf 810743596075876398) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 105014769303588) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 891794094777925652) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 981897981551394894) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 837769594302578742) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 134148203872319) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 882806686598234148) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 1008911876090396736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 7231925392399170682888) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 990893079265738790) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1677860873) (lf 10939924496) (lf 909828285167910968) (lf 1677860873)) (node (lf 1974465) (lf 7084369465202851627036) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 1008926171352268890) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 972886380558991372) (lf 2056315) (lf 2056315))) (node (node (lf 10035389073414974177288) (lf 1080963977066709046) (lf 9002920943954426413126) (lf 10035389073414974177288)) (node (lf 1107989974220161174) (lf 95665565368366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294557) (lf 14497079332) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1008906378532257846) (lf 1564847) (lf 1564847)) (node (lf 827429) (lf 6789032397843495747592) (lf 827429) (lf 827429)) (node (lf 3457327) (lf 129749620326436) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 810743593928343576) (lf 6509830169) (lf 6509830169)) (node (lf 110514207752328) (lf 123158724870216) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194343) (lf 7305793433487435923464) (lf 16175194343) (lf 16175194343)) (node (lf 3244381) (lf 1062957271447273510) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 7453367404769078444074) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 864793387331960856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 123159127523406) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 990866690986868744) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 131952334995480) (lf 107757508788284) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 109961632350236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 891787499385962504) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329235005) (lf 990873288056274964) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 8707854105766852788298) (lf 12013756563)) (node (lf 8120639513) (lf 9298023803242437673012) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 97862910869554) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 107756703236132) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 702640712344371216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910847266882) (lf 119859250413626) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121098341) (lf 74769341120520) (lf 8121098341) (lf 8121098341)) (node (lf 3440961) (lf 115454224498724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1098976173398392882) (lf 1089541)) (node (lf 10994736874783047434250) (lf 14362001432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 131956025983066) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 828739301008506892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720907) (lf 981874339434151964) (lf 1098993765584617532) (lf 86321394720907)) (node (lf 31339638464533) (lf 1008892084881096732) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 118756651819020) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606910172) (lf 801722102901522452) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 810733704834072708) (lf 14631067738) (lf 1098999269853921372) (lf 810733704834072708)) (node (lf 138001260109979) (lf 1135006070466052148) (lf 138001260109979) (lf 138001260109979)) (node (lf 1013431976714764448) (lf 990899676537126980) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375385) (lf 990885382684229668) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 9298023783451228373008) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 828737101985267720) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 93462515236902) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 61026049810447) (lf 95667980976156) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438020456222141603906) (lf 1080977168320561230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7231925394598193938444) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 1080962874132037667) (lf 1062957271447371844) (lf 9731956871)) (node (lf 31339772796967) (lf 102266258800686) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 12818284580) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 118757188403220) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 123156241842260) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 864791189650931766) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 1098993765584617535) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 945857082320945188) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 1080943082922999824) (lf 1826971) (lf 1826971)) (node (lf 5436416071) (lf 8043744292016778559552) (lf 5436416071) (lf 5436416071)) (node (lf 16980484331) (lf 9002812823478508863496) (lf 16980484331) (lf 16980484331)) (node (lf 3375445) (lf 108856349261862) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110510650499207) (lf 1008895936393117712) (lf 945857082321141816) (lf 110510650499207)) (node (lf 32439284441139) (lf 819740902141902876) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1080987063925211232) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 118756651696140) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 12483584058) (lf 1098987168514834502) (lf 9731956877)) (node (lf 31339772813337) (lf 6863008549512073887796) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057693) (lf 120952655151140) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 945837291111841812) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 123158389522528) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 8265123229802647207990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 7453115184498247565320) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 107757508788260) (lf 3277107) (lf 3277107))) (node (node (lf 10805813393) (lf 864790088797028376) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 927851480038883400) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 972885280778911752) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 118760812396582) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 945849385739747370) (lf 1335429)) (node (lf 319525) (lf 12885426200) (lf 319525) (lf 319525)) (node (lf 131405532717255) (lf 14362001492) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 8707809033486695284744) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 819744752848519196) (lf 1098986069003108412) (lf 11476885643)) (node (lf 31339638579237) (lf 9298059818845317169180) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 990866690986729480) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 828743699055034388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 13423108168) (lf 1062964968028782672) (lf 1220629)) (node (lf 12416630964) (lf 113261777895476) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 105015709139000) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 115454224154660) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 6862999522521609830416) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 138550948364346) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 925769) (lf 74770817515528) (lf 925769) (lf 925769)) (node (lf 3547567) (lf 134148203872292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 891810588123512882) (lf 4630585349)) (node (lf 15772016811) (lf 983064) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 15033368672) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676543674628493180980) (lf 76971182948364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940485) (lf 1080953531236483100) (lf 1098999263142838332) (lf 9731940485)) (node (lf 64325524299813) (lf 8043744272225569259548) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 882786897200971796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 7231952420594004721684) (lf 1056887) (lf 1056887))) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 8265123228703135580212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 118760544133190) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 97860561813540) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 900799098364952592) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 12885590080) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 945830694041731080) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 97860561813542) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 105564055560256) (lf 972885284000137272) (lf 4765048839)) (node (lf 16040452267) (lf 98966515908636) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 1135030259721961556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 828739302619283468) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 864791194952532022) (lf 8707809066472044118084) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 113261375242286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 108864469516324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1008923977362178134) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11658900736126696718364) (lf 9298023804341949300790) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925283) (lf 129756868477023) (lf 1925283) (lf 1925283)) (node (lf 3375401) (lf 1098979471933243428) (lf 3375401) (lf 3375401))) (node (node (lf 8191210140627507527822) (lf 1080943083460100112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 9298167925027583557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484325) (lf 972878683709046792) (lf 16980484325) (lf 16980484325)) (node (lf 3408215) (lf 120952453562406) (lf 3408215) (lf 3408215)))) (node (node (node (lf 900799099506311300) (lf 89620666875928) (lf 972892980581646392) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 837755298235498524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 105015306608690) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 1098997065730392076) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715081) (lf 1008908582051905594) (lf 1062968272603676742) (lf 10805715081)) (node (lf 66524816023607) (lf 7084387492795500675124) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 134148203995172) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 1098959680724140052) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 702640708586242064) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 7379562422871689527354) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 9002641686692668473352) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 1062957271447273508) (lf 3424567) (lf 3424567))) (node (node (lf 15100813457) (lf 1008905279020367896) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 1008916274136907848) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 891787498379329544) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 118761349333030) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 990910676686569514) (lf 1335431)) (node (lf 3825508361) (lf 1080969471201902616) (lf 3825508361) (lf 3825508361)) (node (lf 1071978770998051014) (lf 983124) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 8707854069482969071624) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1098989367538040892) (lf 1155085)) (node (lf 33538661834773) (lf 119857237147676) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 666609717040283660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 945837291111497748) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46730922074117) (lf 1080973872671359048) (lf 134154915053648) (lf 46730922074117)) (node (lf 33539064487979) (lf 123157382692916) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 111057050353724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 134148203528228) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 8855247882485865283600) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 8043744288718243676218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 74772159692808) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 1098993765584617508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 882806686598266936) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 1008926169741606936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 16912449656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 138554908754148) (lf 1098955282677268492) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1171471) (lf 13087653934) (lf 9002902928456405270596) (lf 1171471)) (node (lf 134702591025331) (lf 9298239962830412316700) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439179) (lf 990873288258060308) (lf 121510733439179) (lf 121510733439179)) (node (lf 974943) (lf 8117396136133673811988) (lf 974943) (lf 974943))) (node (node (lf 1677910023) (lf 1597560) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026781) (lf 9298239976024551850036) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 945866978798223434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 990889780730806308) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 131954281152576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 1098953083654029320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260753) (lf 891813885987192870) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355835527) (lf 810737552788455440) (lf 891813886658396216) (lf 13355835527)) (node (lf 1433745) (lf 8264952078723155656732) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 8855419057754612645974) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1112522164304265398) (lf 882782498147827724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7600842263877932630150) (lf 107214598209590) (lf 1098997069488488516) (lf 7600842263877932630150)) (node (lf 855785096552530070) (lf 11677925422) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332555817045) (lf 12818448420) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067577) (lf 9002893894868871446548) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 1008926176385433690) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1099008059235991647) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 5369200676) (lf 3260715) (lf 3260715))) (node (node (lf 4362346525) (lf 10469212184) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 113263120072776) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 945830694041911304) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 107757508788262) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 105564055535640) (lf 990910677626093624) (lf 1138699)) (node (lf 133602945179827) (lf 9297996768450533867548) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544308438262509764628) (lf 115461539487826) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846250171) (lf 828743699055018004) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1135009371618508858) (lf 990902974870585418) (lf 5570207763)) (node (lf 35737953542169) (lf 8855274923874838855732) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499295962) (lf 6375997478) (lf 138553499295962) (lf 138553499295962)) (node (lf 1157563658807279808) (lf 990910675210174484) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15944730714125) (lf 9663873040) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 843847) (lf 666607515668217864) (lf 843847) (lf 843847)) (node (lf 3178813) (lf 945864778902454308) (lf 3178813) (lf 3178813))) (node (node (lf 303139) (lf 837769590141796376) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 8265123239698251857992) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242064) (lf 9002902895471056437256) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260771) (lf 134154915053606) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 972878685990748202) (lf 286725)) (node (lf 1466531) (lf 981884780365135896) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 13825114190) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 9002920909869565952008) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 119857706909720) (lf 9003074058645175894072) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 8855301932278463594524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 74773166342152) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558125) (lf 81369229459476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 13087801408) (lf 990910678834053194) (lf 14161191059)) (node (lf 4362543129) (lf 8265006135112823734324) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 882798991828877354) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 97859890626596) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 6862891436130552741904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 9298059835337991585850) (lf 1663171) (lf 1663171)) (node (lf 135255904018630) (lf 8117233999950018412552) (lf 135255904018630) (lf 135255904018630)) (node (lf 3350935) (lf 118760812396580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3342709) (lf 9002839868166017318962) (lf 1335443)) (node (lf 1400875) (lf 981894675969933336) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 14362280022) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867093) (lf 666609716033650700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1206980094371930122) (lf 89620667334684) (lf 118761349333052) (lf 1206980094371930122)) (node (lf 33538930286629) (lf 7896134290838605381660) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159866687688) (lf 891789698409218060) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 9002776801278559600660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83418980840616371454885892) (lf 1597524) (lf 1062968273408983122) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 981883680853753908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890961569) (lf 909834883244310596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277077) (lf 93463857414180) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 9297996761853464100880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848834) (lf 9298239979323086733370) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 1098953083654012936) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 1098999263142838308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 990893079265771576) (lf 13221568645)) (node (lf 1433647) (lf 131949449314328) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 138554908639412) (lf 945832893064986636) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3154239495) (lf 12080930868) (lf 945863679390908484) (lf 3154239495)) (node (lf 134152566751380) (lf 8264952088618760306734) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139035) (lf 93464864047140) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 909808493555843092) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 117660831105108) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9297996782744185028662) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 118761349439570) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 891813885987192868) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 927820693713305616) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1080969471202066496) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868452) (lf 801715505831755784) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277139) (lf 1062950674377408550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 13087408144) (lf 7748542339243313807416) (lf 40133852274697)) (node (lf 1974417) (lf 100066027552796) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 9298167939321234718810) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 9002902897670079692812) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728588) (lf 100066497855542) (lf 945864778902536262) (lf 10035389081661512728588)) (node (lf 1515577) (lf 8265123225404600696878) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 14496292900) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361555) (lf 1080987066810892384) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1080963973643927606) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 630578718649188360) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 134148203708452) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 837765192095219736) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303624) (lf 131954818023496) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194319) (lf 7453367386077380771848) (lf 16175194319) (lf 16175194319)) (node (lf 3277149) (lf 1098986069003108390) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 882798990822244394) (lf 1106053)) (node (lf 3691372583) (lf 12482723864) (lf 3691372583) (lf 3691372583)) (node (lf 61028197556239) (lf 131955220676686) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 1062924286098538504) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 10939727896) (lf 945863679390810172) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 7600959364060951412764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 909801897895477256) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 1062930883167944724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 9003002010946742485066) (lf 14161240211)) (node (lf 106115288719541) (lf 109963242962996) (lf 106115288719541) (lf 106115288719541)) (node (lf 778319) (lf 118759201955890) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 108856349081636) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280076) (lf 8043483056850111528976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868501719538221060) (lf 123157785346106) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121000009) (lf 765686706262540296) (lf 8121000009) (lf 8121000009)) (node (lf 3473729) (lf 14496170020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3424633) (lf 882803388868755506) (lf 872488965)) (node (lf 10994736881380117200906) (lf 14630469656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 14630715482) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 882782497342259212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940491) (lf 981891931620196380) (lf 120960775323708) (lf 9731940491)) (node (lf 64325255864357) (lf 1080949679992766492) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034163400) (lf 1062926485121916940) (lf 15034163400) (lf 15034163400)) (node (lf 1139548161054703836) (lf 972875385979420692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85771907383428) (lf 14631329882) (lf 1099008065946943596) (lf 85771907383428)) (node (lf 138001260044443) (lf 8043744285419708792884) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005191840) (lf 1062957271447494724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 1062942977795899428) (lf 3408153) (lf 3408153))) (node (node (lf 778273) (lf 109960827043856) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 8043681241621995257920) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 74770817531912) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 882798990016725030) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 7453367412465659838520) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 783712102706954268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 119854821228628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 7231952416195958210572) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 1080962877555081268) (lf 1098986069003206724) (lf 11745239183)) (node (lf 65424633258023) (lf 8855274920576303972398) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 6375833636) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 990873288056471572) (lf 2056383) (lf 2056383))) (node (node (lf 963870385950048390) (lf 123158389325908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658630518499585720348) (lf 8043645207327418089526) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892515) (lf 1098993770618060882) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 118759604289572) (lf 3260709) (lf 3260709))) (node (node (lf 1237135) (lf 8265123208911926280208) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 828737102253850632) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 5369200678) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110510650499205) (lf 1080953530431176720) (lf 118759604486200) (lf 110510650499205)) (node (lf 32439284424723) (lf 7084387479601361141788) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158293) (lf 9298240000213807661152) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 990868890010124300) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956873) (lf 13087752250) (lf 8707809067571555745862) (lf 9731956873)) (node (lf 66524279136309) (lf 7084369478396991160372) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 129755190755364) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 118757188567060) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 131952335061104) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 8855419040162426601526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 630578719991365640) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 945863679390810148) (lf 3309875) (lf 3309875))) (node (node (lf 12953329821) (lf 900818886352863256) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 8043708267617806041160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 8117450172732132589576) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 14496170022) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 118758664962090) (lf 1597573)) (node (lf 3825524745) (lf 105558753935384) (lf 3825524745) (lf 3825524745)) (node (lf 113813078204559) (lf 14630469716) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 9002956938666584981512) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 878301993364799516) (lf 1098987168514752572) (lf 13624369291)) (node (lf 31339638579221) (lf 113260167282716) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 81367887298580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46730922074131) (lf 13423370312) (lf 1098993765584617552) (lf 46730922074131)) (node (lf 12886417590) (lf 12080283700) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 101161445752888) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 14495825956) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 98965710602256) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 1008908577555513402) (lf 125907571875973) (lf 125907571875973)) (node (lf 991305) (lf 882780298319003656) (lf 991305) (lf 991305)) (node (lf 3178821) (lf 118761349333028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1098976173398556722) (lf 1409392645)) (node (lf 12550758539) (lf 16912449560) (lf 12550758539) (lf 12550758539)) (node (lf 62127843385361) (lf 138553498501216) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187076642734132) (lf 945832893064970252) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537279629) (lf 89620667629596) (lf 1099008059235991612) (lf 10537279629)) (node (lf 64325524299797) (lf 8265123215508996046876) (lf 64325524299797) (lf 64325524299797)) (node (lf 104575551798932480008470554) (lf 891794096455729172) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056863) (lf 828743700665794580) (lf 1056863) (lf 1056863))) (node (node (lf 98966516703364) (lf 16107462768) (lf 98966516703364) (lf 98966516703364)) (node (lf 1126004372998013082) (lf 9298140896832749518900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 990900776048754758) (lf 942181) (lf 942181)) (node (lf 3522841) (lf 882803388063301668) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 113259361976336) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 117660629778496) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 118756382916616) (lf 15772246187) (lf 15772246187)) (node (lf 3178833) (lf 882803388063301670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 1335363) (lf 8117450199120411656248) (lf 9597689991)) (node (lf 16040452239) (lf 810733700471226396) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1135039055815114836) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 972878683977482252) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 878307492667850806) (lf 9002956971651933814852) (lf 11745222791)) (node (lf 101717107957911) (lf 11677630510) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 108858027065380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 1080981569252753494) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 109963377180726) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 134154915053663) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 107756703416356) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 810733698323546136) (lf 1318945) (lf 1318945)) (node (lf 4899512329) (lf 1080969471739166784) (lf 4899512329) (lf 4899512329)) (node (lf 1135039063399416036) (lf 882780298319200264) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424599) (lf 129749620326438) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960357789828) (lf 107212852920344) (lf 8117513249515194957880) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 8264979100320919928860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 105015709261880) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 81366410887188) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 1008913531397734458) (lf 8707854103567829532742) (lf 720655664502898824)) (node (lf 3825655833) (lf 7379535397975390371892) (lf 3825655833) (lf 3825655833)) (node (lf 123709890977949) (lf 97862910623782) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 972892978165727252) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 810727101253746704) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 105565599039546) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 666607514057605128) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 1098986069003108388) (lf 3506487) (lf 3506487))) (node (node (lf 15101075617) (lf 1080962874132037656) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 1080973869248577608) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7748524298456525225992) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 1098993765584617510) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 828760191998033970) (lf 1597575)) (node (lf 466981) (lf 105561169854488) (lf 466981) (lf 466981)) (node (lf 999912930287337614) (lf 16912449620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 9003001974662858768392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 10469269532) (lf 115454224498748) (lf 15944059559947)) (node (lf 64325524299827) (lf 123155772080156) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 105012755988492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 118757188222996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801155093) (lf 109962102505544) (lf 1062970465587003472) (lf 46732801155093)) (node (lf 33539064422427) (lf 131953475846196) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695200) (lf 115455096930364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 828755793682972708) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 9297969740255699828752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 8265123232001670463546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255283307) (lf 945830694041714696) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 120960775323684) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 909828284765143096) (lf 4630683653)) (node (lf 1400973) (lf 1080983764853276696) (lf 1400973) (lf 1400973)) (node (lf 12396716465226540187664) (lf 963883575726997582) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135041812513980596) (lf 801717702841647116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973579) (lf 107214061338670) (lf 909834882237677636) (lf 1140973579)) (node (lf 134702322573461) (lf 1134992876326813724) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139091) (lf 1062930883168428052) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 7084387493895012302902) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 118760812568650) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1062947375842476068) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 12885884992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 7231889363602151653384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293521) (lf 909828284765110310) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 7748524324844804292664) (lf 13355901063)) (node (lf 1974447) (lf 8855247889082935050268) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 981902374564741206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147509) (lf 7748515293456293724172) (lf 8121147509) (lf 8121147509))) (node (node (lf 1187857) (lf 981884785264377910) (lf 9003002007648207601732) (lf 1187857)) (node (lf 1107989974287311026) (lf 138550143057966) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 68725987057755) (lf 6375997476) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 891794095449096212) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1080983764853276707) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 5460866824533992112136) (lf 893029) (lf 893029)) (node (lf 3309867) (lf 115454224334884) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 1008892084880637976) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125705) (lf 13422461000) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927727) (lf 990866690986704904) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 945863679390810150) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 107215269134360) (lf 1062968271664152632) (lf 1006739467)) (node (lf 133603213615283) (lf 7379562406379015110684) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 134153237332063) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 81367887282196) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 1135014320964337722) (lf 1098989367538090058) (lf 5570453523)) (node (lf 66524816023605) (lf 9297996781644673400884) (lf 66524816023605) (lf 66524816023605)) (node (lf 123160135155868) (lf 14967046182) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162371) (lf 1062968269248233492) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 79170474541072) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 864793391090106426) (lf 614467) (lf 614467)) (node (lf 843815) (lf 7231790284410349322248) (lf 843815) (lf 843815)) (node (lf 3244349) (lf 118760543928356) (lf 3244349) (lf 3244349))) (node (node (lf 319523) (lf 864791188308672536) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 8855419050058031251528) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 909801896888844296) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 1098999263142838310) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 548869) (lf 3178861) (lf 8707691958588081111082) (lf 548869)) (node (lf 3557072901) (lf 1080963973643681816) (lf 3557072901) (lf 3557072901)) (node (lf 44535523139655) (lf 117661569302606) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 945830694042075144) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 123156241842200) (lf 891820483057057852) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 864776898415689756) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748167) (lf 74773166522376) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 945837291111481364) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 1062968272872112202) (lf 12013723795)) (node (lf 8120705081) (lf 8855301945472603127860) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 118758665084970) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 101158828163108) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 7084252365015470014480) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 12482936890) (lf 1728707) (lf 1728707)) (node (lf 8121098343) (lf 8707529810309797806088) (lf 8121098343) (lf 8121098343)) (node (lf 3375425) (lf 1062960569982205988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3252619) (lf 97861904072754) (lf 1597587)) (node (lf 32438747488267) (lf 13825064984) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434569) (lf 138552827412566) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727597867061) (lf 76968364376076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094170578948) (lf 107212853379100) (lf 990907372917112892) (lf 1206980094170578948)) (node (lf 33538930286613) (lf 8855364982673246896156) (lf 33538930286613) (lf 33538930286613)) (node (lf 15034163414) (lf 909804096918732812) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606975724) (lf 6789203541226405904404) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626131) (lf 14362632278) (lf 1098997070428012626) (lf 99516339626131)) (node (lf 102816351084699) (lf 1008905279020630068) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 945863680263340100) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 945849385739436068) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489035404) (lf 105562780467216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 1135009369001230394) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 765686706262556680) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 1099008059235991588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1062950674377441336) (lf 10000375941)) (node (lf 25841409253391) (lf 1135039055815114776) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 981897976518230094) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 118756651352076) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 13087703092) (lf 118760409792580) (lf 5301985295)) (node (lf 134152768102548) (lf 6863008546213539004462) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407855819) (lf 105015306240036) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 81369229656084) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 119857706909780) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 7379562420672666271798) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 990907373118521426) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 909828284765110308) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 927820696129224720) (lf 1269903) (lf 1269903)) (node (lf 44535120453701) (lf 105561170018368) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091627) (lf 7748434226463977652232) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293523) (lf 1098979471933243430) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4899086345) (lf 107212048072720) (lf 972888582535069752) (lf 4899086345)) (node (lf 131954281660560) (lf 819740899725983772) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 1080983765390327898) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 972888579582279692) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512728584) (lf 1135014320695902262) (lf 118760544010310) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 8855446057362144362542) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057749) (lf 14967046180) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034753) (lf 972888580119150612) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 100063611879478) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 7231754255613330292744) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 891820483057057828) (lf 3162419) (lf 3162419))) (node (node (lf 6509830161) (lf 11677319192) (lf 6509830161) (lf 6509830161)) (node (lf 118760746287240) (lf 13422755912) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175194287) (lf 882780299124572168) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 118760543928358) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 972885283060613162) (lf 1138821)) (node (lf 3825524773) (lf 1135009369000722456) (lf 3825524773) (lf 3825524773)) (node (lf 100949364644900102929465358) (lf 13825409102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1098953083654373384) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 118760409694268) (lf 11476787339)) (node (lf 1482805) (lf 900805693018800156) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 945830694914506760) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 1098959680723779604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 105564055994432) (lf 118761349333072) (lf 14161436819)) (node (lf 105565532897460) (lf 900818887158333492) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 1062947375842844722) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 111055640772644) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 9297861653864642740240) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 131953878499386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098313) (lf 801715503818375176) (lf 8121098313) (lf 8121098313)) (node (lf 3506497) (lf 120952453726244) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 972885283597484082) (lf 1409359877)) (node (lf 12550791339) (lf 15033171992) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 138553095848026) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582258228) (lf 891789696731217932) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10537246859) (lf 1008895937198424092) (lf 129756868476988) (lf 10537246859)) (node (lf 64325255864341) (lf 85769960718364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 105013292859412) (lf 1794139) (lf 1794139)) (node (lf 1153060609204256988) (lf 9002812830075578630164) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 98966516703378) (lf 15033172003) (lf 9003074078436385194076) (lf 98966516703378)) (node (lf 855786745484361882) (lf 8855401024664405458996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 1098986069003329604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 1098971775351734308) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 900799095949033488) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 9298059838636526469184) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 882780298319020040) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 1098971775351734310) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3506559) (lf 882806687403638840) (lf 1105927)) (node (lf 11142328850567594819598) (lf 6862999529118679597084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 1080987063388209236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 7305739392490930634764) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 1080962874132160564) (lf 972892981386952772) (lf 13892722831)) (node (lf 65424633258007) (lf 837765196256067630) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 107764957872164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 1062930883168141332) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900736126696767540) (lf 8855301946572114755638) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990891) (lf 1098993765584724050) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 990893079265738788) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 1008885489422041104) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 8855419045659984740416) (lf 4899528713) (lf 4899528713)) (node (lf 16175177957) (lf 7231952413996934955016) (lf 16175177957) (lf 16175177957)) (node (lf 3539285) (lf 115454224334886) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 89619862323216) (lf 1062950674377605176) (lf 79174032212100)) (node (lf 63225878470707) (lf 7379535384781250838556) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045637) (lf 1135039055815180400) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 972892977628856332) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940489) (lf 102265520816186) (lf 9002956972751445442630) (lf 9731940489)) (node (lf 4362543159) (lf 100067638165556) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441861204) (lf 129749620613156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050865) (lf 990873288056635412) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 131954482544752) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 8855446061760190873654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 8117197971152999383048) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 118760409694244) (lf 3326259) (lf 3326259))) (node (node (lf 15100813469) (lf 12080021528) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 927851482454802504) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 120952453726246) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1098971775352045610) (lf 1138823)) (node (lf 466983) (lf 981890277923356696) (lf 466983) (lf 466983)) (node (lf 131405532717199) (lf 15033172052) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 990910674404868104) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 111056043720764) (lf 13624500363)) (node (lf 64325255864371) (lf 10469670940) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 1062924286098661384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 882786895388786708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 981894680869027912) (lf 120960775323728) (lf 29139004497941)) (node (lf 12886417588) (lf 117659824472116) (lf 12886417588) (lf 12886417588)) (node (lf 1843297) (lf 107758515421244) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 120952453382180) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 810727103401459728) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357748953282) (lf 102262635135034) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282196226605658701896) (lf 891787497707962376) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3195205) (lf 990907372917112868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8117513246216660074546) (lf 2483134469)) (node (lf 15772115115) (lf 963883575726948376) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 16107110512) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576181) (lf 118756651335692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537246853) (lf 1134996726765027356) (lf 891820483728162884) (lf 10537246853)) (node (lf 64324987297813) (lf 8855419025868775440412) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 7748461254658811691028) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 8855446060660679245876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1062958370959122502) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 97861903990820) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 9664364560) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 119859653066816) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 990866690986524680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211601) (lf 101159096746022) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 8707746009480191049784) (lf 10134560903)) (node (lf 1071961176664260750) (lf 7896017197248293535772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 138546787582036) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 76971183144972) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 12215148598) (lf 990910678431400004) (lf 13892706439)) (node (lf 135802102669491) (lf 123156980039726) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 111063492804644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 972885281584218132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428896601853558792) (lf 1135024766928781398) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 12214501430) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1062970465587028060) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 108856349261860) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 837755296490422296) (lf 2214830105) (lf 2214830105)) (node (lf 5436416009) (lf 9298239982621621616704) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 891787497708158984) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 134148203708454) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109960827576454) (lf 107214597963800) (lf 8707809059874974351416) (lf 109960827576454)) (node (lf 102816619602099) (lf 8855274910680699322396) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262509879364) (lf 12818571324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315707) (lf 765693303332306964) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1080966176089964602) (lf 945866977925791818) (lf 1204243)) (node (lf 8120639543) (lf 102266661453876) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 105015708942374) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 8117513229723985657876) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 837748699420622864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 864793388674187322) (lf 1597507) (lf 1597507)) (node (lf 134156258156740) (lf 666607514191822856) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522871) (lf 909835981346619428) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453062800) (lf 98964099989528) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 109959216529480) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194641) (lf 972886380290555912) (lf 7584194641) (lf 7584194641)) (node (lf 3162467) (lf 120960775323686) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3228021) (lf 7231952437086679138354) (lf 1204363)) (node (lf 303113) (lf 1135012667535654936) (lf 303113) (lf 303113)) (node (lf 1071978770998050958) (lf 119861129461846) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 10940022812) (lf 120952453726268) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 131951865233436) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 76972189581324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 1098959680723795988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46732801187861) (lf 13825761358) (lf 1098999263142838352) (lf 46732801187861)) (node (lf 32439015923739) (lf 12080578612) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 14496292924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 93462515236900) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 100065222246416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 981886981401952314) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 118756382900232) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 129756868476964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 101160438956088) (lf 4630814725)) (node (lf 1941675) (lf 1080987063388209176) (lf 1941675) (lf 1941675)) (node (lf 12396716473473078771728) (lf 1080977167783460942) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754100) (lf 828739301008523276) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1140973575) (lf 1008913530592428078) (lf 972888583340376132) (lf 1140973575)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439131) (lf 1098959680724262932) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 9002839851673342902292) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 102266795671606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 990902975072010314) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1098976173398310948) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 138551351017536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639371844329750628) (lf 7453250292487068925960) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342673) (lf 101160438923302) (lf 3342673) (lf 3342673)))) (node (node (node (lf 891795199122014343) (lf 837759150552727568) (lf 972886383511781432) (lf 891795199122014343)) (node (lf 16174817455) (lf 9297969746852769595420) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970752647314) (lf 9298140915524447191126) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131065) (lf 972885281047347212) (lf 8121131065) (lf 8121131065))) (node (node (lf 44531361882121) (lf 1008906383028650038) (lf 9003074065242245660740) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1008901980485746734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 115461539381284) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 7748524305053594992660) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 1080983768276009050) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 12214796342) (lf 1564859) (lf 1564859)) (node (lf 958565) (lf 630578717038575624) (lf 958565) (lf 958565)) (node (lf 3326251) (lf 14496006180) (lf 3326251) (lf 3326251))) (node (node (lf 2214797329) (lf 85769960259608) (lf 2214797329) (lf 2214797329)) (node (lf 119310502109321) (lf 117661166649416) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449731119) (lf 1062924286098374664) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 118760409694246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812045835) (lf 1335320) (lf 1098997068683182136) (lf 1812045835)) (node (lf 133602810945683) (lf 105563585773596) (lf 133602810945683) (lf 133602810945683)) (node (lf 47834326425623) (lf 630578720997998600) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 882786895388770324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 12885426211) (lf 8117513259410799607882) (lf 10134659219)) (node (lf 3825639449) (lf 7379562419573154644020) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 129749620613158) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 1098997066267262996) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1008885487810838544) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7453151213295266594824) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1062958370958917668) (lf 3277117) (lf 3277117))) (node (node (lf 352291) (lf 900819985864507416) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 1008916275747618888) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 7748542312855034740744) (lf 17248952557) (lf 17248952557)) (node (lf 3342691) (lf 7231952432688632627242) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p33039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4966372850b24ae111c3ed87dd108e20f43f487d324b2147239bc15f0a16495c22387db0fba211c41e87370fa6062c92cc1a909051cfe3c9873ea48b07a4922525782c619ac22384b6a4ab19cc198522fa45e3db473f84671ee114862838520873b01141ce52538bc617842ac52518fda20b6417882ca49f141c0ee84e90a3927f618582f7060e27f2926c0b5034935966b2924d030e06246ae524d9b0a060c6b74d659af635940c28ddca497010c03750dd9e0243742359128a4831b0436486a488bb186c22e4a1da4822872924c167015e0672923c6ef0ba21a9a7face9f1fea11ac7f250ab9da242ac235909288bb043c22e52458a0e1bb428e91cd06d9490e1c285b50ab10cce1af83328ebf1e143af5241860a0bd45a84a1d94120bbc50e523f820a117a91ec015003a01ba91dc043025a48e600c806ea46f144c28784a6a46b1444289845884e708041394b97955e2e5c19d8bc6a4670e1c082845ca46319cc199522fa45e3a1c2318e8aa45f11c42358f96a45b2ef4550833b17210dd63798374a4570e1c22e49ff93fe0bbc5085229808601d2913c2e1244b051c03a52238182093a19ac35f066948861af86730669487e0b481a295db2bb4584521d8bde17ac2ac438d86f20e32584c1ff010208b2298c6f50a612bc61ea83cf21712bb68b7870c93ef0b9c4fb8b0915da0c245784b0985e20be458449f785ce27dc4f482f313d5458e1be85a322c6486290dc35f0c1a1844198521983fe021411652178ace0e4a3cec7e70f39048e8c481228e4f1f9c39352158f3e1ca63c287289c3b384470e84691bd9484e909847308ce3852909ce1108da3872908c5470a9219fa907c53f0a8219fa906c6cd0d961b2417181cd04ad107e28780cf083d482e1ae86f903ea0dd2904c6f90a5d481e37986aaa40b1b841b552038a0e1ba421b851ea4030de42b3838ea3ff159401891aca3fb159434485c2a3f745bc3a451f58df247d28fcc257012203641ff51f7810a08aa3b3c8350ecd47d628781f50a6147ce06780f4a1bf47cc2b6856921bd47ce7b985651ee947c62b2856721990b461ac82d0a3970d548e551ef80660e3a8f6c38300b603641e151eb811a0ff28f4c16b02ce0ff28f3c51322ae00a40b281d2a3cb10dc21589b4a3c71e1c3b0c8470ec147860e181d101e91ce641e8738a3bf192c8e451dd8cde19b42ac51db8b5a17ca8ecc08d07fd475e1ae8374a3ab19c427b86aaa3a7176c106824ea2f3145406c9178a3a3023420051cf89ee1ab28e6c78f0fe31fcc3f851cb83d20dba8e4c359041a176c12781b505a5471e288835f0cfa1b5a1cdc04b0735471630d810f0511069e3058640834b06940de81a6a36714ec8d985c2a38715fc02983aaa383024c2a6854b0a8e08ec0b68028a3433d348d0907ea37f05e425786810a0146f633986d6a37718942de51b990161d2a8dbc7d1108e1caa6e9cdd3043e3d328dac6ff0f2946ce40388350fed46c634384730c65082e0fd8037041546be2fb859f0b7d46b60fd91ab8566082a8d4c5a10b7d469e1c785c3234b1e64405c8271015468e159919b8d1218ca3abd19b0ead3f067a682131f811c1638288210c6546861599042a33f19640a582dea33b07ec10547ab8f56466e41a879480e7005c0078072a333066c09651978ad600f423a8392a32b15542a0839ea32711b407d8124a32315b415b820aa31f19640a5849aa31b07740dd851d0e82211c3f4518b824a46263a6872590261c928c3c7ab106a1c328c2c0490735460e39987f3106104d633884d2825f04d4008812e80f3080c6c6407780f2003403b517f8a1e14c22e2c38522fd17062e285330b8146062cf85c2a2ff16d404b83fea2fb19ec198517b820203fc0e951798be2107a357c5150be2108a1ccc38107311ab635686bf0d5d454e10282bd22a545b6003800322d945de28a841e8f4f1f9c3d35175906a1eaa3d0c381073d1bfe37f87a0a2e7040c0984f2d84823cb28afc38122bd45c62d0859f1e4545be41a8756a2cb1e8c3d6500b8b424592002c0050006168411548038b42167c80547c58e0a1f12000c007000215ec1d447018e02200a3b5c7050ed51e8e38087a2a2db167c1f8516b847a3c828b4c7af104e1f0a8b3c3810739459640385c2a2c70fc4384875ca2c31eac41a8806a2bf15d41cf47b1820604ca384c7090f6145763b48759904e1d628adc0e922b31fbc38dc8170e35455e0a28149005119160a38143005118fe338816b09a50db61aa836c85db023c128823a85d719142a0863e85cf0b9c175830305da27f2175c2e716a20bac50e42e785fa0b9c17d8a08a2ab414c2319072a2a7040c3088288a2a306fc0e281a2a29f059c0b584008d8b1b1c3628191032e074a8a3c1c1038e068a8a1c46f08c641e26fbc3c907aa37da8a0d143228e450289cd139229e0a441528f36a29f409c1498f5aa28f451c7b282932055453636386bf046a0cd28a1d14305520a441528f3ea29724b42238928a2931b1c35f81690665451e14b82ad1e654516258892ca28345048a1d143053a0acc79851439ea60a6481251419e8240741509048a27f17dc823513d97c610dc4d6513b8862109c6055139a0423d2414c903ea26f01241cf5135808e04ca899d133226a00b40188e20a26b44cc6ba80371ab944ce01780350076357a898c1e906d5) (ReplayFast.packedGroup 6 0x14ba967c6e106da4b3634a878990421e22945d28b0bf54b2e29092c9a4da0562963c04907314b163a8879ea2b3456429047178ec21c5a961c36b25834a1c0ac52bf8c8a0b828c8c67d09ad1de62e78558864b02cc05680288647140c26a422b8cce057c1ab84eb0dbe077428387e90fd61de439c8821064a0c8c0c5818d0d2a1a4c8c880810b42181c07c85bf100e45bc3b387f7045609cc32685dd0ff54af602380b88e7f1cfc42152bb8bce180295cc573072d4ade09f8158a56b1b841b6528da51a054a959c16b09a9103e2ec840ea563071c07a52af8cca12e2956c56924ee46e42e152ab875a1072954c11903154a9e1d68421254b1b3c24e52a38e6a1f82950c1db253f1bac1b6529d89ea14ba94dc71d0f1d4a2627c9288a5331bb41b65297a39a147a94ac71b01cd4a4e33884d490371e4440d52918dfa1e52947c1f30a5d4a3639c872ca5174a14290528983de14ba943c7330f1d4a163f88818a507098403b52818bbe093a93fc7c50f3549f633284b6a4b720843f55259a406495e8ac80e6a44f07bc8bf52238ebe1d1a90bc13f02a9482638587e8a40b015402b81d2a2b710dc8ad9202a3f306ec3ff471f81ca17ec38f881aa3ef179421051ef8bca18028efc3ad093946c606180e6a35b13ac93c51a79aea11b46d251a3821e186c14551918d26159434a473789c61cda8c6c5072319458e1bc91a6a263192492c4a1d86c2489a4fec38523f1214617b91de8a3b1b9428e484f8aca46c2426c56d2345212e288925a908f142492b483d810a458a41dc35b244520de4fe8a1c906b143c904482f86aa4812413c379242d205e1bc91ee8fe7168c8fb47e7807646423efc56d23590dbe1aa836e849b0d6c126422d83fe08b2115c1ff04550fd61be83f48a3f141c28f43a586f60e921d5c37b07550b4e1ac82d2849f0d6c12743f186fa0fc213ac20104e909c610082708f270d54898436b86aa0daa1b4c35506d10d9e1aa8366871f0de41c7438b86f20e2a1c9c3790725113e1bf844e874f0dec1d343a986f60ea2225c37f0895114e1bf8452889b0dfc22644b58a1212d225cc5090971103e286840e8967142425947438f261d0a3c8c7930f211dde3c987768e6b1e4c39a471f8f261c7a0ddc7f303751cf63f9873c8f671fcc3d947858fe61f7a38ec7f30e391cce3f9873280171e1400547838f0a1e0a3a8c7850ea11c563c287148edf1e143b747078fce1c1a3dec7e70f791c4e3f387128f8f1f9c3e34815902e20523b1c8170ec51f5641787d4904320f441d47dd907a1f723e6c83d0f991fee42387fa8e17211c38547db908e1f6a3e8c8470fa11de642387788ee3211c3b84813902620823f2c8130fc91dfe409877e8fc7209c3f147b9904e1ee23d7c8270f5d1df6413877c8e23209c38847b7906e1eda3fbc8350fed1bf641a86fc8f8320d43e046bd909a1af2424c8510d79211642486bc8fff213c35e47fd90961af23fdc8450d7914ee3fd853a8ff31fe429d47f78fee14ea3a3c7ff0a751d163fe853a83771d140dd47438e8e06ea3a0c74303751c2e3a081ba80171c2c00547078e0e002a381c70300151bf637e800aa35707ec2b291aaa4f7012c3d0432386ae0c8a192c357064912de28484b68907142c24144818a161202242c50b09091046286841087df0df41f743f386fa0fca1f6c37d07d911461bf8450a4f3141c28e45198a0e146228dc5070a350e7e1c0839ea29b07a48a6525586be49521cec381073904d628881348a63143c298437586ba0dd289bc381226d490e1019242a4630d7c918523f870e48fa901c1e72405472e37691caa433168c90c51e9870a47a28f5c38523d547461c291d0a32f0de48cb52778ad2082a8ecc38523b1470e1bd91c2a32b01248ca439b87020e6a8c2c381230945f61af917c8c7f13dc31f425786c6095a211c515084549d61c29136899f1444267439787020e5a201c38508050ff61c283fc87f70e141fd441d8a2a107220dc5150835108628a842085bb0d8416e42e186c20b82171c36105c511661c38458866f0d7c19b433186be0cc2197c35f065d0bb610182ec850b08141424289840a0a22230c38708c1116e1c3845a87830e0c1e0449f8a26127a24ec5130939126e289849a85b70d8416d42df86c20b7a146c20505190a1e102828685170814145423b840608ea1e1c38307850efe1c183be87770e0c1dd43bd87060ef21ffc38507fd10061c2840088bf0e1c22f44978a26125a24cc513093114b6287852c89af144426b44d38a22134a268c51109a1135628884d4a29f0e148a7452b8a1e14aa294c50f0a5114be287852ea46b0e1c91a518f8a26463a8e2c2052389467e1b0919ea4e7012c8af5271808648e4095526f82aa49b63f6872f905e1cba935cf4308ea3d4a934c4bf03a5499e092921507211d5641787548faf1fcc3eb4773905e1dca932c16903393fd63ce88229d373a6c7fa47538ec21d4a931c19d02d613ea930c72710450e7e2b9839e8b8f171c2e6855881ab0814339866d0519034606a80d100510e461bc8390a29b141c376851c9fbb05c48a64a11942211b42348ed694233bd423a90ce93ff284418289fe968f19c427b86a89423284417a8b4688bb0e1c22e4e9ba4c23a6c23a8fdca4c311b42348e96a4bf076c19d925d82be062a868c46d21a1496e0b980c903a5)) (q (ReplayFast.packedGroup 6 0x2d161af836106ba2cf45a2834914c14ed61af83610d02332c9a98cc3063627ea9a9c567011616642e14b3f99da1b3436381c9020a183c22f8b3f19d213549f38cc30d560d7c1b08ccb0d1a0c6c5a24b3f8336332c1af836106ba29945a4833b167d2d9e6638cc105960b941af8361195e11ac23a8cdf19e2183c66582c115d6190418d853f1697022c6614a03998e3304165836106ba280c5a5830916cd280e66082cb06c2280a6a6c48707812bf69da941f2812333c64e8cdf15fa0a3c9a98cf1057a32bc6a6846b048232bc665823d198633b42d093ff807a0d7c1ae83930f3e1e64394880b024a170c1a4834316ed4d4ea0f8c9d2852507c9da8cdf2812327457e828f199e4d4c9ff8caf2846466c6655353a852153c0458cc30b424ed466f84690c0a0a3c665881f8d1218cc40f880b23f92bf69da835f06c20a149a9828701ee18446788cdf199e32bc665942715fa50a61208ceca84f1b34363942584821a9a57ec475007a0d7c1ae82b50d12466c57e8b0b10460cec9f0542390461e748cb53d180824f42a10c011003e02e26a6c0f71a99466e23686052335022e1af83630115507e1098cc0a83b11a4318541b86be0d8c2d5808aa8330d8c1ae8266a37346e42df541580a25052a0bc7430fb24e0aa0ac40707514596203916d22ca0002a09d16507e150461ae91e104cd503e307922aa81b153c11d4d4d81f60d7c1b093b5051a18446a6540b8f4e1d12911c5a3244648623abc757071d50262b18561199d1d063b98740a80f151c2ea540587aa205aa01c2c727fe0b0aa00c5710c76153c2ea53ff86be0d849fec10305194fee8c18154a7f315c4351863aa7ef153c31e53f5a72e33229f9c70d013d4fc61488ccaa7df003400c81308117022c11d53ed880a0ea29f5c08101454fa62fb8be4a7cf0d7c1b193e58b6a025c11d53e38b421fda9f0c72702494f7e2d183f0a7bb00443d053db8a1a031c0dd53d98f8e1d3a9ebc5a923a14f561ed839ca7a715a48ce91b923014f4603893cf802e02e29e6c39327361e7a9e5c7490e9e1d2c8ba871310160fc4051842f0b7d4f26986818aa78f4c248ce43a58af60e929e2c5f70b7d4f0e25d91d0a783121c9dfc05907814ef604285a307e54eee04180a6a76f0cec1a48b9899ef15d489b4cc1a76e330410e8cf6a773183c31d53b786c20d7418a53b586be0d849d9c10f0c360a329d8c5a90ba94ebe40585bca75b1d3c38980a2a7570cec57e53a98102029a584c31b0b422c229d3c7110e95293e5288a4f067a297a1d5c3cf0af601441d553a5890e48ca9d1c04327430414098539f8aea4e761ef839ca7371d448ce53998c1e48fa9cbc36106ba0c3a9cac347105d2bfe1ab86670ff52bd69ca8aff067a2bd29cac341068e2dca424c7911091185630c8614a727199c34a53919d6a41c415b8f48a71f07cc298538d838a135a9c5c1750cfa134a92dc6df24b5032606480cb00514a6e94d836e906b07d441a53898cae0b8a28fc6df09ba147a9c3c1ef0a594e160f9917ea70704fc3248482a7031d443a3537184d2187c16247778eee1fd25f7d371086210ac5f74aa7886210945534a9188562a429bfc2f9027a192c169537d8296127a9bdc1e302b14de63248660a6ef05940ce5375821a04240e95373946a13ac4ed5313a2f6010c09652cb8dca312e0f192ca98030d7c0b481d293a7035c2f29312938f05a419a49b39366271c600842f17dd271e2148435189526ce4e989c7084e26ca9b8cc01084a312a7fac5f101b21082316c56b071e3fd4316536f8d861aa29b6c28f26a645029b5c04b02614a660f49298a6cf4d9c4e0536982d248c29b3cc33086e30da9b2c6110c814c160b49304a6c708bc19a53618282193c0dd877505a145660f3915901cd4826283813f241214829afc7410e5e05429aec1cd05c54d6e0328158a6b31b2432986592466134a9abc04300e14d560a182daa6a7040c14253518296127292dd27924b61a4a9a7c387070a13429a6d34502b14d2e0b781d2a6931afc36184d5268f071c8bb53458e5e1d029a1c06325f51cfe39f8692a683071c26a533f80724cf61c7933b81464ce638a879ea66706948a381a3266603d299bc6cd0d554cd60f792d0a667010c0359302a663010c09852c1a5820dba997c049073d4cb6021920500514cae0219329a40a01ba993d25b24f14c960228398a6471cbc3c5836ea643160c1e0531f8986074a98ec3b108394bee0ee811925f6493a98dc043263345ec098531782d613d40d153158a7e153c3204281846a0a02989c3b10841444e6cd82131b61432e778912108ea11b48659113009246541cc931189421162987c1df00c6039a0c6c36d031a4c3639e878ea61708bc1215309a58a0e42944c6f125114c1e3e887e90a410a061408028a60b08bc910530382ca059c014530182d6068a97fc60f24654bf60b49220a5f749b40ad52f98aea190297bc6c10d921aaa97ac71510214bce11d8242a5e31bc433986aaa5df194436b46158c2a1b5a976c5df04994bae0f6921ea5d31e3c3f88520a5cf1c243a252e58072029a971c05900e14b862d9823aa5bf19c427986aaa5bb1d248ce471f8182176c38f52b586924ad2115c34304554b6e17092d98d9e095a96bc4eb0dbe147a96ac7ef0e361fa43b080c10bb620ec10c80e6a5a71b2c19a52d18dea) (ReplayFast.packedGroup 6 0x2c626bdc57324f535de04b85b5080535ce308828a9ae310ac5184d6f8f121a426b5d2610c6535a606392ec8e23028c381c7110e05359e3c486929abb183c91a4cf1820a116a676c5a907f533a602c83bc99b71bc427c93869927192409f86e706120dbc3c5872f0faa05641e78484973319f40ba833494170d241a18a0a954f141c27386250a3a49443304a91954e2a445464b538dde46f2427d375245520360de92b08e53020c2cf93ca8e471f04390440d901a1702091c12308191a163678600881b01140258b9882470114015800f0246336c20687291b32020c4278d930d0a1c8c38880a6909f011420681831b251ca6236860501f616a420084af08a21f243948d930d0b0ad40c191928d0719c426744b989623052206c02b03f60adc20684b9009201140258d64897307ec01587e70ada0adc236860501f61a0a1d1c5a907fd048e022802b19b6048c6d1855f0745048e2b682b708da181407d81230972386c32e86838e921d3c3a687c10e4e204c2289193237e18ca32ec1fb0fcd12e615b81fb030a10368c987250e9a1f9a0bfc5b50801048e2b682b708da181407d927702462d4c3a4874f0e9a113c22891750e4e204c285813f095e464c42786330c6205e40bf817b0d021a14341865f0cba0564280872b19261f6c3fd870b097210345a84cdb808a337c6d24b678c021bd4253400b8092011402585750ae60e540058b6708da336c8d38cdf842636ea66dcb6708da087c66bc2191e35333e06f80a8998f020c0514b6796ce2e666ba8b77842635da5b3c21f043239d229dc16b09ad002e005853b16ee087c7424b518106333a29dcd871aea36246ae86050a7649dc3a68813109a35ea29dc2b31af5002e29f855b0a7a00ac007800d1732331c0058da31abe0e8e4118d928017181407d837f03f60adc0058d7116a6113c228847d095e0f042008d691ad615ec2cf84b10a7635bc40987250c66464c34081790a01002e0fd8b5116ce181407d844f08a211f425783c1080237e470180831c32002c1d18bdc96cf0adc30280fb16ce49dc3a4874f0e9a1f04393881308a2464c319884f095e05e434085011c2d331e6638cae99a715ec1e780510751333e2cf83f0999715ec1e79414998f087c10c8f190432156c7848823856a466c0c188230e4e464a661c6730d4d32be10c821f1c4d2e665cc8d73043e38ea5cccb99193b3e9c10f8e1e973300ac5cc8da5193a03ec6d292770e9e1c9c09281831bc132761588de097332ddc10f8f9296ef0f5c5ee4b5383f62d42005c1fb0c0a03ec1bf800b0f922d4a5b3c60501f607ec3f387490f822d4e227847d0951048e091927696a34f643f34b4b8d921b045a2c6390d4d2cfe32c937c967b005c1ff4aeb87760f0c02c83e686a346741a8877d8efa1d2a567c0370062359a3bdc23502e20cba3adc0fd053209d43bd919c845b00ec18d80f9045a1d6c8b7876b0e9209d429a919c94c30af49b24393a4fe0e4a524c2bf272d209e1a18632903f15bc01f919c8f8f0dac0c086608ef71d9c3a4418d83b606323b4c0fd0c121142045d41f01151d669ed87fe859b15bc01f93cc852316842e141818f2220ca045cafd199e327414893f519963324663828f030232bc15f8cf10ad6181c3bd82cd1986506c0458ced0b32207a166ccc9057e33c43bd856b008e0a3c66586cd06be1b1c18d82cd01ee1d64096819b0d522e623acc35f06ba1a2c674819b14e60d245bb42cd8636181c13a876d0ed21d9c3e38759103a0b323bdc04708d211bc66f8ce9020a4662166c6330d121a2c6768ce92432335c9eb84af0976114466f4181851e332c66381c30392044c162818102f2068467182cd0d02508c4138ced0ace00f407c8379198207f418d85a10ef618ec29e853f0afa27ec3048cdf2786335c0429219107a1d74202879d0e0e0e3c0278053078a0efc66949fb84ea1dbc3a3477b807a03e43bd4827807a03e4a0d8571198618ec18d877b8c06183c13a8cdf0eda11ac9f042cd81f20b34676941b0ae21a8c661863b0636180c1a882750ece1dea166c0f9059a16642d08b4a859b159c01e93ff22c611ac1e282cd19bd060630f803d1996209c2358cdf19c6183c0c08cc32836022c67685990a7e159c31d868122c60f14166c4a9090e336c1e38cd2830333041af836106c60c6c0c08a49041a29820c0c31b19820d7c1b0836306ba04640c089fb158e2b2456782cd14d71b9c531c66110661e441b749fb86be0d844fd820d1981280e373836e904f03e414788270a7214d4a1493ff1995209e665828f01f2280c661831b007a09d43b788269407506c0458ced0b32159c9ff48278f3e209ca144291993a280c5318cc719820b2c172835f06c20d74665829105822cf466f8b4316a2118c19d8ce9033629aa148c29119820b2c1af836115d60c6c11e8cc2967b332c663835f06c20b041618b43167e0c6ca0d8cc294c7331c9f88241198e330416582e506be0d841ae8b67168a0c244fb8b3d26a62d4c3128cf1167e337c6658463068633a40cd8a62a6a733b4663868119960b0c18d8b3f1986337c9a9860901fa201c3b38272968b2d9c0238241198e330416582e5168a33c4234846f19be33a4082819b058604ca5a2cced167e337c30480fd08c609cc67487690336202c9da8ccb168a0c6ca11ccc30116502629f854f0c75))) (q (q (ReplayFast.packedGroup 6 0x52ca888b3f07064874a89c20505c554462f585ef0d9e543ea6b82e2a95b2bac1f0543fa87e52b2a86c1e7085a1482a85cb9909f920be0ed8349105e0604a73470b82c21c2aa84c4f90d55541e2a4854f0be5520e0eb948306d554160f086e70d961b0ca80861f0d4d540e08c81e1069213b441794838f161e3c397873d2905540609e864b27f50bee17d8b1ea9ff2bfc3c347398dbe045c2758738a9fb1fb493c4759827a192c3ac54fb8aa217caa7cd26d24f12a9e0f18aa6a9ef04649fd54f582d253ce13b83328fd7081416e473983ae49e43f687eb0e5e1ce4a41d48302a953c69c194ef88f21f343e954ed95fe199c1a188390d2521163ee8844a9d71b543698191025203240e954318bda50c2a74c27d0665539e36d86250cc1146e27481190a3649b40a954df8296537c59f54e58daa1b4c8bd812ca7b30bec9ec54e389e60baa9ecc1e127b1538608e862927f5537e30d82e2a7b3045c1a293d8a9bb011c09654db8936125c0a483bea9b30e1c1c18496a9af08141c3861b0ab1535613d82dea9a70ad47d0526f83c60464937924ea8c7518c3ca54d1a2ae1272a67c62526f153360b5845ea9970cf433386250d2553261068e9a828b12740a284969807300c5fc86291621531e61d86291641439e86383c921cd4e4e09f92c28c5718ac58f5327a64e4e4a82dd05b0792413aa1fd43f079642eaa62c4472229530e27b92b28e071c0c05353fba7f61982569cad7085a2b4aa60c6e50a4152fe2508530a97b052c17141418282120aa5dd4bd29762972a5ec11702322ca2a5dc11d15591cde08c8736a973016420e49df822e277aa5bc6df09ce49e2a5ac277058952ce2238482a36f46dc0ac54b189d60d248a654af89424d420a2c14508bd52b6a1f90cca95709dc91854a984ee48c4a53c1c505c5529609e9454a52f1bb494b863ea947192424254a18dd21482a4fc6e90a312d165a2872a9bef13cc26a4af195e237daa4ec3d5079e3d9aa4dcd9b07aa3daaa4cd17b0299525e36a86d30d9e0b8c19381d2a92b0eb42f95345a68a0552a49c10b03a552469438150a91f1a343449082a91b05d40b6845ea9171b948c1c15923061982a44c14b05c1404e2349012a75f4ebc3a55487837e1272a42c1bf22fd2d163b882d283531b2c3618b4482b71cbc09e815082af056c0d48156a90706bc0c5548194422ea41848be6a8ff1b9c961c1e1258551f68d182e2a8f7015c24f547982ea0cdaa3bc18106d551d63258aa69bef37dc6f554739bf60f246f8547180ba123c1e0546f85c60c4aa36c00f002e01d2a35c64b027a47e2a34c05705c5519e37281e30a4119a60178d9487e719a41f9546582060a22a31d16f0f2545368a691cd0c7d02a69ba8460814b02a400180a4a8c305a419953d783d606729e6c059077d4f163fd88290cc135ae1bf93d69abb11b46b5475b8c121d6a427cd5d109d08b614d822ca4470df491153618a164d82904c1e32411458e2b39162a35f15a48d7531781024f328cdc2b523352a9e36d8aa6904715944114ccf805a333a96bc55d278927f61b189fc96a70d7c5a951818ace460295ac55d235d1476283851ca3a70d6c8e948b78ade22da567c03f159d4a760f7929c9223076c95a48fb83de4c5a3f9c1dd25ad1e4e0ff87f28c7f1bb43c945118a2218fa45bc03f071d225e488889711f60cec45b4897867a0d2444b491191d224441a18898a8bf3c6c73a84751e155176009801524a550162b09404a60f11b4983545b89761002999c1eb2665516602c83dd24514d4632c9350a8af184415d8640a8ab192c1685453845e2e62a28c4f52669513e0b584d2a89b07bc295544b87ae0f2c6fa544980ba0ef2a23c581077d511636a86cf0a26052424e944380b6074aa20d441137a10a46055441886610944da50b7a16e10cc21889bea16f26f421a8c309d5b42dc75682991d1142de158829b1e7137ce0f580cb03a5378e6f183cf1bc637cc1e58de69bc742dc6f98de2a16f0f541eb90b6a87f0f241e890ea9be70f441e48df2a87b185414545158a2a033c0e9543b83c20552a1cc1db03ca07844b954378fc61f0aa1ac1e903c229024efc9df023a2aba50ad435286e2c0c08b8a14a86f047c08c89eaa86b2764528811d1501273e57480c1139d50ce2da809709ee1002a18c5e90ab11046061842f0bb21042a17c1f50df214b2a16c6110c7550ae04a84c3080150a636186cb0d494d2e288934aa84f07b48eb542385e60bc4520541b8dca4de2a0ac40718194ffe22d854127b94c1e01d82b71ad548de37281e3260e4e0a8fdd3790fa220a23f3c1fb0fce47ec3f947a78f4e1d3a318c5950c6133f691b8cfca7eb0ae48b953f18572040c0238130a7c703bc03744b988c612e29f0c5732309456e0f3915aa7b707fc2ae93e2a7b30554943836aa7af03f44fdc60913f54f360c480a6a79705e409553b58136090a9cbc2b323314df620383a8904f0cfc4135339a672029a9a9c407100e45d45a852b1808648e409842cb8c120b2c13952858c961fea8b2c3cb22c949862d187f6a4a307a4376836f239a453291ad339071d46fe21680c322b146f6081828aa34f1ba428d92850bf546662b1820a8ed312c43b44e1f8636486270dc61102060af414543a980a615fc1d44d6b8c0a35ac8c94e198dca4632701c7050f3537e658d8a5309be) (ReplayFast.packedGroup 6 0x370c6de88032a6d387e0188211233a1d243a7916f0f3a22dc7d68fc91f6a387c7ec54258d961b0ca1255e5858e2f441614dab99ee1a9a6c8d5e51b56362c10b8d909b5708746d555e58442087c10c8f069b57084c6d555e38ba606a283cd5e308ea11ac83c55e3a0b211b48284dc78c0a181c6e34d89abc635f46c184691b11578eaf1847508d63852af1cdf108da37a2af0c46b1f35577e023955cabbb3c2c10c8d94abb718143194dadabb6364c1098dacabb7087caecc2191e1156de10c8e9aab6b3db473f846d1ee95496161950585c60c52a22c025040a461609682c49c131a8c27e8e0909ae04b4a924e098d4613f426b8105021e0b125d3c6d50da6539416282c729260c5413b82d52b51086e132821a952318e431b92528437090404d86cb0d86086c130823d035202d412d86a70d564614ada95530c6e136470495c3288a5414ade8ba70dce2f8c5488b81067656daa82c4ad1b6151160788de30b0212b4a224e09a226244c218c931086224d26d8ce091f1a08447f64215842a575a10dc25b2a09085610a8db11b35085610a821b1e21575e7df8f4904223742a82d5d50d8603c429784f3270a0904a8480eb2aa609840d480b3015a5412ae7c5e923a25542a82c6cb0d861a9c36a86d30d9e539425495cf05820814a49915703a605dca54883717ba2f9c5aa8a8b2a0a2ea2ae7c6cf28ae52f418a5113aba6444a6d8c20f1b61536e82783d51ba12476012820524aa05da48dc91d0b22246aa22c3bb288e536cae784bf288957562ca8593186d3c0e10c821f1e05574e10c821f1e215746ae88dd507a23762ae8c3d707aa422a8edc5f71c6544b620991daa24b436489684692249564e1029592ab9f511ca6d801908bd573630d9590ab9700ec6be55c98ace437a6efcddf043e3d8aae3c5f72829571631c8576aa6f021411649dd93ba54daae1c6cb0d861a9c0d495beab831b2c36186aaab7f18dca1855bd97762ee42188ba8ab772a7c2138a94ab73137c60a55b782be0632adac6cb0d862e6427e86aaab67049ca755547a0b60f441e5904a98931b2c36186a7058218dc6244b49977a2ecc53f8a1317762d24371811903ae0be4a80513fa27e40faa9bd5472a6d49a636a86d3029649a459f55b18daa1b4ca9fd37508b5542636586c32a11541651081192a09536e367858129b654fa77bc1e903c2221a76ccef708d23b6246ac6cb0d9e2352ad7c6eb06dd4ba62158bda90fb0bcc1848a0090ef21dc184887ca5171bac2fd5279a5d2472a5e8c10302592d3e374928a8eef55345a7954117a252943bb9278ab5b1aa415f81a4ab5707a43768521239a4a624a8c55708b225444a588af12b2138c2239122a8471b9c325942314c556a60bb81d2aa9706fc0e680f493bb551c0f081db13b929d6aa5833d069229d2aa5cba306762ae2624d49305192ffe14682c497df17bc5f786372b2d09fe36586cf0052565c31b827f058a041430e4bef8d961b0c35381a90c6e48725d3cbef18d631242138bfe864705bc1914abdaa9630da53ccabd067a0d2453c4abd957a0cec5d354958b0252524d5c9851355569e36a86d30b5e08ecab8808f03a5496e31284e724b54aa61a08b74a35b13b495449a18db646b24c3c64923f126164c2898706862682ad2c3ad093d568e31b82c495130cfc1a08a88ab4313d4959557b8dce55ea9bcc0410171261619e8349130906060c09378ab3f127c254559d85623bcaacdc1e103ae261a32fd06d0cbe446aaccc5a50ba94076758901d053e3d02acbc5a52b2b174c2ac5593a92600a2a9dc6cb2a7617440d49252ab23043c22f46a589e61a92ac7d441135954a613b95290665521ea43917eab1b10dc5dd558b808201c2ac4c11926bd561e0de852eab0b1b2c36186a6ab070dec2cf91b2ab03004c01080b8a79f00349e7557f837e0b820a7ce09029e41b2abec127033921de43e82f310ed55ee36d8bd2aaf3417c1e49052a64f13ac993557784ee1deaabac63704f60b0aa49c6d50da6041ca4955738dd60daaab8c0932a8955be01f803b1dad55b62a685530be555ae373836aaaa70e0caa9556995062de41a18bd2aacb55945519567867a29c2ab2d4b106762e4aab1d03505323e4aab0cf5b204e0a84851555f913e13a4491555d820a04b2537c33d14dd556e24383e2aab316041e15557875a129aaaac6110511554e1c2854b2aa3033c20e554f863620f2aa6c6e50dce2f42aa5c42b181d552636583332a892da6324864b16d1551e0f481dd03c62762aa2c5af0475550e70483d5218d053e0a78eecaa832f440f18a1aaa7f16041dd40cb8196051c02f54fb8a7a53ea812c29b20492f5e5eb8a8506862deaa9ed0491d620a8c80e553b8c6e491aa68d4d929a129ee19c8345068e29eaa9cc57d1fcd54de50c81d7150554d65dd8bb908562ec2a7dc53f0be52e7e0b0815f173d152e2a594faaa6716b41ff55318112021c0e9552f801a003c06d552d80b60efaa76c64929d954ae2ab845eaa53071416f550f8296543aa93c01f02595496a6b82c4aa470be4a8b55218612540a385c70b0e5553c622394f0aa3f04dc171551d89be05848c6547583ce51d2a8dc7d70f1d546602b814caa2f1b6c0eb81190c4a5402a30c27d28c1235631b861c90fb21f417c88d4aa2b51543ba87710fe21ccc414851d02aa11cc33055118d9e)) (q (ReplayFast.packedGroup 6 0x4c24912831484ff1b2c361827f0d4e0aec130857900f21b3ca36831528d201d405994a904b62a16aa282428af309fc2bc85f12aa6235603c95c301de080c121457980f201ac1e2827f2b821364a2582e50d02037436586c30d9e235413086a726120c5409b81c5029655641f08cf704b6090c9eb85af0be615e45688b7b0aba17dc2e0880f10121ef438084430b2e49443728bc5150a49bc50d4ad19f3e084c7fc48d580f20f1413f95c128960b94030828f0d961b0c36783df04c21a9c18a92e92b5a52a409b81bf039a052ca8484f32b62096c48d8a672bce2352533ca670bee2eec5c7833b153d299e2fb8c37177651fc518491b873a578c5688bb31762284c5db8a7f06b6031c286816103ae562246acf5b1d8e422c84e846b13f50e767ea82131ec509fe1ce80b5253e13dc5338ba70ba609fc03c82610b4a17b4367946d062a10047f695a8873b246c03c8ba70ba60984533827f0b4a51b418a80790bda1b3c2f88fed277e1b0c9c2839d0d96554c87395a9086250c431b88d528b61aa248dc27f174e17c4130807914ce17b42e986cf0b4a51b418a95531fda56a448d86a328b645aca22491b8d961b0c48d4fedaa1e463a5d3c5d304fe01e41ce826114ce0b945d08ba719b602d494f84d91fda57bc5bd4ba780f209fc5d085d3073a299c3618ba7270a3fb68738425ac0244ec2128c0c9c13024c193810b02ed2e9e53386c3270a09fc5338261062a08fca9b8fd116f656f45d3833b17012f3e009801b00e9246e354891b2b7d2e8602c944684ff098413f4b7b9f1a084c7f644b596f649445d08c61147e058c25a92a328752deeaa08bcf16f6286c0ac8163254612d24a8c3ad26a109fe03c8a67062a254403682e504fe0e7c1f0427f89b2174c36193850b4a0e0caaf80cf075a09fc0f584f72b623824a22d43111ab09ec46a4e099c121644486925112c909fe03c85a52abe104c2c0838300da01ac361938504fd38264b49251121d09fe35185d30b4a1b2c704944509fa05cc13f555f8b0256424a8c6cb0d861aa415f924d0ba601e418a806d0f4218dc53393850d9e58142f885ed2aa60f84acb9309075a104c0e284d52bfe557c4a8560580da174c3d085a507c2160457595110be53f467e882131ebd57fe7fb82131f39549691f84f72ab9299e3618a672a4a1a8c94784acaa4b0984a924a4d83062932a92ca672bfe1b2c36186a909e613e40f99524abf32e9cafc83d124c156a62f693bf2aa1549603c946d0daa1b4c36784a9062a052ca54952504f203b4ad4560383c228bab00d13b186157fe53384ac9f9b3f341098f5aabfb01141cf55f987a257c2afac04329c90d9e0ac928706cd57862c08413279956ee36586cf093e071426953df812a13240bb4ba7ab762a2a533c261174d2936533820d1499498671681831c912e9e03c83c507be01b41ee93df03e61b0c25092890a5e13cc35186cf062a52a412d828f0daa4984067841d29ca2e9c04a82c505aa1452930c5a50be6541c1fd857908b203b411f94e52a0a49845cb95e30b222eea930d2612be1541674d95f92bea084caf053df8d9e56b403c80f301da0f74036806b0d961b0c12d86a92aa6541415c959324924f7c20e83f909f94f7e365807904b603cc07686c30d520f74a8393dea4c34984af953c7807e4f1a930c56b06f20b341c58f5d1e3e3d643ca860503fe4982afdc171066957d610995f4abf33a6c10995b4abef57d4af0d5e11d1d57d623484751d0d57ce7eb82131ec957c67e482131ea93a5e1098fe49c9339fc1098e969c7739241098e3a9c873dac1098fda9c5b390c1098e2c9ffb3e941098ffc9fc33f841098f70abdf56f49288be2a8971b2c36182bf0d4d4396a2590e5079e381a03cc26500f157b638a88110b8157ae3db870ea5d31b2c36186cf25d101e603c8d90abd335940c48cae8a9707cc8f9407980f2098418a880d0a9652ac6d695e7abc62eec2c88bbcabc73c5c19d8b8f0b2248b278bca9f0b222a826d0cda1043e3c5aa11c14b2b6531ae635942316dd56ce36782e0ab23096c2f953df862a1b3c9ef9483094e49a4ac855ad85764f7aaa7d5af06de553461b481b903656baa9bc27724a9541636793dea9070c54a12cb3f094d4f7e18a94bd094d4c2615d9504a5d30c5435382bb05c54b1608c94829b6b36d41098d9e9007200c6d182131b71200e10f8802a53f1b2c36195ac8a9707acaa5880d01ea47cc9eb81a3019a152cab695b2a517206c94f4c9383c2324a911d2e917c9206e40d928aa2e302149ef516b80265112797c31b0eb53cb67978f2108d23c9a6dbc46f08c638526d0cdb70426368278cc14b094d07c60f883749ac3084c6b04f1784323c5a75bcf971d1611b47d24def9832305c2158c0493f7207c2b7803f261101e613280789007086478c421b9d663afc2348eb680f3578c05987a104360f9c12095e3284a02cc3d080b5015a098410d83c501d603c411e825b07c6554c3d086370d0253946c8828f0daa1b3c15d831505c6017424786452ab2213c0fc84050826200c6f7856113f6364c6c58d9d1b1e01e46cc857d0636182491149fb806627ec70fc2191e1d27ee1bc89fb22e2458a4fdcf2d1ec63e647468f191e7a168c07d857d063627ea6f7cf5522d63da4aa78f349007158c70f88031bcb207c96288b6900735f46f78dd51bca) (q (ReplayFast.packedGroup 6 0xa841384bdf8a12141c5ef4d2f88d20e4493f8d218a12142c302844a997f0f441e283d7191201dc1e283cb1a460f5c6448d290a7a4efc2438d27279a0164a38855b019e32fc0798c790a0a3344690846d262632ca690c6050a12142c22587c1103a18c63188cf3a8b232ca318c2b70c6132fe3028c790a8a150c28485050a1605e40f581d3260600ac0218cb319a211b415b844b0e46464a65ac19b196641bc68b4c998a12142c3028465193250dc2254c998a12141c343846509dd31f6046802897bf1a1c27744f188de11d469a8fbf19691136043808d22ed0e9e1d38c99043e33ca1f6c50d0a12167c1f643a7abbe13c43da86ff074e11346978045074a34e41ed8074874b143428583a489e3577c283850d0872113469780450bee356ca1a83df1aa911366aa95df09e21134aef87950dfe14342858cf3043e32641ee95c289e322dc679444dabbe141c2869597197e00f46aa844d0ab60e3c3cb87b708760374679821f00ee3262226d597197e577c01e85090a0e11346ac8471071a1e6c3f284f1030e3482226d597197e577c2268d4f0a1a141caf787970f6e10e42fa8bdf0bee356a5efcc7d0a121414285850717c22f8c5ef84bd09e6148c24495990dad57d604183eeabdf565c65f95df007a578e2b0838e889b00f4235838d24fe1132aefd5df07a234baaefd5df07ae3262aefc3c526491136284850b01f61132ae1c3a51a7156a68ba88072569565eacb8d2f0a1a141cad48d5b24f20f142fb84390f6a1bfc6aa850b07be0f6464c83ab1a7156fe0828028ab7b1bd429455b197ca2f6c5f195ad8dea47baad4d5971af634baacdc50d0a0e566aacbccf32b2e087c64c5597ab2e010c679850d0a0e22dc3ca87970dfe1edc21d80dd00de0e9e286850b009e01641d38d38ab3722dcaa6843aaad314342839568ab2f0f1c6aa94591a7109ce30482728b7b1a242b285bca52f07a494b558fab1e2f8c2168bdaab2b4f948bb559389e620d23bcc5c90ef105fe04b817eab23397c1e48e62a93b52746ca83c91b2d300e32a849c961f300c3158b0f0c4e2fda315c6250c55562630b86130dad55ee32886d70c2e127a7b6c4651ed955e62378f9788d23e5aab6cc1d162a189c60d5569916e553421c555f83ae07644bd55539442018c4d6554d8f721e62aa0c60d0c161b5a0c0c1e50dce06041b7550f8cca13843475509824e04a406854eb8666044433e867708b14a060639280a9cb177ca6fc20d1075535637681e726460552943c305250d530e2e59594a94b176421785faa9270794a495187875a477c0e68420998f331c8c38b50a94707940319493a536039a943c06326f64a1c8e55491827e1924373836f0f161cbc3ea882d28764e0c2368660a91304fca51547f89420eb41f2535b83be4d6a290c6e90a4151ee1d68ff48a43079c21b8520a8c30c248e5545d80421002a25c361062a20dca0f8cc899c733041098ce2a88f009491554458b061b5a974caf525d150d62b99166a8474b64171530783ca0db2974cbaf06722e128c4c4e1088e44a2072d29b01c904868c48120a547183c22c529f8382071c05a93d72afa04a4064527980960e62937c5b107f548a636586bf0c0148960f4927895e32bc4abc8a1d106d47062b985d48bf30e0c2fc4abb867a2aea53aca752ad1466e23a89faa26315b4983506f8aca466a411c0351045416e26d91309f7f066caef4df78b725722635c6e52af531260ef959a97ab1b8caa64bd18ce237da5e7c65329a9246e17c94a48da71964a6f44b58cee518213fc671298507c632c948880f309fc03c81a98da63f0203cc27f00f212d45688bcf03e21b2c36186cf123606a435386ab0c6e4e7c25684f909e612a422f8a6700ea48a400a80b328ba570ca118ba1106e2e9cafc905a974f2f9c2c88be494cf0164a3d491b896a09fc03c86c3095a4a3c94486a311aa0b0c0218bd091ab1a8c16346d3843a085c78a420f9fbe083c7b745f98b02156225ac27f03e212d42d7c5af174e2ef22d7c3070616284a25ac26504b6554c03c806b01de03cc07684b504fe01b40f8824311aa16bc2f991c10bf248c411a95928bf31b5436981d3026e090c2e285af0d861b2c35584d900c208ec48d95092492044c3bb953524a230c42fb85f920dd246e36a86d303a604dc36186cb0d4e18dc03086cf2bea3124a44884f09ae246c533877695cf46941c544b580f209fc03681f10d9e17442e984b50c6e1e84573825b07c2554c2c095970fd62d1e41b8fc095cf1b3c03c84b500d61b0c351928f04fe129ca4483dd0c6e17442d2806d01de03b4079825b047e554c57382c129ca4ccc0d1956d229e5542573c6cb2926564cafd828c896b174403c827f0b4a01b403586cb0d861aa407780ed01e6096c11f82c3058e554cac98d7b096a0f842c085f3082602640c895f4896b1b2c11f85d104b6554c03c80f301da01b4035827f0586564cafd86c30d520b1c6bd8113292609a410280ef09b207c403086cf025a13e45a3819129d6129c04c813729120fa441b84b50eef3d241098fbe896b20dc2fc84b50eee494457381e1147d2b9e9288c6b189e2dbc5738469041a3ee250dc469278d17e62c885f9177a50d4928836f292229023bbcbd50eee286a7e3cfc704263d4a89dcfc304263d3a5d3c305146509fe132827e95a3004400c80748af3) (ReplayFast.packedGroup 6 0x326e28685090a0e0eb46058c05181235442798c110c4a303a643c3a70a1a142c28392b9190e305c609947f1809321e2398cb8990716a42ac4c7f8f5206e41f283968f5306e4997939d0f521ee69898c7e8f534ae41ec81b9273a143428387a91906335406f83a508761ec63dc87a48f5306e49ce83a70f520e9410f87b08f531ea43a89397043e321a3d8c39707b2322a318c5150372354c3d883968a2b04241d3855f0a12142c28a8631193e00e46538d2f071e354c6a08d490f2a326c37f8d57074a12ec69b8487183d327e08485150c620e9c2af8c9f1a5e00fc6774c9f995a35246a98c9b1aae32ec23a8c9e9937157c26c846f20de0e2a318c631007e00e46aa4631874e157c3188c9b0b5206e428685071a5e0e3c3ca879f0f2e1bfc3a887b7074a10e42fa85d5048233846558ca919423292670cce11a3e3474650c4871941338666a93971a313286284850b0a0e307c610867109761bc435446318482157c653850d0a1232841c78817232e0e2c001846907de32a43d686310f460e92650c79522ea0fd411f8ca0994f00e46a787ab071d326e1208c9b194d32deaa6838e9937157c01c838f0f3e1d4466c93971a35207665486319936329463f854919560f749e04627994e34fc69d8fbf196d0fd62868509010a168c1fa45bd8de24e1228accd1042633e2084c1b9074e0f141e883cb07ae0e5c6918c891a5233440848d270b7a11b4679410980b231e49e084870a9233a422c922b02de00440848071094a07cc28a45bd9a421f0440e86050abe18c20dcc1b90c4e16f2666c6f10a5133162cf83ed22c216ea65fd5a907d9189e1eb83cb078a14f43138399264a00346458c911a9a323a313c00b078a0e622dec1b90a7e0e9c2838627197e17dc98f94372b2e087c66c91d12786338466686890b7a066c27a84f7196211b462945bda86e336404680490a1a141c05c823d01ba331422085a10f6e20242de5597a77e55e610f8ceaa86f143428383ed087250d63db87aca77f17dc28685070d0e10e43db88090b814c7e1d381b90ae632fc2fb931f192214342838439100a1ed41ed86ff074a34ca98fccbf0c4e012498f83df07314c7e2fb8049263e0e9464583d907314c7e28685071a1d34d61d28d0f8f4a1ee421c47b18f6233ba67fc019025932fe2b98cef0c4e354c10f8c9701de32f61ef8076993f3efc65e47b187be327a313c5730c4e17dc677821319fd189e31385730ab614342838cbf08721ed437f83a50f6233bc69b83db193f087c64b47b18a1a141c21c87b50dfe0e943df871502f21ec429b8cd507b6333c64147b18f62327a65fc5731009189e2b9850d0a0e189c67785f708721ed437f83a519aa20141ec8ce4900b143428395b08c4f189c65f8045100932fe1cc87b18f62201610f8c7e8f630f7c65546278ae6156c29b850d0a0e189c3a4874f0dfe1ef41d2843b1a6e037406f8c97008a0f6c97146278ab614dc2b9855b04160a3c15b82a1197a1ec468745378a1a141c2fb84390f7e1edc3de87511012201493b85bf0b8214dc31385968f63012c3d847e387b60e62225c2b9025d06e622581b9074e15dc69a8d1719a231e465f853d0a1a14242828507272e1d243a786ff22ea1ef41d28d4f0876348c69280df191234a41ee8bdb17c62f84a3884150a4a4c7a34ac3dd17c62f94af085230c0113be007806e889706e41d38d291a56142428585070d2a349c302846508961f0c3f184ef0d16345a34accbf0d2a32ee283927f17ba128460b46958a8232fc69586951a5a11cc65d8cb29a6b09046514cbb997e15049d28d2319a20e943d487510482328c9cb8d168d2b143428385f7193210e469387b50f761bfc3f283a517be348c2398cb3274a34a20dcc3a7197e156c34a81b9277e00f465d846f07161e5483787c11a4132ee2a0855b1aae32ec6ad87b50f6e354437f8797074a0e2c69a8469274a351a9dfc1b9197e156c697838f20df1e543cb86ff0f6e0e946ad8d571a9234dc2378d53090e49fa6adc50d0a0e17dc21c41b9997e156c3e287950dfe0e940dc4d558482327a3e2c8b7071611bc67541b9997e142428381b919aa34d445b846f0f361f94277868b1a3106e62ad8cbf20de35540dc87c5007e34bc1208ca88f8b55e43e28ce09aab090465541b98ab6150428685071ab6121c40b87970f6e10ec93f8d5508de06e2989c21f193d49fe2858c12a0df156c65f850d0a0e00e4697838f0f3e1e5c3a887b70876037c68f8d5b1a3b33849cb8d1c9a3f33949cb8d1e9ab7121c2a0853d0a1648ac00c83c107ba304c2378c948d2b0e9c65f85410ab61a546ad80391a5e0e3c3ca86ff22ea0e946a78ce119aa336467284bb090e11626adc3a7197e156c6ad84690f8b34843e2879b0715356e1d38cbf0d2a327c2a0853f0ab614342848ce1278633646728d5519aa0e943d286ff0f5e1e541f78003071d355628593a5090e32c423a8c128d2b0e9c65f85771aaa1a5238cc047284204b234ac4d92b3606e62ad803f071e1e7c3a885b90d6e06b40dc86b50a16141c2e9821f103e038415987190e3620843c6869506da30d45df8be9184e356625091f49aab156c65f803f1a5e0e3c3ca879f0dfe45d43a883a5272e353c68d850d0a12142c68e8d1909762f8460483ad183d353e28685092be9326e6548c9b194a4e946554d398c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x18428a918285cf073c0848cd905ce121c1fa87ac85cf042466c82e70f591f0e172830912322eb23d6c50917c116362f683b708410b9e173858988260fd61e883cb1a450b9e17381cf0842123428283610dae16c41dc83f507a20f5c6938c890b1214dc21f42e788420ee40e783f507a20f5c6938c8905ce162629281f31a5601c4233804319650b9e0e78421091a14141e88c790dae16c424783ed02121424297843f27f21a643008d2d0cfe17dc600832b147a319c55b8b6d18d20b9ca8b4497832204b21fac4ad039d0fb60e781090c3e1aec28486b50a0e183c1f683ef07ea114e2848c2c87eb1ad40db81ad0a121aec08486110c3e0fd417393fb14590b9e18584968597183c30886030a12142c1ae8361198231ec6398c7101fa114c52487c918ea1dbc17382ca87eb14240848be10c22153c25683f51459125e172919f05ee28121fac1130a1204641fa82e506120be48cf8b4d284e29a21fac1090c3e1aec28481ad036e1ad433088310e6605649ad806107ea26348e8854a87eb07bc8e8914f03390fbe25083ad1476318c7fa91f7167e2b946308b6b05f2198441487610ee247221f6c1cf0a1245dc20e85e5075a2f8408486030a12125c4ae896118ce0f441eb858d0b120fbc1fa83ed1a490fd6301939f191a0fb62cf92e707d90fbe08483d707a20fbc084860f0c22180c1e883f4892f042430786110c0617dc1e883d707de0fd63d68d0907ea125a3d6c541072d125e284850b1a4a349c65180fd08a645a46a743f58a12142c11e93e11a4a349c68280fd08a645a41fa43ef9a5a4e7c64b41cf82121434284850b0f5a073c36785f1122e180c308860f092e126c20981c51a7a351468680fd08a61f0c3d783f507de341c03d9548922f1b3ca6c85e9021205141d683b9122e15d48b380130bf1245e2f281090a12245ca1885711aa632d42fb8bfc839f1eb4084850522ee10840e783ad076e327a65ac3d11a51327e65a85b90a1206e49c28c918c02327a48bc5090a0e004c48b895919224e140384cd98aea0e5a65ac3850212354c2b885a9194d320e1c2857119051eb63d68421075a20141cb8cb4839f550430781ce996b10841dc83b7075a45dc1fb8385021214142838cad196a156467281cf8c16073c24d4cb58a0e004c677893112264e3c0388c90995b0e1430784bb0ab214a44984805821215d469481090ae2354c1e885f710091eb60848507195a33642ba87ad0976104c2948cb507c22f8a66cc109195a183c36794d90bd217b467985588f5b04242ba8cf91a520f443d683ed19b217dcab447ad8f5a1edc6ad4cf9821215c46a94cad8d9e32b424b4cf38a0e33cc0df917f126133ce2f286cf0a0e477c677c931126a244c9c2843510c5339633a86d722ee19441fb855899c31b0c360918699ab15242a683b7197d33460d981ad0a162ed454c8a2b0692244498691ac82df05bc0144cc58a1a141c6054cbfa862106c21083f7039a300c2ac4cb59a520f1c6994cb192621562648cd2907a63242656c6cb08264e3424d4cab838e105426b44978932125c0e686cf08410dae966836a99534c341b54ca7a8ba1562652c3af0bda1082650c50d0a12302264fcbe1137610d46154c9b8a1230a264cc41b083a1b3c64ac1cd093d323e33884d6990f106c20e86cb2681320626784d10d964d1a5efc11917bd1ca6394927698ff05d48c84bdf836606b40db834303164a341e98d16923307d48eb481d8de213ccac38bd0902f30b43128c2e8fcb2f9c3128be88cf326dc21a8c188ceb19d433c85588f8b17948bb47bb8ada119434582b32bb51ee606784208d2b14242858c1e8c63142c2838c208c4f304c6138625184914de04a84008a2b0b94278c2f9233e2daa21fc48f082a074a218c013004a04b2206c00f2a4d0e9e2188918874b141c60b41b98a12141c61441098372103431383a5074e145427885090a1604246518cbf1a4a10fc3da87bb0f82204c29b8d270c0a34842298cb508da03dca6e8cb28a6f121c318443f89e217dc2868507087210fc1e283d701ba322402c958a821306e41d3851509e2157c084853719a106e631383a503720f641cb440d8d2a103431381b927aa55e464a440d8c4e0e941ec85150bee0e9c0dc850d0a0e10341eb821f08721eec3f28bdf08e6459c0258cb0881b189c1d283d903720e9c206847327aa459c0258c80881b0e9c28a85f70d0e2f7c3f2840c8d2b189c1d283a70a2a13c42fb85b90abe142c2838d2b19321a1c6938cc5090e349434a83c507ae3224af08c271842308c37886008d2b0e9c9df85148c4f0e941d3851509e206e431383cb07ae348c9ce8c8a8c4f0e941d3851509e2157c0dc86951a46189c29b8cd48d2b14542fb850d0a0e34d2313d39d226e1ee21d2c5150c4e1a542fb850d0a0e10e43da86ff074a34ca34ac3cb1a65189e1d3851509e234a40dc862727aa3242313c21f19c913c62fb85b90abe0f446ad9569286e1ed43db86ff0f2e0e948cb838b2402205c2378469007220743138ce5071611a423788170a0e13c43e28d470d2a323a3e2c4870f8a18c6284850b0976307a278c46909e234c21d2c3cb0749145628a863103721ea602287a08c6314543188d7b0212145431887a918fe321c95c83a70d6e14240d6850b0a0e326c6108c1f23ea35445da84f509e62a646138349259d) (ReplayFast.packedGroup 6 0x13cc1ae83cc935f26bc0dc8cba935f45fc0df81c1254e26bc0dc8bdc935f04241e28cd9196925860dc8961270a26da4b0c1b90a1212844b08bf10b2a31324b0c4a10c1613640dc81090c3e1aec35b86b5253a13cc4b08a8f135e288c5fb8bf90616198441588210d260d241308baa92c306e44aec59518351f0e51481090c3e1aec0d681b70d6a25745d9460b83724a3c4db8529106a06e465d83ed8212187c35d81ad036e1ad45148bb3183601941f64515837249fa1f6c309230506e60dc87c312c24a243e481b90a2a1f0c4b081090c3e0fb436589b10a5e20d40de8a39269e134c307922b004a50c42ba860a94731aec28481ad036e1ad4285898d29ee28e24d8c7c312c206e4284850b09e6307a1f6c9610f8614540dc85090a160fb417289b109e6482c48449b187da06e428a87c312c2042428285290a5e20d40de81c1038645dc210954109520e141d783d90c16263433883f709a6511c2ac498d8a12142c484cbcb061228e2305c835021215c4ae281b70d6a142c58b8bb527b228aa1f6c9610f8604241f6857125be258408485750ae2571428a81b90d7614240d681b70d6a142c59694e114710fb64b087c30372142428583ed2b26307a1f6c9610f8606e408485090a0a142c4c68bcb1212241c279881d07da0fdc297860b0ab207042c18420931b1aec28a86b50212187c33088330f2206b41b7482f85e620ba4b0c7c3037214242858961253a307a4b0c1b90f921f0c28a81b90a162014084861f0d7606b40db86b50a1628ac48cc11927f60b949054831861a482a402cbb5184e548451547c98a162a62306c60d0c1e513a1e6c5e52a820f3431d47a982ea31fc22e87a88f8706e431847ad82ea1ea633e833286db1e441b6451583720fbe2858c2487db19c427986d7038614ba173c3490e7d06e628482e7037230b21e9c3e10f520f920e7c61f0aea0f8c0308919147506e617381cf03710f362b88600839f073c0e0810922fe128466c83ed039e07048bf84a105ce033c1f783cd07a60f1c03b8c8a87a701dc64443cd87a60f3469143ef8212187c35d8509035a06dc35a8a2513621f0c031918287db073c0e0917f0a5e128417380cf03a204242848505083255049fc8c9085cf073c06781d10382042430f86bb0d6e14140d981ad036e1ad4173954107de45fc94e84a10a5e13cc66c84d927f2180428a841b091a471c1f687c90f5a20c44c48435153d14560848cd9082a12ec1fa8b3f09232fa45aa8a211516548c5f343ef839e0744282810905ce550428383ef0922106c1c28515091225844988805197d25860e782e707de1454244849108360fdc32a81090a0e32b42ba83e08a2b0b9c0e783ef0922106c1fb83850caa196436481d10a0a0424aa080cf038e141c26993f912c232c4084861f0d7606b40db86b50a0e15d430083e326ce01845ad8515145d2586084850719b20fd45f144918d92124465543ef819e07440e685050dae0fbc1c183b7075a042428389310cea15c43008917a16e2f8a1f7c49f098e106a173c6cf039e073420c849f0212183c1c3849d082e17a42f680cf0382071c30f86bb035a06dc35a82e7253a12845e883ef07ea28845f38a8b17d20464a9093fb17520b948eb42e78bca17a42f681090d7606b40db86b50a0e42dc9b382cb97c6187c4988961145d073e084861f0d7606b40db86b50a0e163417382cb039e0eb420e8421070a0fdc1fc8931145e30cc48b860f12c315642ba83e300c224661859182922f24c43678385167e56ec24f8b5b098606fc8ab82f92a02044c08c8a9d016e06720e7c1cf059612b243ec3d107ae32222c4c5450aae18ea28ac2f923050b2e0e781090a2a0b2c25082e7253a187c35d86b7036606b40db86b50b1245dc20e85e5090e31fc3e487ad1062163c54f47ad8b1e28c22c4c1cf0212145417582cb05ce128466c929d0b1a187c35d86b70a0a06cc0d686b50b121084246848f0f5a1f2448c896110fe28d44ed8a1309da20bc172887d06c22f3c641891692c3042430f86bb0d6e06cc0d681b70d6a20c453f895d86120f5c8c1491986ba20d426086d69063187c08c93fb05ca0c244188919177d20c639f834324162dd239fc4ed0e7d1f265f48a8b14422e0427683430e7f1cfc8d645898212336430f86bb035a06dc35a84130b122fa45458a21023254849fd8ba905f220d40fa926916a91456165810905ce073c2508cd9253a187c35d81ad036e1ad42799593103a14bc0de8135090e10842c49481151653dc51042cb82120b9c0e784a119b24a7428a82cb09e614bc0de8135090e1f22165c1cf05ce4a7428a81090942336428282cb09b214bc94781c317ce1624aa0863b0ae2180461b843513810b2e0e782e7253a145408484a119b20b2c3d687c98f9210823d6c48d0826471a165c1cf05ce4a7428a81090942336428288310842123424387ad0ae218ecaa08c7b18f211ac16547ad8f5a245e28286d7098234ac6ab8ceb0bee0f44ab44831821233643e4c58917cd1eb61ae922d18ed145608484a119b2107440e8487190231fc26c83ed94662f9c5508c3b17be2e42173c50905ce45dc20e85e5075a0fb461643ef8aea459c009855887db1eb4284858f18550b9e1f681cf0212187c35d8509035a06dc35a8507070a0b9c25083ad07de25646318a3b08425734a18857507c6)) (q (ReplayFast.packedGroup 6 0x17be0f081e512fd14ae09f92868a532a5c60e84eb182d149e0ff80810df913be00b84ee8a2b084c67e45058ae64ec2278c0490171124629091cd2b5d114e0b581ef09ea06821e6c4e1108d0b9e3ed87ca839f1acc3588447090612dc0dcc7dd0fa506de385815483670d8c2f786d6835b07ac05a81a28213143408481b90a120f340e7850b188212845f68595188d04260d981cf037204240d69289253a05ac30686bf09aa18ec29f91d911f506b60d981cf106a06e4084861f0d7614340d681b70d6a2a545138c05176213c460741b38212073c28586b5036e06b40d9850d0d6e1aec30f81b9079a13d427982e708a62a342ca8aa888a7073c2798453092113c618494f688a7073c08486b5036e06b428686bb0c3e06e45138c051232303a173c4a1188a2a9461e8a37188624641738bc0879b0f340dc8ca0879b073c8fa81b90212187c35b850d036606b435a83ef079a114a248c1b90212187c35b850d036606b435a83cc88a706e428681cf152a0fd627a944c87df1bc42798528879b2ec46088a2705ce30121d3c4f3026905be0b9816e874b010463e42cb8cea320c26a41cf998a06e616581cf074a06e41fa8ce107de141c5f141cf859606e436083f529b233841f781cf079a1b0c2838cd508a60e9c2ac83f722ee033c48b445383720f3408486ef0c750fd61f78630859704240dc83ef079a141c61982cb0c761bbc2c88c30859706e4361850b0a0e0fbc6108453090e073c20d83f7021230cc49983cd0d7606b40db86b50a7a15d41fa82ca88a70fbc0dc86c10d8610fe25684a7075a14521f7c1cf03720fbc29185270df21bc437a83cd0d7e042430f86b7036606b435a863b0aea1244250843f08a60fd4243938b09e21f0c2c78c3917762a7ca908a3089e330ec5198bbd183629e439f8aa0887f0fbc08481b90d7e1b1c1e681cf0de21be4291852726921244250863b0aea187c35d8505035a1ad40b5843f07ea2f9c5d4948114c512462858c25182612443e4816b289e4bfc0d044918a1620121f7c1cf03721be437886f50212187c35b81ad0d6a142c24883ef18462ed461384f109b213d454c8349060e1c8a278c1090c3e1adc0d686b50a1651345158a9906120d242fb8d6f2ad50fbe1f7849182120f340dc86f1039e18ec1d28ce10df2187c35b81b3035a1ad4248944d08a512461d281090c3e1adc0d981ad0d6a13d4229ca8b17522fa451082e717b9073e0dc84910df21bc437a81cf08a60f3408485090c7614ac4c684a109e22edc28483090b1e28f2295c1b909221be40e784530a12142c1d289090df23384278ca2506122eb2248c5070a12114c0e78491060e2f32248c5070a1206e422981cf09221f1c5fd44918a12141c2858c5905ca1b0c36083ad0a2a28ecae684f0839f114c1e681b90212187c35d8509035a06dc35a850b0a0e124462c852b17f60eb433081cf106618ec3c8836f0de62f32295c4910372142428386910a56319437785f718c114ae229878910661e444148771092206e435f8509035a06dc28387c7179a14acab547c78372142428386f718c210d413089cc8d23114c3c484910372042430f86b70a1206b40db86b50a0e1a442c78c608d231bbc37b8c650d222f323c4c1090c3e1aec35a86608d231afc414882b10661dc441087910d2214ae9ca8349067a2ccc55a8b9d229253d4134945516d51246229850b03721bd428484910b22316a248c1b90dea1424248852b17fa1284670452b892206e437886f508a60f34084863b0212187c35d8509035a06dc35a857510fa01848c18a3c892306e437c86f108a60f34084861f0d7614240d681b70d6a124425086610c7620cc2ba87910a56285c5d6918300c221f2295c1ad0d6a0dba248c109092215c42fb8d52892306e437883cd0c760422227c1f30a550f3628483cd185a113c084861f037218441e686f10df21e24284849105ca467c3e3830905e628123e3ca1705f22d32248c1b9089e04241e686f90a1212445db47898d7614240d686b50a16317c5e58c5d0f1226343e347898a12142c1a4833d156645245cd47238d261e24ab544918c3e1aec0d686b514c5113e2838c9b079b12440dc86bf0d860424307844f09a607140e384210d82142c2838c21079a126a248c1b90d7e1b0c084860f089e4e2ca2784d3037a071c21086f50de21be4295860b09220eb43918a8b153e163c5504723821212443088723233e0b944178961183628cca818bbc92c3042430f86bb035a1ad433088330f2225845188a13141655ca4b0c1090c3e1aec0d681b70d6a460c9fd8061023221f465d482f987616545f447238212187c0d686b516921c8c60e8a3518762d8408c83092a011c8e084861f0d6e06cc0d686b506921c8c4178c1b0e7e28ca417c6bb105e1f0c65d472396ae2d7ca908a008c170f6466c444f889e18c40dc81090d3e1be422784f5092349fc2858cd1184d113e0dc81090d3e183c2ab85550d861afc3608515075a32ac8bb83f919b2182c8c7849b22ae113c27a8cb517ba042466c8cb50921113e0848cd90d3e140c0bc802b0c1e1844301850b05d60a3c0948d0d1a8a34a465c80f908d6113c39181248c17148c1e64515992a10821e6c3ad09590e960848575196906e61e681b907490fb62b885d4879b14544b089af086a042430581b90a12141460a83ed1832) (q (ReplayFast.packedGroup 6 0x28125e5cbcb1d1e0a7473c4bcb85360ad479f4bc595f62c1c59d833d252d2f06350869b0dad2eb6aa6843c974b09dc18b4b9da18e446c23a8eec82b7056c3c54b9b8b4a169c36b4b7f827a0be49bd4b6d87662dae32c8fec96c30ab415290b096ab2ab45e28c4f296231525a6c2bf062d2aee88d8eed21f23e343f3901494ef2f5c55d8a7706922e9255dc33b15752d2609382c4968f1e6440585c0965b3dbc7ca846b1d112bc6307845e95d7158c2b0855d1ee52b9e1a58b7e95cb19641894ab78de6330a55ac039071d2ace57385c0955312ec27f4aa58d820b8a546d42d058129b601e838e94d302bc2064a638d460fb2527c13f236e5222524c5e52ab1002e1cc800b072d28f60f394c094771964a5e4a398976573251bc5b109821002512d58908bd288ea138266943b13049374a1b8976117a50bc2a105660adc7544a05940a0a7c158902a940b3b4414c8eae82f7030c286878b0f1e1cbc38e81bb02a205ec0704741827a1d0448d49cd86764a82178c2f110350ee62f283b9084126c629f93f6935f33dc0ce498d949e29ec5448a6c92ff144c97749618c2a0a3248cc5410ba906ae217928a81d3010cadf40e381c606ac074474386b204f43a14917945e35c45134909838a0cca0c6c6e102c213940c649058ca60b84171827b062d220633b94e890fb19cc903483382d613dc8ea8241034520be18391ca8e2f083406085db10761c5c0734817861a07c2402cebd08d6415a35ac5690d69086e83c821a8fcb0bfc1858b1e8f9755b431594c68f93573459f47c787be4c923e1c2b9062d1ca6482890100511ade440887f00510bee35b82fb14651ade17e830913dd15e60ab849383c24c8a221c6e10dce30ea139c0fd04e5107ea7d959887eb16a420043bda932074a058d5cd27320b0a050c3f503de45fc36080b101421b1c28783bd083e02d435b441fa9b2126c24e80590af20434a959302877b0ef405a83f5289a07bc8bf86c10162028436391f50a1e0644221849b083e155c91f444382960c5441b8e54883f536424d81d3020a03221dec1ef22fe1b1c28783bd051e124c20f81ef22fe1b0405080b10d8e143c05a94d904864f5c924820301da0714a6884430935124e076931a883f4a240f780b507ea45fc36080b10142536436386c3271e15442498059083e33b4394462787a2189a394d303016a03b411f809923cd124e24e87b929a207140e68ced047e026220fc0a1016207bc8bf8ce100e90ef61de803701ba05e42b1919d0e9e1c4c05243bd877a0fd40f7917f0d8202c405081450ac23dba1dec1ef22fe1b0405094d901621b1c9c792890a1e0ef403d841f0aa2124a20fc179083d124e8ab94d1093603b422143bd82f20ef420f444380b24c0c24981d2828b4c943d083db0a82051220fc0dd0a2e3e347cf80a50e1e1edc20f85f70885163e01c9200883f0f1499283d11edd0ef605880dd02f20e7c7b78f8d0072027c38a879f07a20e3a050c0b103de47d49c783f525120ef41e2806b01420e7ca00841f0aa24c0c2c7470b806e46749d3809e8b1f16bc38585610b1d1c2e05a80dd02f2397c82980a5062e1c4c147874f23323dba2c7c0dd02f2163c01c8627a46a02922c7c5af016a39cc72a8317051e55f422d8e6f1c6e189c9e340a1877a0f141fa80dd02f2145c38583db0b1e446486c85610e5200e41c7879f0f2e1c543db80a1087601ec041840507fa441a2c7c3bd23ea02c438585af07b601ac1e280dd0a2e1574077858f20da414c72a85f70e4700e465b84428b1f0e0c0f7917f0d8247d418b83150b1e07340678aeb05c6153415c86b08b1f47d40f7831522fe15741c186c70d820fd4944850f2a7e1c8c18b828f01ba05e49eb82bf0b1d1e26829907308d63ae2394c0ef1ce11c8e0e2951326051c2e0f7917f0d861ee41fa938f077a1c8c1fd91f5016a0f1406e81790a2e16bc3858fc1062e0a3c39480a50e2a1c4c408874f24ee3e3495a8f848e5339ac73195c71ccd163e2c78e371cbe39bc50d8e728b1f37dc05287150e261e7c3a792771ede163c1c547238a7e0f4a385c179223239c487980a50e1e1edc21d8407220e1bf60bf82428d6b00dc394458f9f42189c7ca457981da074a1dec0ef289a4c9405881ef22fe1b048fa938f07ea4a2428783bd2802107c2a88ad100ea116c064805700b21b1460086fd143a2bc41638837161e41fa2a8c5530a8a175220fc5510a8617521ded325016207bc8bf86c70d861b048fa938f07ea4a24287824302fe107c67480ed2a7e0ef42c780dd02f20294389874f05d60a3c2d7857923323d322c7c70b0d6a30642c78bdc8d6b449439195d50d691c8e86d911b07a24fa2313c627088e205a385d5d517cd1aee1018256877b39acac893e91ce102c60f780b1001e45fc36183f5077a107c200817f0b52090a1dec1ef07ea45fc36080b100da010c1de86bb00224f342a4845f0d6e126a35dc6b709390ef60f7806d001e00348bf86c30d7e1b048fa83f525120ef438586bb168d1c2e036801108b6010c02280b1062e0c54a7a93d7038a1bf618b93090dfa2ea45f48b81067a3f4237ed43f1422189c60d8bb3192628a235dc04301620b8435bc1c503390ef61de83c1083e151c20046b58fca2f72359c3630dea179c36b46b1a6060672348c0350306029a318c715102247f2306c34316e9) (ReplayFast.packedGroup 6 0xdb431d88a7108a24ec1c08387061a0c2c10d48458d5e24ec28588a70c4a15542a1836d0c76009c1c08015070e04cc44883412155029e357893b07060e1c4928933014e2cfc6478027003a008c00a8383070e2cfc46c86b705f22a9a421c66703d22f5a417c383070e2cfc053c4a7014d1abe1b6893e8d2706f435f852e8d07250462e88668a170db42858667127d142e1b6850b127e13b4492450b86da24ec1c18387127e249436d83430c4a1a4c41c88430ec21e444888bf70e5222ec130826310ca24dc53d8c7523a6311c1b6893b127e249449486db0c4a142ca76436d92760db450b868309b21abc417826504c21ca419d92450b22259a417c36d070e144445146af86da0e1c28888a300460db400a8c5b038e057450b83571276009c00e86af1266219437281dd249e29ec3fa882f0d6e141c1c1838724123132417c383070a10b420e89208d5f0db434184d918b6071c0ae8a1706ae24ec4a688670d5e1b948c688db11051f863248845108d1d660f095ae86db24b4417928906da20d43ac87288bbf1b9c2ef475992761b9c013801d0046005449288a30d6e138c19d85df86124b121b6c82f251224b449d84d90eb2249449b88a318b2248412e88bb0bbe031c1bb81630cd614241ab8027003a008c00a8383070e1b9c0ed833b06da24a459f88d928d61ada1b6c6e7108e0db43f04759924a20bc94488a3125a24ec4348bf70dc613640b1866b0a120d5c013801d004600541c18385070e31d445d896b0f0a211c4948b3f19321adc46c892103ae1d624b5c6e307060e1c63a87ff128719243258c47125121a619d84d9004e0074011801525421e3c39e925f02321ada417c96b191609944ad893b06ee1b944348c59128654343fa8791105d322e499896b06ee323449d8383070e249482d8929167e322c46c4c8d89b624920a0c4470281322e179925092d725ac1ab893b07060e1c6468925126624dc63a892d10ca416c28384db0cd6480c6458928991f192c46c4c8d98ba2484286896b06ae24ec1c18387124a24cc49b8c75125a416c26d842b0cd624a4a4f8c8b967e1fa494288d899130e0c1c283871dca3bac2038ede88470e0c1c28422990749b428e4aff8482069242cc1d703be216247ac385070e1fec57f866511e932060f3925698fb1bdca13495387060e1c324864b12a5253e2858509129d317e3728383070e1984a0d864b18bd31de06080e091530e0c1c386490c9622a20d5c5d9035531ce1a4818c81fb182407e4423819e108a45fc35506b62fdc45f4be1844a090a47ac95b18fe23d253dc0c3018231ca463d3c9260d1eae013801d0046005435b4499a90a12620c5c1db02c2062a0e5c1cb0dad0e4e01f856f07251da615f813087270e4c3b4476f8ad6181c139876f104a507213acbf7117903f607e831b04ea457490c475d878e101c55a87ab16a11d16701838a8e1305a4197464387a2439a224c1fb0ad2167c9c0919c814f029c1e28c79003a005403a43f1a19e119c76b43eb85660ac477f437784c61ca2107cbe114f5029e053820f06ee0e0484788b70f32202c1c390a507d642c4234892487d715542a18643070e42941c290990702423c3409181215e1a8c856868322890dde053820f004e0e0400a838507d60ddc85f88b70f3e1d4440f82b102623b9a1f5c027070200541c390cf116e1e7c3a8881f056204c477a4377814e083c46381fb0aaa009c1bb838107060e141c382b118ee3b5c7568ee10ade22dc14582890f2a1e7463f8b3f0dfe24b44948e9d089215fc1d483eb0e89029e10787091e521d747af83831efa0e147c283811ede009c00a8c7d1c6e020c1f88691014e4f2c74443f18e1a1c548ba879f071e14cc04183f098fb1c2411e8f288ebb0e047b78039047a38da384c3851f0a083c2aa80270e121d7490c831905163ce418d8f5e8e130e147c285a3010a0e0c7be870907e30fc42038f8c841f083c1478de507063df41c28f851f1a101c63e8c5d124131f691e8c78841f0e047b7828f18f2083c3a48c7d233a00dc72f80ef247931f61c085631edd083e1c08f6f0ac60e041c290bf18fa3dbc0fd8387219e0e0c85c83771fbe083c2bf90530fee181430490db057640ba63ec59f0b46436411f900e98f709dc16e82db0d92242263ccdb5043e086478a4c77804e00540984c758bb61764639c8bb187a2482638c1e1060a56ba633c381070e319650890db1dfe11ac8934c638d921a9a62fc8e7167e255a62ec383070a554262dc385070e323a62cc383070a251250bc4f30d05281650b8a0492a7238459f8952989b24a43a18c47967e23624b7c1bd23ad25ae623896b0dd225ba623c6e30dca259a622c803188736843468dac988307b41ba4bf784b21ca2454c895167e22a2341c385070e1a0a44dc8a717ee226a5f8c4f517e11ca6013801d004600543944c3d8be20e0c1c280d90845307e0e281bf03412ff689190d708d244aa5fbc875078a00741c0801510b201c40328bf717f637b42358d8497f7119c2318d7c97ef0e041c38d831c2211c46f44bf182d64d3a4a2c5e508351abe1c183850182030c35748db87060e1c09e813f11b62cfc4a246af92821abc45e4bed82ca049c0d04be18692263253dc98d14f64eaa5efc4ed15392f5e19e925a979f41c47c982a521452f367678f63056e42d25e5cbcb0566)))) (q (q (ReplayFast.packedGroup 6 0x714ad083370d6e24ac47581df12720d5c33581630dc6261a296c2051476249c012801b0042080c00981c7039a0b8c32386c92b420cdc49c86b7125623ac371813f03be0d5c335816323f1120e48f85d90a1a07bc43182050406235c2418257038e193c2968cdb285e1b6435f893d1272240419b864b03ca0bcc1b794ff11d5193e43180250036008400984a11246249c49c86b705f2077ca4882591201120e46b891f018614342a9802107fe07bc2878363004a006c00986c30d9609549c395a11246128435b892b124e053409f81df0c9e111c0e9848302ba1d0c3ec48398372211a417c06302ad20ae33392ce90530814101870888633104218482184c21ffe00d80130faf01bc6d647ab9fae3d941088de0870f05d41c34773840a080c92a45eb8bd6095a0a2c04502891ca618694268d5f07744d0468f8d921b044b783328cc3192c09e872f0ee620b40aa891b0cc2044c9b846838be254ca304cabd186515560cd808d2579150e238846b20e914665938437132d12663708d6706d1108e376949288170d1c551440984323c4a1e4cdc71b96182470a439186862c2a0c2ce57213e06147634387840a080c33e8336870b135c26886710a050e0e1c18347068a2ac21c1cb2b069229521c0c3c9079e375217ec80d03390b462b58390836f17dc75e4181886e1c7a0a0d5b71b11031e3769224814f193c0a04027837e475a011c0c3085a495ca86401d8d961aa200ac1b7070e0e140538c7f018e1eac0c081e312761b9400e8027070200541c182d1025a229c45480230a3a1fb43978773105a198450884a7167e22549bf821916fd0b4649280a708124da413487ab030224ec13a82d1003a15540138543002a0e0c1c3864102620a24a128c6685a3029c204867329ea236213ac1e30dca192c09e9514814f029c47640c7814e23b41c3838518fe24ec3d580c706120b4449d87ab061206044a484df24a1031e1c3838518fe24ec0c086e50f562fdc0db82d104ea252446d88bd2a3a0304063868285a324ec0c086e50f5600741c0838325f6018463c83e3095906de3d5830b1275060600e893280e3142403840658c520bf40c040238046136c27488ac804722c4271895a803b009c00e8023002a1adc1c183870816102437881b700ca128424c41b787060e1c2058b3f0812029c49d854311da249441588d90ce615fc28483590c9604f417c88a303ae04640b08155268a1cac3b882d104d2495419981c5093e1b3c2118921018e08bc45d406587060e1c2058b3f081224ec03284f9124a20ac46c886510b2228c2848359027a0be453d8071823206da032c915003a005403885190812029c0138543070223b449288650afe0194096868f17f604646c2468f804e0054096889a8aff19cc37884f926d207bc0b486a914c2068228cc40b08120e0c1c28387251232642bf440b88124a2420585190aff24844518925004e007401180150d6e04b408c8c888a3310244159289114605842058929142e253c49d8027003a008c00a8383070a30f4aa8841d1176219405d835b03b21adc09f941688171abc4924409927e20ac28c89251276189436d88210a1a10242aa85430c760e0c1c386652a1e1a3c2bf8d431072102c4a187fa8aff0e0c8754519924a24ec31286db0a32208428684090aaa150c31d8383070a1f5c2bf88bf12a6238444482f929ce20a487e90eb081623d22bfc925127618943ff8729241615542a1863b08121a3c2cf8925014e009c1c0801507060e1c86690eb222a47c47f8846b03fa15fc779813105720a3c6b590348fff1f5c492893b0c4a10242aa85430c760d9443b831520e11f5e1c18387167e1f5a28cc5190a2e20ba28cc93b081224943ff84e70a321fb441688d90c960bdca7347ff8ffe24ec2048925070e0e1405388fd18fe258c26d85190fda20b462f85550a8618ec1c182f711ce2cfca6289568fff24ec3ff89249057029c1c2838711da31fc49641af888e120c0d7927c90430e0c1c283870fae326449047d7924a24ec3ff8925081215542a1863b070e4454357c821229509d61aa835b04e9102649288210d5e04242aa85430c7624ec1c18385070e24fc49686db0c4a19943eb844712522cfc64c88d912421eac1ac864b05f210249e247d7821224ec1c18385070e43bc6a584071242316464c893712521eac4b587d7270520860538385070e2082357c5550a8618ec49d8381070a1abc3ff90c28d5f029c1c283870d5e208663f88ec8d5f15542a1863b070e0e1441091030706438c1e391090d5e24b448a8447094224a2357c5550a8618ec1c28821070e440c23184fb0d5d208649d87ff8c4a24fa357c381070a0e1c86090ff08d2443228cc6e50a311a3e1c290fc8a17192c1798660879b1bc42974377a12211a4853436d8d921aa2053c93b0d5e1b6c33385550a860db431d835707060e1c053850b17e2249449686250a1213841bb8b3f125219248c48447079a449c3ed87850a4620e44b587ff0d1e24dc2eb85b90c010dde49286af014e142c49d8bf1125a236432584e10a121b6c33383570f560be4a73882910561fec4108c7529960ddc49b450b92761abc36d850b114e22a44228729067a21d418481e128ee539a422c027002a04b4285836517ee223c45385550a860db431d8381070e2114a648894908b142c43a85550a86) (ReplayFast.packedGroup 6 0x20c40ec825f040a057c06288e5111a083403181f9063636a2062c00710620314131859111c5031606e80c5063606020fcc25f040608340318da68303006c009806f04be080c330820d1b4d031606282630b22222a062c25f01820d6c10287410212342a003c2050406063492a825f06b618f400381f9018a09840c088f3115e21ac18e831b03b208340608cf512d21d044434181818a09841258181086e218a125c8570a0e0314130824b03f2001c31e82050406063492a825f06b623dc436831d063603044b68741111506060c080c504c2080c43441818dd2097c2ed8857018a0d9400385b9234e09b444f818903010316062890084970994114c203107a06320fcc2050406063492a825f06b6031411481f904c61bbc2e8826511a62264410886114760304483874310f6243c09f8e188453031400382050406063492a88f3115e237c485833f049623220fcc0c5000e0814101818d24aa07e411488f711c6243419f88cd04970c342184229818a24040fc8857000e0814101818d24aa097c13082290a3e2172114c01b002601bc114885f067e3644186885a845310dc88941f99166164445a40c5913e0814101818d24aa001c19d88ea800f206446b85fb1262215c283863d031a1a0412f835b040a07e4114850d1f663c2418f826f04d603142ed85dd0496093c94c878f037604f444585d11faa15a42e191b31022001c9cd424f8036004c127890d04c21f5a127cf09031a1a040fc82630ba2214c4398fd4818b08142868fb30c7a0c8418f825f1262215c283835b018a19341278765059e06ec438813d04c621ea167c7650ec606ec16786bc8c9b097c060826d9202098443140c5840a14347d9826d04de18f4190825f044e08a4498850706b61bb494c88770f0e030406287fb0c9a1c447ea8f090ad2063434081f910aa46ca388cf0903f20904720803710aa1c4243bd29923c6093a439c5692365215e0f481e703ba2264130885690e31b94374896c90b31e847e44819926220641028203031a4954475815f113d2086474815f11312066410890110324a643c386ed0a0e18f412f8247040a3ecc1258a3b0406063492a835b11d6249c19087fb0c9224e241ec5d110d11d0e0c684d90d5619c43a148198a0e20841028a3b031a097c1ad890103d24a643c5878f105a06ec09b82db05c60b9436086c9248a1364354861f124e506c49c4431831a081421882c08aa3141c12f835b040a1bb494c878f0f0e06ec2a887fa8fe719c4903463d8c7a098400d801300de080c330871f9b4e084c6c6466184063c0a31ec9010bf618f419d889e8c7b080c78f82131f5517ee1028203031a4954475450d841a097a1c3c7af22e10cde77b890b03c621ea0c6c33712020634286833704be091413382030a8a154c2ea8243016a225c1c3450d831a099428687fe8aa3191ca8f450d927a0cf44754387840621dc2a8824306d303bc6d6418d927a0814101832f02d2063444f42ef80724ea20c6c337031a0d24480418d866e097c0c6820d05dd06361028203065e05a419886630a1a0e1c46988dd1126076c272818d11064b3a177c33706320e1c1028203065e05a47d5815d04be17ec44c88ab0dc20bbc1b4878f0f0e1e143b092810c7a20f4957463d89c222922fdc3870bf613b427289468bf73f4c1c3820504060cbc0b48500866f098419b450d840a080c198832f0d92529a19bc25f0a1a2164131833710e225c40f3851f886e4b542904337866e098c28688590a3e21b40f3863d12be0e1c47b8dad0bf61a341a184d9100622cc12088888c7b079c26e85fb8dbe08141018dad1b2217ec4668341069623dc38488b28bf70b94186896d1116238c33094fc8a3f0cdc28688590c7a097c36f81e7086e4b5490187f30a3e13642fd809b18861c7a2fdc25f0182176c10182430b7217ec40c871d261e2214439888983da4c02441c5b92769162609f86df06161924a45937b0d1653e2286c7ff0a1a098c43780630b1121be436863d8b2221ba2c4c88b0b222232286c2630036004c0378557040a00942a285890c7a143443fc8cd1053164458f458984c620c4414858890ef15142a982030baa21a6ac082428b1316248b5482984be0814101882910d221d4471820d1b520c6c6d348758b2224e2434c8f70b2223e242cc26312d216444b244839476129a12fc8b904ba216412f88b90906219e498891f085624d242cc8b904b62162432c0c32925216600d801300de444a422cf371e920a5474247d99f8a084c7a847438fb225643a188ae8fb31f6445584db11491f6626f84e9128d1d0e271894a8d770794ad746b7947612a2327ccaf1ac2357a296c1cd04ad14360988bca866f006c009806e835707940d5425f9172096c45c825f122609742c9893484bf218c45c8203066e560428689350bce095c0e0825e8a1b227c286893d1172120c48f842f0bb2076410182590ee62404475833b251616e4121450d9172120c48f842f0186096448089110f1e1c74987887e866f218c241891f03de0cdc27c893d04be24d421786dd10fe120c48f80c304b2240418294a284bf248c012801b0042004c12f94bf120216bc35b8939124e0794a484337866e4cd449a448381b217c435d433790c60814012801b0042154c101801307fe247c28685d90186120c51d89270a5a1aeca1186cb026e)) (q (ReplayFast.packedGroup 6 0x22561d983e09127034412b45e9838e47a48a785e90841224600f8130911f223c4488ef908de3b52448c46308ca3b6a447ced91e01223604981d2911707b49324765856e466a269c3ff07fa16c4269450f8a1e1d92443c50f26511e4628787908d67143c35947638a1e1d8a442c50f1735220e2878a2490ff143c5e043bd8a1e0ef243dc50f263121e628789608367143c0d948778a1e4c6a43ac50f2a7d21ce287957a90e3143ca1e486f8a1e54c2436c50f2b1121ae287954090d3143c6f948678a1e2d4a30ac50f0c29218e2878c0090c3143c9ba454d8a1e153242fc50f26552176287920490b7143c8bd46d78a1e1b5a0e9c50f03a521660ed833b1952497a054c50f2b1202a2183c30724a1184e02093e28a2b184c171450f8a2a143a42bc5f72351215660789c1085a30ca429d3ad233109be132826e909f49dc01b93ac90834b2428e483f8c0a4f6a289c5490c8108ae11586ae8a1f143c28984a719cd04ae021812a8d1f03ec01e8125242a0e32319c6330a7247f2181c68f15250bee17d8bbd14260c0c580483d938613744dd4839904230a461a84e1182d208641084e709b630ba419c819186a30a42728a9c9033206455184dd1535208660e84dd1829206626f84eb185d1ffe3ff84e92b711ffe54d84db152d1fee22f860f0cda1aa23fac35f0a1e1bc433986b28faf0e641cb800d0a7a0efa3c2c0c325d90d66a0f83588d1f29bc53e42df9416275c19e89d8835f21043c2883f0faa06ba013c30d0d1e54a416f86bf004d1e4602093288ef32e6414647758782378a3b4d3bd22ea402a3b2c05d288505d60ba867d29e51d8e2a6819e8ebb1fd43c8946085473d941518f328e87035c0144741802a08dc5a584908e7b02dc05784f08e7310dc0f392588e3f09749f2471180be00a235ec6710d4d1ace2c09444814f20e40534015802a530a358c01517dd03a600a80e88597005416543a5802a0e9233ac015194d198600a867482df00540b7464d802a1ac2322c015260518f600a929e8bf70054a8445ef802a4afa2eec0150ef1171e00a8a908ab30054a9d4281802a0a022abc0152861154e00a9332819300540644551802a48722a6c01526590c9600a83248a3f00542e3451b802a494a286c01523b9141e00a864489e300548ab4029802a00a2248c0150ab110c609f86ed1895108e30b84bd08c10f361bc8ab500724a421dcc2131cf50e4e781871e86cf07841b3436994760c521acccc1042e332219bc2131c7d072e0e481ca835b07740d6432183ca0dba18fc46307250c762b3875c859f010c3b4420f86ca083a150c1e9092109bea20958e84db035c1dc426b83d217ba125c08d09e1092628786b2848f042467d422982123452113c10919b9034600a824504be03420fcc35928d506b636f9326831b075c28d418bab9e1ee2099c34b0e71027e307884e81170d649b0402586722a22010c1652af9001e0c680070116062c13f80b5035a03742fd802102f2097c2ab8205004a080c00981331f563ecc7848e41044e00dc04f870d0ece07e451d84611f9e09cc10e829f05423edc74a87692be507e60d688d6826706b446b82030042084c78f85fb040a3ccc190831f04be091c1248007026606349448901126207a42a841ad8bf6097c0d6822701160374010800702f208142a28013016a08347d98f091c8209ac385856f10b106b6010825f040608347d5413384c2022e3ff8021835a04cc0038021016a063410182430b72099413080dd040a495412f88eb04da24d419c85db1036022c46241ad8042062c0c68203000e0994130820524aa4a2448088eb0672231403c8867019f033c8bb418b802a063400385570a8a154c2a6914f194e058e27b81ac8267001c010818d04c24a2419b408b800e063410282e505861a8c41b915105b50086099890100420c14183888c8043218c12f80c10042022cae984228117218c0c6808b0dde10b448f85d123dd008601089308267098c04540c580c60382045c5fb031a001c12586f303da20cc045872910ea006c009806f04be0d6c436895f1116238c4b680c10a12058c0ef8741063607e2045c18d000e092c62082e50de607b4419825f06b6081443f887510da257c060850902c6022c4718a3b12aa222c09f81df00c64d32045c25f040a006c009826b041a3c1410f806f1b51008600392890319001e44f80c5000e21bc1148007800e07cc130818d0de2143c102820324aa1514010818b01360da40998079048203ac077824f251e364448e913722d61a6404581d30dae0b6418a418b84ca0984003818d040a080c92a8013048609bc26c84f3073e1a8c480893511d624ac49189cd06761e3caf895f30e7a11d40c5426f83e60f340c640c5818a03743ff424f8de24b7a062c0dd04520374062824b84be091413341818a5e06fc1714133826623a41a288c082670cec19f88c2818b03141318133067e21fa099c18d040a080c92a80c504c6001c90582e503b2009400988c111ee04cc4688a3b11e204ac43c88f90c9204fc5e581170dc6187c9fd4133831a081410192551182097c0128013041a23bc099811f1cea0a6474840c5800e482c17281d904be030406e82050406063492a835b0036004c418806f018a234447c88790c960834031813d05a632143ba871d037605f407040c581ba006c009800700de) (q (ReplayFast.packedGroup 6 0x27ba610c2770661300e1598de4980313bc021806f0bde1f0ca3443cb837e0672000c3cb0001215e2ae885697f70c249c941af89c206ba13ac2f904e90bc60f082f08c9b001c32646b183c252421e3c3c71281145630d85148a171b9c2854677800e1ac213ec67704f915be371856e918f12ec29f8401003e150422f417b83be05ea0ecc1d9118d01c60eb80708e7f075c39f42f18bb60bc20b6c16d29d52db65b693508c4f158431341458f8e05125fbc35d28950a0610282808aa7001c2a94bf1934e23f45dc4bef8332064c3c84add8b9e001c2ee851b0b092b2e80d90f11fee445c4a091048dbf2b745258343159516264bd89c3138216244dc463f977a2efc3128bb28047008c6358c3b0dbe30ca011c9dd0d5e18fc5d88023134d2f5e15882b31d7d2f2660b8c05085a26da5e3cf691e163d9c7b589411e4124960038924915f22bc9c84ab9a09e3ad423a9070950751a44bc4a5b95722a0c1a3834914b517365798abd24a21732099cc1714522a5c0998c1c922b119c48a90d48c7f453431f93728d5f30845dc9393145d18fe31f92c30f1e04fc3f88c27184a1abc54c4a83960a0d2c5414ab995722f4c1a28b388fd72f241a58a80864b186ca4691a28197032c19245ef8fd617ba5e0c10b03a52d465a88a7484fb09f41984bada0a6417c72a907d20da0c748334ba5800e03225a8d56516a12bce5178af317710dae0ed836a95e730d454e9503182d1b86a818c3486d71b841b548598dce2162573cead1d963d7c14f902887230e445794025804a2b9a5c2c33b17092e6e86d8e5f1ede157c38549258a3624925b5c1e314252d4e049823a96a32dd453f8343177d244e86e891321a2223a55ec51715792d2e278848700bd2bb64308882957b14a44bfc4e709d22a8a2e6cbbf142629fc5d986df25f5147e2e686ef0a3e14344bf490d921a1b5a0d6c34303592abe79b8f8b1f063c9407e8f5a87fb02541fe4aa78c1e0b12490c16b12412a6e33886d69527573428a845e917b07ac076806b00da22f2548c127025200a2544c13f258129f61e58dfa924307240e58169124129ee6c98de51ba929be4be821d0442364a313c0390c4d282e5058f41042e3c22505c21d1415298601b8852944b4ebc8ce4a179e9a0b348294607a8924e241dd44498c0e0df42244a11898213ea0f9c1f301e9282e1098fb6940b001c0d181a5008619124f0c16f09a127667b0821f1bb9275e0e280990a0d273672282731c7905c60e281710c320b8a4d0c2c5130f1174632497d9b9a087c7a04173866a05b4451833082e305cc0b8867e92f30d84283802903a6042c17148e591ca074a4bac2c505aa074a29bc16f0a6d25c614682c092df0b14932828c923b20348f091f3123925b660b9251176525ae42d812c919b217446649698ffe30a460b84e31539259e435863a8c87439c32183cb217125964398c030921258e01e8e2091ef23dc5e347e3808a1f8a32ac6550b09240632a890092c33ee41098f4292bf085c10e8f0a866f0cdc71547458ac21d121b3c13f06cd256e1098fac92b30d7c0e949578dde18043658daa92ab536c1eb895491c313c402488e08d0b1b04342495587a2373a4a9c2e1174a0b8a4a7c85b29b9253628383149297387c6cc49498a7a152431d4403812a05bc2014947975a48024a1cf0d080e3c3a3d8d37d080e1ec24a0c5a3010a101ca09937c927f001c014493d96364944580493b8c0e3e4a49cc3610cb22dac2d986d6887b101c5a89435087924de04980288d7b13f435e8502926b08846cf49338296196413b82e292630b7c4f0492d80be1912495c6ef0d4d24a643586150589234e58f89ef25962c6a457c8d3115e0ab4779492791d60b8a492c5b7092115be37286db18d915ae2b5856f1bee3e9a491c6c90b6e23aa33ec67d28f12486442867e923f161424848e5802e239248ec50f07851256436922a882b125420a81d29193232458f491b91d61b5a48ac471111d244e447847521b924460888028921f169c33b8490921b25fc32a8490921713ac52949078a821162480c3b30b0923f62168bb091f3078c4bc48f7955e3144a588c5691eb21b4479c861245523c6478847108e64162478d05508ea420a477c46f1d7523b635983be91d7195c329849091d305bc26a45b18b621b5a473ce6508d23982472c01f0299238e90786d68117058404548c993ea2cbc91b8b36892b017424a43818702232484348e187c6123c1f348df89160e1427e48dd838e236e0e081a091b3526c1e883d71b29235e0cc819303a5219e43391c709f5146628c8b2891a722bc74247b18f6210f2468c9c1136e18944e148cd829a074a464c3d51bad231682482b71d61229e45390a29187241418a48c19eb2101c7ab48bf855e3d92000c561080e00041c748bd8c8a074a45dc0f101d6074a45cc055297122d645a88b912ea047c4b948b9823204744c148b592fa265c08b898a91672bb49f548b1813200a2457c2ab055e3e4a456c68d0d164482257c80b0f49114629c859908a212bc20148aba7164f92454c3270485229e15b8ec6914b0adc85848a38c2a0a220fec1fb03fa3c42265c4cb03950cb6196823a8527228c15582931d55228e75a829f2041227e0b8889b82da00a224ac4952641226606480f48ebb1d74a33489797325732151ca05054639f2013c277004d) (ReplayFast.packedGroup 6 0x33e06783dd089e4e1436080a100da03cc0768249062e0c5402c800712f255dc44a444f889e033c124805904ce01bc0208243046608bc3f183dd062a0c5c298805900de010492582e500c21c2c15d889503de067491381c5154922c6af38f6317f617dc7ad470b800e15dc162827b130e12441d78537991a30144db842f1831113e067824907ba0164120823f0e1601b40509385089e1b0437880ed000e03cc18a8979003e0c5c09685368edf0a3c5fd8f331eba3d547b285910edd14de0038979116216a429b83ed12e922c600389d710961402385c23f0482033c12483dd00b2099c925870a8fcf29e4543470b862e0c5438588b104ae1b0c3f3917f029622540de8c5891630c5c18a81c7039a316444ad5e71fa11c2e0f7819d244e071c361825682e3323c8ce40cf84920c5c18a83dd0fc601641d083c505ca01840b8870b000e22c407780ed01e601b4121851f147601e400388950226216c0148097019e18245bd4895851e193447189dd11e6225467348b1862e1f8c18a83dd00b2099c61e806f2496010412182330a6222c4471c27b2b451c2e0b8824907ba1f8c02c83c511c6037407780ed01e601b418a800704862bac18b828f05ca0184489811310b60afc014807b2aee025c6748b7b0c1205e4202870b1736379471b8f9f0072331a489c64d0b99238e12486fb0fc605c418b831507ba01641338c3d00de492c02082430466094c494853111630a3c1e2922b16f62ac444acb2d1bca084c7ef45319476244c5b64431a4221aca0b8c43100da03cc076800704820c5c18a83dd0fc601641d0806102e2172c03c85d311d62db44bc8c9b003e28144ee85a5025a14c22d2c69d0d2e246a298c2e5112905c6218825b00da03cc0768007047e09041248317062a0f743f1805905ca1bec65881710d9e16944bc85f32aee104c4588ce882e332c4036800702e228eca5680cf0b524ec41f68537058a074c197885b0a9a0b641fc88e282e30b5408382d703a600a444281710dad10c602c924b0492099c003823f062e0c541ee87e3078a0b9429885cb0ba623ac5b6843104ae1f9e2f895588863099c18b831505ca01840e680d905c60aec4c384308a63099c12284ef047e090414787e30a62095c2f595990be21a0c1f6855b0bc22f8c5ce45e197c6390c6f2838b1e4a518c7c14531838e07040e6819d18b233a228fc2d5020e24dc0e94423a19a42f480687e71da5092612483dd16f509261ee851f0a6206fc37a805904ca01bc02084ef062a108c34292290c0209242f0895325e5108e1ee8531037e075437a95bd00b209949258c3d000e0c5c18a87e307420b9403085fd0b92173c5b688eb12360b8c21182bb18ca339a28fc05904ca01bc020924b062e0c5417280610a3e0aec51d8a49125624e430086ef0b9924e62ff85d10b9e259a495c1a512561a1417183cb838a0f2a28fc25d00b209940378041249613bc18b831507ba1f8c1d082e500c20b1416a827b04ee24e44ee851f112b2684673451f800e225428f85dd150924e6162827704f6097402c826500de010461e84ef07ba1f8c0d284d9127226844b6493989b209940038895075a463c2ee80db08be090c2bb816b044a551449c81d317e21b640ea8cef86de49443c3876119d726f456b8785181524ae2ff892927f1147e18a82e5112a052c32c89530a3e48a44958ce88a3f001c28f8ce996a23f42673cc131452293c60d4ce582de135a40fc2b1103d248e367892293d327a458f47c98f92129a66ec28b2a0e21c266dc03d24cd2f06278849b07ba127a083c107178133568c783dd167d2fee61b8bbb14622fec6114cd19202143248ac9011106198436b4913857615da447c913111e11cc48a49e9861627a2576c5b107f5286ea2d854f1435132e2658aec9993555430889598216041c4ac8286974f57545d34a098b621002174c2e9141126c653186a3136132364db8c1917663014375886495371bcc54d4aadaa0e21aa2d8c5ad0b61262e556898b086e2aaa5f1cbe31919331659392511605330e25d845a998304fc0384be3a3ca26fc2168c0c884b10945f1442b96262c742158b1a997f0a741598f369977055c0f194f8997311d458a4cb793620fb265ac41d08363fd40e081cd2b4d234e65988d293d30bdc4f44cb3963a265421b8b1a996314f4a034965a54a2592362d23b244e1b14a264cada2623bb2647c03f191d0dae333836a995710842e2491b86c2246a458c0210c8a22c2654d09f1cda060c777470b9f0a1c2c7334ca780f25662651c5cb11d6326a650d55d167d327e86284652199326e03c887e946f28dc36b4c9989ee069264bc327281a0a3251cc4a7233e28e459f4c9589de5342649cff50b89324616689638072258a647c0370076388a646c9bd181610bc6184c8b82d22d4a642cc8527c932260bf87ad27c932163d68d7697c7488c5f14c7588c6449a5b9c34916e52ac660b89b7086e3062218cdef08612a068478de51ebd29ce5398ab1067a2a020e1c1c30339319e86b8de51f39317e8638de51f1931762ab842098b71b2c2104c5984ee0ccc48bc6c912a518263049535122e2f542bc4853806a214a626cc1b0b223062623cde52bed2fee3738bfa988723ac2f749198a9e246261ec011247130a62c889c088632ecc60b8c13086228a256ec61515b9234e4698b17027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ce57581710f6209ca421cb8f17760cf461c47b1885e164460741719bca05c49d38e2d1c921a4404182131fb1173614782671fea001c03088eb123e0b8c31b886b0796148c29b922f0b9a379453b8e430b12213a369c267000e090c2f0c5e107db153c31b83ec8d5f244c55745e18ae2154431d85a58b9616922e6d22f1bca42447608467211916262c88a788a2b0c5c264c2bb0847120c18a402380460c5a1b3c2b32b3902864538f5a8047028406782e500460c549a894af0cb2052c66a83df06ce108c9148577180230f4277800700c20974a5a92470a2a117c28d86010db2173404d8041047a01bc2c289d3124a273426480b90342075456e836f0f1e1c742c480c701c626f22c4c8550b1226f44db89c31086268a2e6c25d16a2018420d8add0b9a069412184d9044a2a1a211c31526a20f7c2bb865918023354a578c3d000e099c5cb84230df6238c1218251123d108e0a5865905c6196413d951112290d9e05080cf117a0c5405080230cb23004067935107be52bc14784ef000e0f14133823f048a3fd41d186d312ea17845f18e431256108c23a8f9283fb4edc539402383fa0c5405084ef000e033c17289430d0a292401180410a0e254c48283668b1303840608ad286cf0104914924709de1ec41ef83670dea489c05c4367808201bc4e9823d013648a427780610d5e092c5aa89cd23d617a436c944f0f222b7422281d506de16241b346afa4520f7c02084ef078a018405c8bef25662b2c41086af16cf2e345dc47b1800e0f842bb851b16cd16263c7871d171a031c03087b118ee16225c6cb8d067a30d24e6c04109de2fbc05c4023862a0b944e68685008a13bc003850712a6090caa286010dea08ec29f8c0100c2008a5aac60123de54ca5a8c243058a09dc38f49cd8aee0c543428c01000e273437a86010a3609ec1624023a452491c0038243058a089413d82770a364f94300841b0db22b7454384d9034a2d440114add934e2ee48df8bb0950f09ac6774a4984ba07f24a1c1fd0142033c45ec5ff0bfa0c5400385c90b9e23ac60087bf95ba0b121b3c3670d5e56ac5de8bb5246e284a357cc3318d61aba1b3cbf110aa31ac35787bf237e289c1b38c068f7f25ec1b389b88d8b22f462f41fd819e02841338ff5062a30f4277800714921efc02283df0a0e0344482894303fa02e45f7944c83fb0c544828c3d24561b1417280610a6e07f47e882131ff63fcc7fc8e9d1046391a4a1c23f0ae62d523dfc0a10f7e15dc54380cf04ce3fd414783c505ca018429b894308ba0b125cbc267187a13bc0038041047a141c068890516ab154412b49438ede084c74d47bf819e02841338ff5062a13bc1e282e5047e250c16283a308ba099c7fa80610f7e14da524c0a1019e29241ef82671fea2f8c5bd4a8784ce0c540038c01128608cc475491f8aa2095c11988eb123d292606789cd894e0f824bac5d312db00542a88584928730f4277800700860ae428388f781a2508a2f0c6fb062a0a3c16282d70bc222142ad85d4917b22f46f28f851f3e3df418e8e36917b3dbc85f8e5f0d6a4362427c9a7085e2ec22acc5d10ab218023d8cad313211dbe62395b4884737942114737a19237947c74713a4761c3e02181970322221a386cfef04263e3a385c8f70b222d5228fc06117f6529c0b786470a3e2ecc53f8bb514262edc39b8b748a3f018428f86098b2228ca28fc3670b2230920fecf951d1211b47d040a1862e22f4003870b00da01ac07980ed01de033c17287130052024c0e9851f0c9a0ae418a82c9029603bc036806b01e6193404b807b051e099406e83c500c218240fe870d11f6028467883df0e1e37945308e5a8e1f1dbc49d896c8e1b129c427460981de01b403580f30c9a044c0bc80ed083a099406e83c500c2182428b80a107be09cc6f28a611c5909ce5758273014a1c3438787150dfe1edc3cf843b156a250c7b3937d1ed109ce1398e271c5e1ec4718493b92763cda4b6cf111f263de47c18f910afa157434495828a3f03cc07688bd00da01ac28f484fa2323e344278e6a91cf1b9c2bc48bd81de1c2c12147bf9d36084c79695f71ed63d9c4a08f688e1708fc036806b000e03cc07680ef0e16193442d80290aa635ec32288bd02f2099406e80cf078a02641f09331051e0ae418a82c90296129c661851711f633b42028c4d0f7e10ec721884b9bca3e2c2348f928f7f1ed43df86ff0ece1c5405289cd0752239c72c470b847e1c2a28fc007062a0c5c28f871323091c2e003806d00d603cc07680cf062a0c5c38980290e16052c66a8ca110965734162470b80da01ac00380ed01e60c5c3898029051e0c54067812d058a0b5416b827b04ee11740e9884b012a1c2c03c858500291c2e13283c50a0225d41ef888f0e1625b453b497587c215cc1e9470b92721c2c7ad496d8b222e5a49cc9391bca421c8448fc91282402249ccf571e3e3d5478483c71eb124de7508e951d862504762492b9d32084c742411f823e04744ed492194921802205c40b1602294c1a48b20859f01b4326885b059d244e6f28e42912b084c7f1471390b6041c162470b9bca57c2151cbcb0545102e2058bbf069629fa205c34508151b7681790cf217e03f4807453192420672227c6e90dba314a139d1db1c71092664781711bca1d243a787670e26028c72e82731c95) (ReplayFast.packedGroup 6 0x10c91d82bf0572071c0c8816b07d21fec39b80e71c86055e6f2846f1f25039e51489c902ae077c398871b01ce0304571859115c10fa6003823f17821b3c21083a30d5d0b3e1308c3d0626129c1b9837106ba09041f481a5033a05ac0e284b3093e1b3c32893f9059d0fa6189828f04c230f42538259047e09041f4844f09662e6422a93b3058a4fe439b8e4308e224aa259d5cd154e117a227c24104b20c4c14783e91c8624ac1f6cde508d63e2a1f4ce4312563f344fd8f11149a38ca1b3c26109de0c4c25383dd06e60d741f4836705760fb42b880070912183c9dc88850d2e24342ab8be287db001c1f68261089d0fb62b883ed27f218ec00a95bb0ca9113e2b89401000e568c5f183f512290fa6189828f04c213bc61e84a707ba0dcc1b8835d000e0b942a6923b0572492c0e281c702d206440b58043022609842778259000e08fc1f4923f17821b3c2108be287d330f41ae80610a92153c3288873093e175c2f984450ff622e41f4844f0966186c41e8a07148a291ca3a8980907b055c0f1872f0fda52dc6378c690fb7136c28e461b886e1ba441e8fe1197637944bb8f3b1e560c6c7b044b38966055c51f8591148112ce39587db0c36318463684e10cca12ca30dc72b0ec216445b88ae9139e474a227ca2902ae1cac3b087710c36113c4e58ae129be2d92227c44f086e272465d461b96c6314456f8851189d0d9e18982c504c230f411f83670ef2117ca828ab086cf0b1430d950504c22ac2050c0a106ce3e4c15a8e849597052c32c8acb167d19ee33d8c208b7f2fcc2df4bdfa8e60f541e790ba855f00bc6ae41af835e543a14bcabd17be30d214ac295055e0a5c75442959da20a54815485997522f9c54588591701319e8069013202d3196274925098a7212c827488d811e2232623d48f210a1a2c840467f865219fa600c7ad09f52fee2d08b5091e3066c95e48ef91e23acc4778ebe97e746941c74559800e1bbc2ac4bef91d655fa5ecc2dd05b623ac0e685a913ad2f4e0e689d6939320f44e44bcb8fca27bc1808a3297871b948df4b9d83e2129a5cdc29d056a3a9a4f4c2b5141d25ce0f381dd12e50ba617489e8900b201483b4b979e8a3c747a48f0712823d1a5cac1c700bd2df66e7821f1e852de605b80af0bdd2d8643780b8942f0a3c50b4b518ad246e48ce4b4f85864ff41634a1f801a0f02507c6891ab924c62168b2685bf0b7c4988a1f0676283a5a6ca3112f610bc51342f785ee280233fc5b30cfd2c4637a92ba94e729cc8d04af58dee47ba56ec3b500bd2b4e7a68de520a52b2e26581d2955723ac17040d98be20362549d54307ae0f446f549359ba6087449a40d981b2095a17ac2f516bd2a1e1ba81bd24412a0e36b86b30cb518d60068cfe8c5f041c14645358c6a14d43174a79856640fa53bc5db169d29ce5b08f5f05523e82462c8c51e812926083828a939b2e648e842e98fca0c04174497588361074367935c928724242814925a4c257c248ac5570835244e43c828d0a825662484d263034923de71c81831d190f1e3f388f7030639247418e81078e39da47bce311c5a38a41e38e2e8fcf389c0c18e7485b329dc16c85910fcd22f65558bc306762e52458d2a9177d229e57c833d1671220619c834717251f9e3f38b7d06862f62429d57711360cba3f5ccd5094d1ee60a58a9319a90e0e1c187eb160509ce1398bf28da73fd4133402380460d8418a422da11e40bc8078e5f1dae020411646c59fbe084c7b743f198ce2cb46f283f08b7b2fa45d483491515008e01185888b4b2e4c5df833b1545162603b851f84ca2e9a218c43107811456a068242859f24a44b74273a4a22eaa067cb7906822f4a04fcaf525d22c42011c09f04ca008c0678315062e0aec167823f0a2a0f8402282728a2b08fc18b82bb062a097413284ef0d0a48a451d84a70dea1804aa2890905c50b3e011809f062e0aec18a82650492090c020827380de1a14a3442498ae217442fe85ff12cd027e0118273062a0c5c28a823f01da03bc079806b059e0aec1478b4d00da033c12d86c50da6027c9c285bd0d821afca53833304910b662c48a7684933f442d28a76813f09cc07680f300da0c5401183170576145412d806b169a03bc1678a3b000e08fc14782c901ba0f1403083df013e0b643dc853f049200a4283816d04750926575807b046a092216cc27301de008c18a8317000e145406780ed01e601b415d806b05ca0b3c3628a3b0c6e01e4378928f0d321b5c32b82d90e82074c00395e70a3d1ee65758a3b013e001c14782c900c218ec32994a712f2220403d8249849222c20fec1fd17651b4e0038c85012e1ee43678a828d8b01b4241915f07c117360c18e888b4b03742d285f716f516968838e711dfa3e7c04188528a2b09cc077824304e60c5418b8023000e15c465385a528010e76813829f1d8d09ce01180cf000e13bc61e82671fea0c5418b82bb0a2a09cc1ce823f04a217340228575123e253448245cd862e0a3c1e285c50d890e7600384ef187a099c18b82bb062a0f84022839c8a2b0c54020823d073b253447b427387be008c0678267062e0aec1478b4d062a3fd461e83c505ca018428a84a1281e1b4c11f822f0466094c12885cd0c72171429b827317f60e742fb8fcc84e7210caf38aeb0a2e05e413981711ed61ec67c5846b1d09)) (q (ReplayFast.packedGroup 6 0x2f424acc00700f2246c18a495193e22c0c3ae8b26917b001c2e9850d0d51225e30c89c68657074c1958a4890db141c1714853981230ac21789ba86ef1b2c6684207840e20d41bb479b8f36273a3e1c2990566087c6e5479b8f36214a1bbc24106ee06943e1824106ee081c8a881ef062a2a9429745378a6e26dc0318a2890b357a46d0454b8a96262a41ec2b9117a0c521bbc37718991d9e43692328d1f546ca4440fd9c2237246ee8dc101fa38021bbc207106a039c11f898706ee1a3c42888968d1f1a3c13b83e985b236b21bbc317130e08fc1bb883d07d21d9c4a8483d97fa42b43b3c48305b10dde4c3820701ce08fc1bb87671079214e7b68f74907b0b144e4883d0d270cc4349832e8ecf08fc5cc8377130e081c0738767107b268416c821f10791d9e1628959047e2e6414780e70942121c6f1876714f6214c7b28de52125214e237821f1ea91d9e18184ed0eb72e145d74377862a21641628635051e261c003823f059227241bb82d90632214c01589cf0ac646743ad87490ece34e48188469206d273e7d28f971ee11d6e81c875b2251272648c923e90b308fc5cc898710b20b641bbc3772165216611f8b99058a081c07382e50226246491993a50942378c42c4987840e1bc43548671130e5734225888e934336dc6f484651be1261e10386f10d5208fc4c38314931703641334987a41a4a3c13344dd9656137459243e9930e11bc1f4498798ea436a4c0c4db09ce2cd2453c25704cd033e45380cf068e0ce45d1497f983a2ecc19e8b86840f081c4bbc0e718f1256648c923292a342c4237908e922709dc18a48a7914e2c12241cb992b9a120a40dcb1b09d2294a241c331065e185ca4642079226120c103824122a206942e585d3000e0c5c18a82b9124d176e2ed881a9227039c6d08913040e120c4b486710d520c5c25384ad0d86254400388e312020052385d111223e11a486444839226090438581a5040e0c5c15c84828e17039c385895912fe36824acc20705ca2bca49cc16b09a1244e10383148fff244c60b470b894e081c18a89390482256410389390e1608fc18a9537095a129c0738951000e238c00a87ff120219c49b7470b840e0c54253893904820b943858959834a254615c8a3a917b52d40fe8dac8fff36b46d087ff117924e61038316922730645d982a1136d234e0318578840f039c1038c788d173dd46f882111fc9081e103828f06ca039c12084ad078a1a2c62648cf8e6e212c64f48cb88ca4312347c2b9059e223a345cda10d1e1ee423795dc840f039c63c831304c209641038b1f06e60dc41ae8007047e090417284a7095a1a2c2e986a90d9614341d98acb228e2c542c889f5166e266c52e86e526851a2e18984a7163e0dc448c868b147621444398897825e223a103c25906e60dc41ae80e7047e09041038c790626129c256865914762214428888f167e04bc0819495243e21c2428c8512b9921ce0d2921f2379081e0738c7906260dcc0738007047e090425384ad029619641e282e3040e174c354850d0ce20ecc3e4422b966e29744678b3b15f6232c115468b94522c9c561851916521a2c4cb48519732468a345d46703ce4b52103c8511b4236b4103868b0f71214662b859118a920f63cd8f548ff704349ef47b999ae36923cdc46f08c63e6a0b8cda5053a363a073c17101ce008c1b883730a5e4fe435189188edf2c84529834315ed0e367ca8f291f0a03f479c41718046039c8fa80e7004605c4418838d0e272c7c2b6c59116390e3607383f10942008c130817110624ac4151845d2a0a31320b8c02301ce47d4011837304c20d741f880e707ba20d41898713051e20d413084ef187a0f141b2823f04820b14167879b0d02564c1fa81710ede0e342b6479b86ba244c4458b990a011cc6a83892887173d648b88f1e8413084c7e5420785663ff410382091d2e0e2c3cf87151c764c5c1098fae8d5f0acc1588ea51dc63ba44a08e9e878f422c806902d078e42f2347cde51fc23a5caf88e2d272e1a2c0c4874d0c371dfc1a943c781fa43121c6cbc70ac232441c6879f0f361e0c4098353078e3e4caed8f8a8adb24e47ad41719bca3a5caf8856d02e10a7e30d829f0ca1186e158861a853f0a7c1098fb28ca33a541098e7c8c370a642e6c2131d2115268e282a2896732fcab140e781ce008a22ac6c90d9e1b44486422d92b20a22073c0e7078a4a0a073c3f101ce08b4227c30d004508b6011823f01ce098461e844f25620184172822d0ae2515c51d8ae711a508b611f80e704c230f4227822d1966317a116c23f04c230f422792b101422ac45f189510459113e25387b919aa052c32c8b9928f90fc6941802281cf008c073928287d3119486742cf912e4eca116c9870545039e011822d01ce0c4c1478c5e845b039c130822d249601641f0422d81ce098461e831304c20dc4003823f04820f841f482cf02f206940ce81c5045a0ecc24d89090ca20052116c28f07e226841168b2c87e31b146f28e890d1e3e521f4c007047e12cc5cc93b3058a15c430793b9281e0ecc00a42cf87c208fc12082cf06cf0eb45f142cf851e2a0416789a1165a0fc4116c2bb0ae21a8c6f293b1045a403c2d190be859f262c3628de50b9a38da073c25906e609841b8835d00c2001c17283dd094e0c4c61e84ef051e0d9c16781130a9a) (ReplayFast.packedGroup 6 0x29c2e58241000e2cc2471c24100460c541f288e312860052598c6a10d3635ec2b995fd07a6250c24888e306292b168bb841d0bda0f024e5cb3108e6119477549c59396109c4e2496d8b9623ac471896c890b192409f91fb09090616562818494a32cc4888846d1ddd275652b89d50d622942598cef3222a119c88f4b2d89c630ba594cefb225611b48914b0b9c0e087c7c54915800e24649d8891517c52c1e2b185610abe3dd257dc743084104ce0998b1495d3192c09e918295c70d7c1424ae190ee06721d2c743074a10724acc1c122fd21fe003942107490e0643f8380922f09dc48b83308c0f28ec303429b92b20f4414d4aa7954e06924ceced307aa36024c9cb1f0c560d9a4c1c1c10a5d06b64cc899d130606b44c943bd877a0c4a56fd3e519692b3e02d80da958b061c0c48e2491b710842f488da958704a4278854a8bf717ec526439d873a0ac414c8eaa933716444cd481b90362c52522c1ed0c99287650e8a4483572c4c58e899503562c02557c315129a0b8a556c1a3243e2d4a51bc523146d2a9e098810103452a96019803d1ae9027e147809e954729dc58348cf919e1ffa3b3c45d0ece0b1231ac54b0c692a3e58e899516020a8458d4a7b815e02dc0144a5d8d3a2ab43204a4d838e07040ce498d97321dec200475b85aa0b5c19581cb03a50c0e181875b16e60c641a183028f870acc31ec21f19bd0e4631e87c3053a05c410c8f0485370f5c6f8420f85363a12012c391131a083c0124a479bb2087c7ad4391841e0e444c64a4595460d045384a3f88260f8a50ec34b067e2e4a4b7c02112dd1d0e0698742940f2c0453f833f16e927c685b913d17c9256686683d51c1d12ce05091bd096524766fc8736917b007445e8a9b075e106c21080d307e90076361801c8dbb041c43c45db98620e362c88c32818f031c59b85db15890db6360836c81cf2a041c68de50db9029e07380a707ce2e9a053c0a72802029c351891d12b20c5c4cfc835095925de130831692b31a74351857128ae001c31b8015095a14bc41a81bf27120c5248ec0a70d3a1a5c35180e7000e09041f18943002a18dc18b891d075a20d425349438b061acc0d99410923b0d7412c8aac876f0edc32a48918bc2099a43fcbdf0566527231ecdad0f861ee230ec12f009912ce259956081933c1410c8d8e814f032405383128bf3096418b454b832e06440e940c9974e03244ac436796162cc435889f8840f003c44840c9989a039c11f8207014e0f8c18b826106e20f141208367094203240a08851083f0a8c38940c98a2e444c6d68361025e0644944850f19620f0c20287cb005a1ee410980c886cf039c88983e306ce129a1dec4a71476214459f436b84220c6c7818dbc8423370c7da82111e6909f61098dae814f029c5d3427399da09cc1d140a781ce029c1f3427391f610320f9cf6b1fb608446f340c99b7636bc6018d8a805b32bc781802d01be10ecaf593ea814f07cc25080a7189a2464064825901ce0f8c186837106ba081c11f827d0d96107c20c83b111e636b4a8282b9077a0cc40c8827284fb03241b9835d19620c3448c865b110a17541b88207047e090436b827d09ea14c490782b90e1109f610380c9061a039c11f8501173236b4139c2730b2228c454f8b5d2a4630e2139cb9115420d0c61d40a7989a08fc00380c906ba039c1f18373040e1a6c359801504fa07cc27984a1061a1364139859118462d745c780a7185509ce5c88c25185a029c5af41fd933e268c4dd80a7137107ce064825901ce0f8c1e2837306ba081c253848d090e0eb41d988850be621fc36b80c904c20dc4147820701ce08fc1208943143a0ae46268be303e503264bb891d0192081c073800704820b940fe836b196218f4133836304e614945ee8de32ba251c42a5926512fd09ce26c8273216e444a1b5c5f903fb2474064820709b2039c11f85b905ca18742808b9903fa57445478bab17f20dac5c1491d923a099c064823f05ca036429b408b952e2b544db8c1516ae304caaf80c1011524760738007048218f410380e7000e090418a89d70a0632c41f184a10a4a24724ebc3610ba6328a4e7c0070c7b07ac31e80f49393037c6ca49879bfe08447f44499867a1262064c0c912ed152e0cb81911096074a064c0c9040e039c11f8241139e27242a589870951152e4e482c5009a27c416a82d7095a12a429285230a96127cae68cb113ad27c6167950493af0c54254836104f20b5416b8b3f110a535c25f84bd03a61b5c06894fa939f0324103861d09f212b24e4c2b90d6f1adc18a40c98192256607383e68193039c10380c912b20b144e4845d0281272607383e3130f121c0a04959800e08fc1208197032204a418a83611096074c0a589d7094e23ec2a58cec909718f42fd82668bf3081c27b86a10d3613e42e585d3094e212c1628315000e246c3e488e30bf1212e15c836883e7319c4258aaf205a422c8628acf0ac63cba064c2070c3a039c18a836112b20b1413d827904820134064826701a2140c250852511e65412064c007048203240f9850292b30c5410380e7057218d44ac826707c608fc28184a1196203641e14959840e039c1208503094214941f1891d2a964e2230ec2070ba6172c34d86a112b2099c0038315123623ac2a8827b11c6241430e8a3b081a07142538cf128b6))) (q (q (ReplayFast.packedGroup 6 0xad473d4275805a08ac120826703da2422115c02d04562cd41f486f306ba09040d280a72bfa13e40f69377079608fc97e82590ba6172c003831311d60b8c66e81ad835a31e2115c02d251200b462082fb04563104547422b811608ac0168c41260a29cc0b98be31fea51eca2c8a6f1662176a115c02d045613e457f422b800e00b41158cb3163e31042e985cb0482069464c82fb0cbe1a841e284a71b2211540a28548845700b4003847f228209040d68a7283ab1b0422a41ad8ba6172c0d28c9907961a8425395cd08aa56920c4c039267105ce4288bcf05520ab47ad408b805a3104133402d805a1b4c11f8241064606b49b38cb3011624640c480a7166a0dcc2b982a30baa56640b98b7083130c0419b8a0b143a2e6427f913b1032062454e408b864600b40d68cb3047e1b4c37985cb0ba6022c1ba836d228206f40df869b244236440038c3d0d5e0a120d6c323047e1b4c01681ad0ae6075448c85d52b3209d459a837302e62dc41518b1f105208aa13ac1ad06461b4c12c802d0b7235ec13a88af0cbe2c7a13ac3df2bae22bc3f28b1b12e60faa0eac1ad0ae60c8c369825906ba00b42dc86f30b96022c1ba81d5037e49ec00383eb059e29cc58f8b1b04ea0c2c33d43eb87be575c45787e50cf622f20d6c1ad014e0c8c9388d90835b0fac0538323047e1b4c12c802d078a16e40d68b9909fe22bc48e41ad81422c6c48681e703590fae05383230da6096401685b906ea07541f580a1121922f63f288bd148124361e28b1b0cf61f942a4467b93ea29dc4f143eb825e0c8e369835d005a19ec053808b061a0dcc2b98cb112321754442865b06462f8c1d68914864719ec05383eb005a19ec04589190da60c340538573166a0b1411f832316c523261f083e700b2492a45ec30b145d1d9613c827b0ec91b4e01689430da60b1c17d823f04ce2a3c06c847e914b2f8c8894851979e29e47a447658ba6154411f88928da7099c0168943247608fc06c8be3042914de487833488ff2f8c457429da08641fc14e9022883f0aac15282ad1da107f64d08e1c805b00b40fe86f92416029c59a85730baa11fc1898b57083d11fe37c835d2416029c2b985d5110a2464658830d1ab2196a0fec02d078a0fa40fe84a10a6e04bc17d86d307b211fc20588c48da70bec09783e9047e1b4c7a0903b1d621d9482446d3804a0e0c241821a83fb07f417d83e91f8107f60fe83e9058d0a5614a953c83fb48ec6bd83e6805b00b48fa81fc8d5f56cc48d41fd8a6e07f233dc2c7247636421ded07f20860ad475c41fd87d200b417d91a10e2500b62e98517078a12840fe83bd241620c417280a7166a096411f824107be1e841ec800f2b260fd438980a1005a26dc36989c0805b19ec2178c4d023e24dc357802d1ae91b4e314811f1d1e1abc768467b953e2b6460c8c2b184628c41ad80c1198117ae4cd8b1e877b07f41de83e90ba6172c00388eb047e55d413385510a5b14b417043bd825e0fa4250823f077a0bec2f582a310a2086c60c8c1b14522ecc54b8c130dc604fc9ec45eb85f612844b6447f8da6168a0fec47f03fa14de1f482c72bca010c6c8447f88fe07f409784a10a6d152675a90711e921d94827453793ee0fa411f826701b214dc2d185490435168e33d853688ff07f41dec3e906ef0f7c6c841fd83fa482a167c96506ee5254486408b8116029c16783d9047e0ef2167cb3501160b3c1348cb2859f029c16783eb87be444a167c1fd0116172c59a80a70ae60b945b6826904eb2c7c58d86e5133628f43f685910faa232459789f5291211fc0318c4a84d322941f594d31d1107f6189808b87d21bcc2e58b35014e15cc172830d04ea090411f82590f420b1400780110056011413482cf01aa1aa426c84f3080217ac8fa84a10c9e22f40918f0301be168c459831903fa022a091c045024636744c7c2131b6522f6022894b130e087c09145eb8ae61e84022911286db0db4379835d117a2f8a13ac3e9061a2cd405395fd058a09a488993670b224d9c6268c3116ba09d45184391872236b21f4c94307d2090411f80a70ae635ec0d284f90baa29342f58266930b26ac4c289a50676263a1f4c3e913274ae405342f193de2bbc5808ac105e22c721b3cb1f025e0e0c4c9836713aa13b41a48a151e0125b658a867b963e19ec58b43e987d20c5a33dc9ef0d622c02282c41b083a1b0c4c143e992da029c282823f0ae617541f4867b06290fa61ef83e8841308247ab496d96ca31e2471cc39085e3042427c84f177514164a186f1047e141400e82670ef3260c12b4505814e15cc93d877907b214123bcc9430de21a6c053857324f6001c4714505800e029c2b9896d04cd0c8e28291c109fe24642d383230ef1250e053894325712dce7668f61056e42ca5b2c44f0629250e4a186fb047e029c2b982e52b32175448c8b3516ca05cc5b882a3151d2dc65ab828696cb250c37d80a70ae6175459a82c516ae0c525b1cb63173225a488b4b63a7ba0a320b9c5a706be45f40b98b5786c20b5c44249439286099a598cb31167756344d34b3186722e24506852b13452aee4e3950a93fb3e3488d8cad221d229676588a51ebd250e18b8943000e08fc59a85cb014e15cc598801d048a03644fe8be315752cd66bd80a692870c5c0538d7b000e15cc4a18b3187b225b64b683149287) (ReplayFast.packedGroup 6 0x297c52b8a5914aa1b6c3158649035d0926233905084230f6420e41b38cce19945c541ab8c8a24420d3c1e5253603820bec32f0ef6226a047c23b16a6023c4724135957a2bca084cb1b162a139c59040a994d223c200ac0a9021206ac1318373014e05f4939857306ba090400387a1280201143518697034a50bc09a86370366005209ad4010d46515c32081a70c1e36844b48135038a51ba0bec17d035702a40848181804631e2084c0a90212098c05383d907be06041b8837304c65004351852f014e15cca2b8007094e28ec1898637002a0edc4524181821205f6131801c821302a40038109062e0c541b0824911210426054800707d217fc2e785c90bfa06ac18a836111d604246bd83d90f7d042600380a907d2173c2e4831511d60d840d585fd0ba217fc0118241021205f415c827b034a124441e89010ece223a0bec3150302108a084c0a907d2097401183e3000e17f42e785ff0b920c5448d88eb06c206ac2e882e5048208fc12b84a10a4a1d9c08482b904f614c40a0883c82130d84003891b07c6095c25083a111d60b2414782c505c6044c09b81c5065e08445e981290c9e36b4889922d0dbe0b7c4c2810906b60304624806326be293c0be8a988423001c1f182570a2e2c1c2fa83c504e628dc2608405075e01ec206867502f2180c3278dad22260624345821106d609c43b6876b0f7a1d342209397139106260c48ab484af129c27d83b30cc106ae18b80a8819f2a3416340a9819e15c4054823f000e06ac6bd87a105820044308942d0ba2172c34b82e904ce17842a88257051a071c9b142e9950e0dd45f7828c8357033c2b881ab0bfe17442fe82dd97ee259a0d5c0cf0ae202a411f800728021a8c2e5869d0c6e06ac90582670aa21de20d5c571280218dc00384910d3a1a5c0d584a719c606ce35983d28357001c24881d5076607c40d9826707c62a1c6208c3d247625c2091d25116cd033e05482c70586040c147823f078a001c6bd801d0b9e172413185fd1b2223241ee84ef00862bec62183ff106e06ac2f540a986ce02a42b88123136232dc06783751882482c0de8641034e183c30882dd026a0ba44b4907a86cf02a41b3835d04b2098c9058cb706ea06fc2b88641034e2974253860f2b490d9e0548123019f0bec05480cf0cf615c4120823f136219040d286112436579c80e40cf819e02a2091c5d105d5033e58f82eb0ba215b2054c1230ba2098c05482fb0f9641fa054c12304c60bec33d82ad0ba2033c25080a9266a0d9c10d40a9824608fc12082630bfa17fc17d867b019e174429280a90a022e64012821b8f964122054c35909420ab4526945101520ddc10d8b14819f048c2e480070b9e17fc12082630bfa0bec33d82ad163e17442dc84a718d60754580826b06de1e3c3f880cf034a175428e8a5b2089033e26c88670a3a033a33dd2b11b2117ee58e8995085e2c4a1dbc3b718ba260c253434386862e222f5c8370115115622a89811672138459945d5825e0ab440d45ab9c16087c7c740cf933227cc0ef8b39160a2be4067882a8b534db415645a7a79e21fa2d1c0070bf5125e08084968aff024c64b416382d6058a2a4c3090d6114b606b931c876f17b41db44f986ba2a6a26ec00d169511fe0e288de88c31dcc3a042cb8ae20b2a20ac6d10829115626e8b26883f2f4c55543eb87622bea1b6c6e519750cf6185882e8647087c6b64301a38646d455a4185830a32a2115c1a102ca05ac23041ada2864162045cf491bca413a016c3472091008614482870216488200ec241003a2cd40168123034a0fa40f6835d014e0c3400382c512de246427c86f32bfa09640d68730803b0904045822b005a048c16181ef0042482c11f826706c60c042e9857f0de213e400e887886030b1c0948919169e271c365889284570904016808b024608ac1634275a28e454449681a2845704a49058007047e212c133822b04e617c412b422b97a64b6a0d5cb971bca3ee47ff904d1282412a045c02d045631040d581231af604a414783c5000e08fc97e82c301161d9441b93b313162f8c62987fe8117022c115c1ab024600b46bd8129000e246411594270d821afc11f8241138e2d3c13a8bd305c109d60f6835d0b52453c44383e7102e129a115c9190356048c0168d7b078a08fc120822b04ce45448a3827525b62d3a13ac2c3051e09dc241883713162f8c467422b847e24640919403035600b46bd8127025213ec5cc8b4f04ce0344387854b1e320f9a0d5c2c7024700b411581ab014e15cc2ea85ab0b4e271c1f481ed06ba2cd448c82750df222145b8824106261e8432c82a326ee011491585eb2226193c06f812284eb00b411581ab07d207b459a8241121106ae389802d045624640d59141237a519411f89c70d921b2c296822b123206ac8a091bd005a08fc4e386bf144506ae156822b123200b411f8241149a0f2c0d5825905f609d40f7845324924ddc1fa845f22f2168c25092d9093509d611581ab04b20bec0168241055a2c7c1568cb3034a136413a83010b222cda180c591178909d60d2945309f506ae0168241149a0ab411589190b7209d40f7920b08a64924932937707ea117c17d8b15043615ccacc917703560b3e5908b01067a2bda063c0c7157e2a8c58242ad855a107c16788bf1cf90b3e15482a71d1d0ab64628bd71ea6)) (q (ReplayFast.packedGroup 6 0x5e40038129024e066c0cb855903860f741e2828f05e2074406e806b00f200a4ae2808b00f6195424886b50c6e18c20e8cbe303a10bc63a192aa83a3344c38741c39132058c25684a7078a0f8c1da83ad00522f8c03d85af209e394c2b0818882c70f9c54989f1290241b2063c5af15a502c60e181d10ba2024c0538c410b964a24a368077048203b40f5816307ea02c421288b922ee01d45028ac500f2010c26c8a6303e227dc156893c8163070c0e8946d00ee058c1fa823f25fa096c1208ad10ba2024c0538c410b96174c2dc80072512031c0218075083e015c02c82f101621024252864313fe1dda178c28522720bc2063c1d10ba2024c0538c410b9616e4944924d14c6235425682fb018d074600a80b503a2080617e81eb00da01ac32641d1802a02d40f585d10126029c2e580070386010c035823f01da281432292fd14c61a840e880790586275c1ac86dc83a30d6457041c38ba2024c0538d908127024c6bd81c2818f29cc06341c381264ae400a80b52bfa0bf2049c093038615d42f341c383a2024c2ba8007034a29343d08243001e004402294330402070c305830e86fb1024253430f85fa0f2c64c9289094e2bc424f86851149070e04981d10386069434f82430aea1e84007830f000e293466c9433040232640088af1008a003434c83cb25120f9435983c305fa124424d82370d0a212c889430f8c2221ac9b482532a8908062ba917722f2155caa2861126d107469398092828b0c3c6c840938d5a024c93d853f009605141219585103608040e681d105da4da408185d510510806ac286ad028a090ca1991771036024c0258191032e4a24100835d04c2221c4524201ab0a1ab40a28243286645dc40d809324f615040258191032e08041be80f50f8e06a21bec0072832099c42d81d3260a08c40988507169d08060cb9289004603d445240938d5a05141219433107a56149448a4d012608041569177103602845f1802305f90abe18b88168403561441e81450486024c52686ad28664a248bb881b04022f8c21582fd00460b1a049c6f303da0964049819c840305148e7883d0402090c1e59585149a1ab4a199177055e0df43e3911286fb0f2c340817913fa1f9424e8906855f1a040bc87d707b2197c4fe95cd058a51ba100d1cf040257341628b1e84030ebc0a2868102f20abc3e38200855f1a040bc89fc8403291c58582af043e36046b68e0f104638320a2c6ad107a473cac292890336179c963855b0a7e47444ab814507b21f1c20d8201094d0abe7c98d9b055e3a12100c0b517c60284003847d0e7a127cae682c5163e2c742248f831f22366c49d8f791e6e161c1be859f07560804a05444990a237f46c08dc51c1e38342c3803b0891214601892dd0dfe00c42c383ab21d643a487084492065051641e8957239e179c29f91d10d5a4654963819b016a561400392890d0205e4428873d23be05145f18db090a311644fe8be308360f6c63c484b97c60eb465a426b84d60dba422c8db23b120fe11e88a6907b1b04631482f862e52ac18a482984a220a2415d4190e1d20a61768ab704cd070e0e481c28bcf02dc3d0432184c60994944881b0daa179cae085e509b220a4121822505f61ddc42a8bf10dce0c1c4de832119d520a613281998332064c3c88d9090371bbc300481785f6129c7e0477d872e0e6429e8a1e8cc30d4c01d877d23391216371848485df19840e94275800e09d2148c2ef25ea0a423ffc6c3284d1d6e094804c845b1d6c11647fd8bee0f442df47f586fe20fa3f2c3d3072d12e681e9041208a12e481d46658fca19923eec26500ed1f563f781b525291f4e0da91588ccb12841d68ce112b210820d8c6490cca111c9c187d30faa1f743fe81b124f91f961d687bf8d861b3c25094868f7b04746f2477b83c6320c0aa46b59bca393482b86b520991de613085ae8ee720dc63d82fa8edf41546f28f4e8edb323c4b1476b84c2008a0f4c1e92c062ee20f4c1e916d518c67a88e2b1ea63d0c7a38f410072167c31880a28ecf455483d476597ca26b42178bda8643478c190474580aa036a26ac1bd09a91d062bd95388cff123c25542f184ca0bc2063c265018e19fc4f981e116091c4e0f581a3024e04a42ea46df92460b8a369c7f50d5d1ac63588f89056a3a0a358c2b305623ba217ec1eb05f91abe1df84a107851a762b980a68d3724ec3a245818b0244b234bc3d714f90f3e70783cf21d51a2e4e58a508cff078c0f489ea8cf7302c6b48ad68ceb129caad84ac8cc3122c47945eb8c2a19fc36b45e3943a1dba11cc239048517869b48c008bab2e942a54571838e55c4aca456d8bee3e7a2b5c6730abf1bc435344cd8d660f02196c8331b41072e4b485aa812b025426681ca8127024c0e585b3065914de2b590de8a27001c29b44d7a0aa150c75d44cd899a1002268c53d0a2511062ba94568813075424f40218c2200821fed51312f10fa6363933682e305c414c82b31b950ede590890b16350a4e14988448767130c1fe43af8ac6157c2ae8fa6841f0e7479b820f1eb50b7e13582de86c309ac1b081df135104460e681110e850dde26b8b9519c90dae8e382d70f590d9e44088b086c309ac16f8a18865f269c92889bc85d3178c48042df83ce23e2164cae3114509ce26984d084e32c8c498899684af10246ce41af963e) (q (ReplayFast.packedGroup 6 0xd7407980ed10ed002630a822c80071de4029806d00061f8c00440038ef203bc19b80030ef203741e2807d1e8600e42b0838f0f3e1c5411f807fa7d63c7203ec21300d901ee82983dd209501b602980030ef203bc06e83c51c7e3eec3f1823f00d5014e00180a30ef203bc06e80531c7e3c1c7d8823f1f6e3ea414c808114c101ae7838fa90102158c10240538ef203bc19b80a30ef201ec001823f0ef2014c1098f1c80a7282c040805306f61de406e83c5063601f4035896100724cfc29988b280d701b407780030146001c2b98bd90ef201ac030800704ca096c130817d00fe029456489e5158e07840ad8758814b08342c88b4280ff2b341068b4080fb020401a80f90306149c9f9400380060f7c3bc8fc080f7084c798400984263d12001c77901de0cdc3bc80a301e603b4035806d01ba0f1403e820300fe000c03d8083005205cc2b0838f0f3e1c54052822910b6002489f8183036d002607980ed00fa080c03f807b0052020c114886110b6000c0048561071e1e6440587950f82037416481dd1e923d440e18f4b25ae251c202845083bb03742b0838f0f3e1c540528799101637943ec81dd0b810b267de82131e8d08a69f38d1083bb0d2c80e41738ef2258203fc0dd0642258203ec0dd00fa0c848279057203e3ffc42b880722de2c2481d407d8452099406e800300f6020c03f807d0102340c8018fa91a0205cc7ff90070ac215f41c786270bee1ff43cb8723128e16642ce859b000e1c040ee8405080600a42cb81d326aa1b9409b84f116d247e2102d33f12c1028e07980ed01ba03bc3bc80a30fc601b40358359040a041c01483dd00f60f1419b8961061e3d32051c2c90ef201ac03683c506721ddc07680f301de03741028359066e041c014807b012e1f64178803701461c544088213235e3ef219cc23f05931de4035806d078a0b241cf896101da03cc07780dd06b2041c1028029066e01ec190c0390ac24cf2187c039267622da179c5f70fb106de0db8eb485e33d447158f451e8e17dc21e42c981de090a13fc35704fd0a7636082d705910a461ab84e304ff19ac28487e084031bac1aa82f30c96212435d4199840206642d285592bcd0806503820114e20ce4529420186760d1457b41d181362f820ccc1992ace29fa0ccc3490c1905ce7918199043a05ca0ccc21f1b7d05ce3b5900082c715cc9ce40f5802a01da066c3f10ed60052063c5a10b3e4042000c1d101621f640e8800101262582000c1d1018e31040588681000202d4066832104ce08f498280f50bee3d2401f91630b42400a07ac5c1163a2eec5c7880f06721e7445b8f40819b02dc05a81d101260f144aa92e32a8d0006058824303a202c42b0817325121a040bc81630b86201c40786ff22ea1e74a0280cd01ea358c72987fd000245b4727840507ba2e8440d8424819b05cc06681d101621584340827f286616d404b95c1228e06940cc85110801058e0e880b10ac205cc06680c70d0216642cf816304fe50ccae09147034a081c10081990a2109fe728906307a217dc5a38ab48403100483441638b3e16640b980cd03a2031c058868109b257048a381a5040e0664288840120ca418c2318162833311143078199274a32aa0ccc27f273241920b9c1d11f81058e2b383d10bee2aca066c0b10d5a07440638093019a41f4ae4907f0126414c0b18e5503360ef465c8eb882c71a040bc80f520ce50cc148900481eb020c8c092f525c9033694484ad02e602d41008173016a02c48e79289107a129c06381eb03320a740b186c70d5a064407a81d305e203348e2923f26d21452178c4a7095a127c1ee8d9081eb07ac05a81cd05e203d20b9c29d251202c441e84a7095a058c37786c703a2031c62080930d0205cc18743af9736409475f430f87c60bc424f91c522822c7c659895127462ae2178c007038a06fc0e6873d15c105ce1e283ad07ba121c0b9429da5122e720b9cbe320d6413c6e890710c0a00cc234862d02e625420b1c0b10d5a13640e880c718824a2435386730cda058c49e8b9d053a46f41de4199840e49220b1c0b103a2031c62092890d4e19cc35684d90b5224f2063c0c70582058c04982f101362bf40cc42f185e2058c94480b1061e31041d784ad078a0a3c049824328661ad40454199816a06621d7c4a703e220da187c163018e0bc404984f72b9a0a3c62081790b5e1e2475c904320a641ccab7881f01f6462a178c16309ee573406380b1051e024c944817903a22bac73d8f431e96070c07d8cdb078a12b47a64239800e1cf41e541d1988216ba0e1ce7b1e8611ac7a541638162570440d80c7034a02c446e924d2b82310441f40c78162001c09380c707d2058c0578195031e15346c841638162031c35686390c6e049c094816304ca154c5d341638162090cae092f71882001c0b18267046208cc01484910b0a01646c841638162570440d40c78252031c2a79525032e06440cd8127016231040498007251215640b184ad094e070c1f183b503a1070e00382390a9a1b445e04163800e058c0e183e100b2074611c80288387338c0e141639132058a0e1c00705e1031e0cb81910336049c0948c410126001c94481790ab2070c0e880c719c60bc6a36854c818f024c62081d1078a0a3c06341d1816207440cd94330485074604980b118824a2425385af095a) (ReplayFast.packedGroup 6 0x1f6011825917ee022c365802306e201f442e84ef00ee005406d81d306260b541998a84811701dc00a824317ee008c1b8807d110e0dcc02984ef00ee0f7c0ab8c3d030a002400a83730c02022c189418584a254ba045cbf71476313424a9505030a4c54199808a830b3134a82869905d501f65fb802306e20dcc029807707be00541e281c7030a128414f80090c020a6c03e8c4d1c8624ac10783ec853f008c1b881c5038e01dc18982cd04a6137203ecbf700ee0f7c00a8053030a008c1b8837302ae0ecc25081c707ba0f14004860105363134a8282eb25123c5c49284b100fa0a7c6f242cd802a090a0c2c02300ee055c1898185094e13f425f8cd4830b05ac1ee84a70f9228ea0abc061106a06941cd818513122a8454a8bc31539014e011815700a64ac20abcbf70086008c1b8800702ae2b44a36854d092e267a0abcbf70572008c15f828f008651641e283df000601a400a81c7092e20d4253923b0bd24aac1cd8e430e1a055c166439b84c62f8a166cfcd1c861c3416688ad0d363e4a095c12b24e2000c568429b97ee23d20fec88f26ae0a6c0fe83d707aa232c38542ef97ee0bba0c8cbf7111a08ea06bcbf727de036c43d409997ee174413280150b9e001c12085fd0bfe149c2998099034a293406b89290bba064413787c5084228443594191949a0f2c1cb81ef009a1934298858300bd035e2998564813314cc29385ff0bfa090411f85d104ca00542e785c904c6035c5fb839b000e10c413788fb266a489c1fd819109520264561855288632fdc00387c50842364418b831505721d6c4758709124e28ec436805d07f210c206bc265002a14cc29380070a5209bc06b80d3152215922b3c2fb1f8114a65fb81c1048223ec2ff917f04ca00542e7839b0a6617f400382630aca1d6c09388830e8614a418a8d908acb098c2a9c3171b2114ce13280f48a53099403b8529167e12a2294cd910572181a293c265002a01dc889451584ca00542e78396884b018c509426f84de1092284c4ef26f113c600a899289bb525cad344cb99661cda25bc371062d076e0ed8a12896718dc31c849084370bec175821a884f10d421389b4896305e42588a29023e27ba258c11702322c521a8c2b100760d4224ec3c50ee9082e14c820a863f409c84e908b1eb60c7c84b44938ace1d5c3c943eb87d600521e8c3d1187e10d45f543d1885e10a45fa43378be2099a179c9cd04850b2697c83e280ff124ca1d406b8b420d7a01cc0ef01ba25843bb833700720f44af1879f0e2a0b2411f806b042601fa164c3d10ac200e406e87d905e6251c39184050a2e0b2224dc743083901a60118371110d019eaa9806700d225ea23fc4bb02fd11a62cf808323fa4bd434844678bee57b4667445183da0672224cb2908e6119c893443d83b6280a20fc6890aca18ca201cc29137d0fd6001806e87d709940534297933a0f5c14b422d845a3a140178d9a87d3204c426435d918e1e84007801114350246048874307fd0d662299310839307241ae4349802e0d6200dc01b06910cae366832a86731bc419c429d8d9e0a721b0c3890ed90b7e1b0851705bd0f3e085857e877b173c34e43b590b236b21d2c007123d0e7e02083a486c70a3c259435f8ace16fa1aec1bd09950d6600d84dc8697128423f4349801a0faa19dd17d13190cae30c832a859f0d9c16741b9896e06e49c143398ce21a92190c7d525950c7634b83ce861f11946c143019d6e0c0474784671f350c0623284731d0d0bc62e88301014e4cbc178801501620984001880d047e4884181c1991b590c06178801504c216bc11f82410162000c4069221033225f2178c5d1174d0b26132800308490a5e1e88d7c845b00c401d8d808453261453a84330605081614b852884071bd449041eb89621da20eece8f04263a7a0dbc263004506b614783168347562c9e8805500ae235a0cfc1c70382067a0cbc197035a420a0cbc19720ea11a482a4197a2861194828417d83361ab20b9d23b00f701ec077817280f701ec03b8015048606540c787910d8e1b54300941880f708fc11e807a8117096411d407b82e613bc0cb8001048601ec975825902f901ee1218001032e49cc021817300de01642778077228e022c8fb825d0b8a502411d8aad0ee601ec5d6408b8486065c939804302e601bc02c8077078a45441338ff5045e386c16d8837034623ec5f191390115068e0cb927322a205cc1218267045e386c16d8837008601bc02c8ff50b8a00049cc8077078a30f499884b9051e210c179808a82e7065c8a892730086099400181eb02e601d490f80591c360b6c13088372a8e2f94179877682e7065c8a881eb243e386c16d81a3039249cc130883702e5065e0038191032e06dc415800315a251b41ac854c836f099403b84ef0e1e0d8c1af80150002090c0bed409047505ce0b99289266a50020b9c17d02e645440218ad100ea01dc434816b273204c43b38a1682fb12b40b9c003002901ee00183dd07be07bc0ca92b1051e01ec23e84a682b7311c82490450d0e411a03dc3c502b601ec7a18fb91c9a470c3d3919882b715846f28f451e0e0c0471540f398d6098c2b740ed88320f82052c95f12c1028e00381070516002444f92d281032b646068b5d041a088c3a9928080fb3a0c7408e8d063a3882036c7e71e11000e3b5800280a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6550807d1532039478b82651312276c03181df256e1cbc3c58a03026903962658aa080fb01f40728a8a826b098c53f40e58b2a2a8203ecaa10a36262403e8a9d01ca29fc4ed83090eba0a84928842d153e2a541d68945026a0fcc5324135875a179432c8b3f12d204d426386ef02ad0fce28d898900fa2a740728a7f1542276ca30878b105a0c24928813d0a1653542398a9687570c2c3258b7f027a08345a240e584c6276c54f807d153a146c4c48255154101f66ac851b1312199454a80c314fe2a844ed83090dce03940d3809b00fa50e41b787870ec2097452587850403089416640e58a36276c031898880fb29fc28d943915421b9c4ed830906de1e3440a878f0f6626243328a95018611f444e88a1153e01f428885d9294a103c20880e50b3e161c2c583a10756020ca5787a50f4629943d787f907e6080228dc2651e2d14464c48a9f0dd62a5403e886489970c2c4ed44b7802a0e5a23fd3532569119610b8f1a88b3015402b85ca84af47a426941eb900636b41c98da1188a1f0c35881eb04ad0efe74484751f41091e1df952d0292091a224c74d0a721c12218c0312b95095621b86e500c60c2c3e992ca82cb045c1a28650826312342d440db800210c431c8131062e1844143828b02ca006400f80112346144470d928903da1bcc8eb81a10b4a0b5c034869902ae095422c80da8263000422491530ce64bf421886392512184425b82d505ae218c11e825110e61a7c27b815722a6040c99881312a5e116620c87c918f111260b492fd000220bc11e888a8863184432082bb0001107e003851a84bf091412f8550844f19d421f41b1844e06c2100c2270401100e11391f883f3089c0fc41bb844e06ea1e8cfa308e23a321e7c6370c72155a1d4c2eb071b4a24256400980120a8a123c5b1279d089e1138213048d0db607785a686c312fc17742f7802a08dc12142f585ea0c2c17b42f585ea28ca1adc8630b490c969ff8458861f378c00590e4824300ec090919c81cb0794072420984b62b5208fc3c507a22712084d21303ba0c3c6c240f58862127a040c449165207742328ef48073014c07a8779007101c63bb821d042e3c42036c1c50a51014e3b5802306e201b429381c7047a01c4186807707be005457583c5051e014c1b280811bca57c4724803b233a1d343bf895b02120d340bc850882130a3c575803b233a1d2c405874d10261d3c39383190636042415d93b30bfe3a5ca828603083e209c8c990d28213084c7da40818ed6008c1b8806d0a4e0104037823d00e20c3412c826300ee0f742778c3d00a60dcc040831926f2064c2f488350a5a17245f1828d1f9a3c9418d8f36810301b43b5802306e2149c1318081172216445c7408182d21422036c76b00ee0f7c00a80710486008c186825904c62bac1ee83c509de30f4029837306e20b94030806d042604241b0838f0f2a1e7c37f8715023e0ea48e1840508fa1d142e480812a32154c1048f172abe100c2c8842f15b61c5c5af4209a4ca322cad385470b6604ce32d8156823f08247178e8103064eec78b8f7724ca4f92084ce43124a3dcc78b85f708a249942b8808080db0a3c036845124ca0f3c6458571058a50249448be31c863794788406d821237940368f168213249478b407d93122a542178a9e80e3008c130805300460dcc172807709de0f141ee83df002a01f48f78071106a0d6c0d2832505d604cc41a811f0212132a08fc11f0f9607721adc02300ee01f41ee8c3d06e2001c293839f0a5a17a42844325a5ee570420d84f90b3502ee2f4845080e3008c1b8807707ba01f419283df002a0dcc8f78ff500a60b9403085ad033a090c18985bf06da129c038838d083a25d465a80bb08ba31fc34a85911e2e28cc58f89df185a309456d81d702c204fc1ad935e80e3129c1728071071b11fc0bf94e32a0901c67fa841d12ea32d405d8c2314622a7c56c845d18fe04fc1ad807118550db626c807700c219940a5808b01760e345188c37186252ec1b6438d871a1ce437488b5197625ea2dfc02306e601dc00a807d23de31322d6c02306e201dc1ee807d064a00547fa81c7083a10842d685bf1916090a2dfc07d00ee0f740e3841d0046108436784ef098607141b88325002a30f40bb831311520b8a192c0410c1901f6011837100fa010429381c5038e181c03e8325004620d41b88527038e01dc1ee8373062616fc253432580460dc403e8527008201bc03b84ef000e1b3c3078835064a51a418943258d9e01041928bc1094d183e03e804100460dc4306c527038e0714303c5b10b9d01a65fb806881472fdc05145ff97ee18ba2f8cbf712d5068e5fb81a28bd72fdc38944cd97ee1332004cbf7001117765fb894e8bab2fdc2f5408f97ee023a2e7cbf716c1172e5fb86348b932fdc39845c397ee28da2dfcbf71595152e5fb854a8b6b2fdc36e45b197ee235a2d4cbf7150516965fb8a488b3b2fdc387459b97ee2822083cbf7020d16165fb88f28aff2fdc2d8456f97ee2bb22a9cbf7119915365fb89288a672fdc476453197ee22ea287cbf70a1d14a65fb88868a4f2fdc3c844dd97ee1aca24acbf70ec510c65fb888287f72fdc43d43ed97ee21d21eacbf710e10ece5fb886e87372fdc9a5429f97ee218214dcbf710bd074e5fb885c830b2fdc42d415797ee1b5a045cbf703a5) (ReplayFast.packedGroup 6 0x246050868b162901e689b8541064a117c2459421021a14c2028c025258e0124005915f226e4cbc8ca853f0a8a474402884fd01fe140425085250a46024403c80b92842173c2b580870936255c050812d163e01f458b8b1516262c7458c8af70bb21b8c148407980f225dc10a407981d6012403c883d0abe0b14339810e8123009402884fd0a461494280804901fe44dc8ca932f22be002c29f91d10092255cac2855f083619cc04880b90b9e021c09680090bf502462af8673107a56140758091058a043e09685b50766017c1fe409192ee3642004c28f00120ab2028c025012201440cd8025226e14fc8e8855b232a4cbc024915f258e0f14005851709420d6494480ab010a00ec0178d971b4645946cc40ab83ba194408786890bee02ac741821f1afd02ae2cf8c1d185e309c2dd8447100e08f4055410f9d1a087c6c34085a3a2021464e80fb818e17dc07d810f0222087c7c441118b3e101c7c082b116a1043e70284071bf503ee2fb84390f6a1edc37f880901f6334c95a8e0481f74ad487140c7a13642546f084070bee343c665408582f24744042823d018e03ec14787ca81f727a48c987210e4a45d43a6919d11820e2a063cddf056a464c39086ff018e3e1c6d18ccb1efd031e15a91930e4a1d343ef4085810a031c7cc90a901f61e9c3ef40c7983a1a246ed821f1eb9021611e8085220243b47098387203102160558801100e031c2fb80850af646ec2cb40fba20243b46658e128157031c042837b0af602ac9ed87f703f63c9a055c6230c4230ea042cdf5043e3dea028c19b02f2009489b853f23a2156c8ca932f0092457c963800b045a028411e809309f60d6404281fb233a1d243a7874d0e4e204c0558051219603ec2368b0a81f73bac7518edd0af61fd2055c0a1045a02ac0ee86511dd63bc4302884c8157049407d8b0a810b02847c98e851f223d6c5078f8a80a3077470790eb222a01440424091812613ea042c37f01f611b438390fd010a405a012c025016a02ac01284f709ea066c89b85450092457c26c800b047a2e640489113021e36b46c882e50201043e5f1841b09361b2c29d810f05460b14659410184c625140918bf081ef0dcc37d4091809202ac0808087004a08f45cc84f7032613d40cd8179226e151429f855b232a4cbc8af800b07fe02441ae8417022203dca12828681ef03dc147843f0d0a444c9b38ab110060e4c2d0811b028a270a08dc62503ba1ee4090811b0bee2d420a2cc39086e30d2090c1dd02421ee2080c0ab004a066c2d884f5020104b616382c5020e0b5414641018472129a012c0ab226e15148ca932f0092457c963823d01fe04049e780b9049650840b78087173204b42e782ef06960e141d3814d004a0b5416285e31b590096163920b004a086a096c5250a06561441e84f903ed040602480ab226e151429f800b02020714a1584bf098a0dda080c0ab232a14c402480ff047a44dc2a2915f01e203ac05682611732141c2ff82c5028903fe09684970e3203fc29840ab80920724055812d01fe040429894208157072493d85450a8214fc00592c71af601240b58195015602bc12d9233020a0bbc250874301224acc91488a484b705aca2782730d921afc365929d087d02ae0b580eb01e202ac177944f18b609ca0e4d2c7048208f45cc833704ca03ac07880b5015a096c13080070092002c89b915f0a7e1ab40e48349094e14bc35f86c3099e10841ff434991c20e6c38841c98a820bbc14f85850ff6126c250848929f61bec0e44337847a2e640038241258e01240058337190e0d249e780b9284205bc4f088e9010e4a4c30b922922be48ac17784a103ee2f8c1b883632bca0edc2d54349866e001c0248939015e237422984a708ae0d2401443378016023412585e911ba06840f692750a7e0ffc42291f7066d144684f91111f1e447c302851a87af2dcc1a8c2b105660772005c3d925720f641eb8351001614449928e128a23087c7cc400b87b2002a1ebc3d9090e1df21a8c3d9264a0f641cb853d073200341e0848700160f5c305911507b20f5c00583970a7a0e6400683c1090e42741ec83d7001649e41cb853d073200341e084871dd6182c1ec83d7258e002c93c83970a7a0e6400683c1090e3e2c89991ab0e9a1dfc3448511091a003c2ad87d71cd211a40c190f706a20d4c209831906ca14a488885c3095914a62dc84d908e61ab44bf451b909a20943a891ff0cba3612288c2b705663b2209acd91026a0c521ebc3d9258e0e5c1cc800b0f8e14f400683c1090e0f5c2888e351b3a037c2fb8be504ca26b21ebc3d9073200341cb853d0782121c3e3800b07ae144610f898e87af0f5c6ce450b802a000c63c44e7a84209e45a4406580ca28ca265c07d109e214c63984c791c6270a216cff515bd10468508687213d0ee61dc8e92870f332c20383870f490b4e106883b0d720b4a207c7c71b210fce88e8689223d0a8609f94b2837702c497b41758d321a7c0ab415f89ce28a2032c6e704ca25ec0f283650b5e280c3c5882d00ca01f494481ef146a52fc51494cf1455019612e89e704ca25ec060817903ca0d942d78a030f0e1d843c7801506aa1bd434291ef144e53945008135026e052c0dd8a2b02c2057c5148065145a28340ba89ee826b254c1708199004636b2072c16102be2edc5ba82770cf9)) (q (ReplayFast.packedGroup 6 0x2ecc032806301ba09cc3998283180a2b5406081e10e3a038404d83051836280c3c38761040235a2141c065060a078433292b7182509ce0328063060a078412e8c1918e21e3c38e8273180a19947fa8c130742092c60d4273885e46c2104c065048a08244db806317660c140f08c1723961e3c38e827128f614ac6094271936e30145e491b0813b02741e6425b89fe0cb2077c0ef00823252126c3171f81092e0f0868f140507460e8824c84930f146f180771bc61dac13085af2a8d09062a782830475005610d8014845b35d423a8da48437000c6c880ff07d5085e5d98c1b0eba305a0bbc1770a1d0846081936a83f7199c24c41f385f22ba2042c085052906860f6816b111204140d041eb86e6008a0edc837062a3f020e9c8ab02fd072e20890a2820b06540c7803118f229a402393f5032a066c08284a70a5e1b0441a8007155d049e01283e2820b041425693f1020a066c41a86b6820b011c2508025016a0f140ca818f000e1cf4045819b0396098c093817d053604149d08743051e2f8c62681f31bca3e4c2378f8e8397011c9fa8368824f08f402393f509420f1405a8195031e001c39e808b004a02bc0cd826302fa28ec1898c4d051e049c3cd87431bca2f8c26983c6814f090c04c80a68393392415895f0838737940e141b18de64752036c1bf00d905260a48adc810b02141d740958afe025201fc03f086106be0eb81da831703bc277401b8032006a0bec2bf025e0bac94484a702df2b9418b826101b652f41894163909627c2013c027122d057e0138c58829b13840d841358ac21ff2092c3652a9d048e2f593d680df000c021806f08b24cd491d41218246048423a80a482473f1c10e846482430ee410e82171ce900e60b18038823f17fc162411b89d601f2088d5370cae194c23040fb80fa03ec5968c1c821f074c03a40d181a201f2083c07d025e041a032c0650c1228c2068c12f01a1019613185af021e284c0328a2f0dda09944bd91cb0f1e1fc4a868a270bca044400a881a822301945178a1324a2057c51a406580ca043e510859514650436207810c80cb0194509410d84c604262d78fc0820f12c41dc40ff8a2a03fa080c4a10a1503fe2b984b7048208fc13092b90ae6000c178880d1962144c6bd93d7060503f6077850881cb18fc5098bb316ea2efc07286670e7d03ee27684e5182903c60cc8a8081d7001c24d40d189621942067c13f088e53bc24040cb8eca109c6068429137d031e16283168157033c17540a3808a01d2050c0a107be3f42050c3f11415024622c807587ea01d2044c1a51aca01f2043c25904760b32042c2a9054e077203cc4d70a860922028d1e903de114c8f5819c807b00fc552403b807a00ec334404993ee0c441dc403181de149a017c7c700160f1466c8399061e0e5c95c831d002214fc2a0845f005e00c4ad684ac806342dc19c80310cf218944688435186d00c64688435187100be008845f001e0f1413783ff067200bc08f89b30c4a131a017c01108be48a4588952f005e14941b0402f89aa4b42014c10d29990096024915f0062103c03c8cbd004a01440148c1f1af605f40428007015e2532014c051004a012403c8007081e00c48af800b226e4cbc01785410d5a021c1d98bed0052117c02f80d10112021641a80848113099c99a9482810f001c0e081ed00be29ec2738314810b36846228821186901e605a803080e70a1444b82888063012403c80b900620f7c039407981de00c603c804922be00c203cc04900160214077807900a220d489b915f0a8a03ac07885dd01de5794162810701960c52042c049047a026c12580b90482021c96391370f8e457c1088541004a01443568085037e022441a80910996444a048c8350d0a04d2044c8330b562f8c13181f6810b508422f86ad0172021c04485cf0be204b419a8fdd245214bc5f18833223a1a2c288407980a200940e580250016062c07880eb04ca0124028915f00f217746f78301043e0422017c051004a4b1c024800b226e4cbc29f854123a200c4017823d010a45cc1c8408582fa444c042819509424cd441a850507f62c7c58a80eb169a213c2a48b16810b0214132818b0855021691f8cb3245225144e391bd014500be0188025226e15049978051258e1ab446e802f06b2573422f82a3053e11540f682fb127900be0288091004a44dc29f91d1258e014401888dd04224cbc3568c1f0a82156c00580a1018e218c1ad823d005e10ac13280a2805f002c9638051265e44dc2ad80250a7e474401880a10d5a0f1428b84a101562c54909802f0109028e22a842b014603f2063c6ad01e207bc11e8455085609c49148109138e028e110810113b1028611e81ea806304bc028932f0d5a009403c8049226e14fc8e885410ab64b1c1e2800b0122028418081090062028c0638517094202ac07f862b01f644bc27681ae81ff297c08c89f8818f0c04018932f0d5a44dc29f91d10ab620cc8ce87490e961bfc40580c7021e03fc328846d214d043e8858ccb21e903fe3448b20818f44bc95a910c81471ab4051883307ad028e1e28517094202ac15882b7018e2f32050c0910d5a0f1404d80a1055a0a8c051838316e6377c40c87cb018d028e11e883506e20dcc0518265031637ba051d3cf0172021c05140a194aa2cac5928c73160620d413082630a31) (q (ReplayFast.packedGroup 6 0x1a600180688453000c11440a9800602a2197c003065d068e00181a28697000c41f41638006058a1a4c00710d909ae001826a8687001c36f433380062f2200ec00300390c860018b3a860f000c4f842fd800e2bea174c00310a50b9e0018cb283ab001c0ea42e18006234216fc00310a9019e001806685bb000c5f142cf800630f2165c00712990ace0018554852b000c95e40e9800e03a213fc007059509c6001955e84cf001c2e34265800654ba130c003279d08de00192b083f7000ca1041f980064d9a0fbc0070a1902e600180b883e7000c13341f1800607da0edc0070921075e0018990839f000c4da41b3800626f20aec0031381048600189b8816b000c4ca40b3800626fa056c003134d022600189c2804f26ec001c089016a001c0908261062a0c5c00180b3015a08f44a68dad004e0662072c0e500f9048e48987ac816b04841308123062d02aea8180e08113048405a89770006273a009cc650dc1003e032857524e602ac2ba863b01120bac0eb84b528124ee407084d922be004c0078025273a002c93983890c3e0b9417e8a4d079610240e588fb03de148c20089af05ba10740ae85d703b6077c0e78c25184e2e2460386db03f606cc0618bb503f21ca45ac41cf83be04fc0f88b8b17222e4c0e7814c83e30d5c0f88c09185a030c3248c2f03661b6c20141f1888e211c173847683b7270c4e089b9134626ec36d827e83af15d4a1680e109b2336493983890c3e01f428185010942019408c81d708f61f3c39a81db05ca485c3d686510686309a0edc57524e602aa044c1db00fa15d49dc80e1004a4e74939808904e219440f880fb040a4e2c41a819883e3087c74541dba4e600940d241cb8aea4ee4a04837c83870504070419780820a541f04075838601040cb8265279e01d20e1c5590ac9065e13180010ab20c5a0afc32128cd048e0918120803f08ec00f840d17fd048e1308003101a552c18a815f02460c0a0b4c45d032d04866c880038006147a079c5f71009021605095d91b2501ee2c88be680e701cc03d82630acd01ce3ee807b00de0994003807707be0f743428263000230f427780730bca274c2108945073e2bec17d81c70382010c24a84d905d610fc51c91c5010a0484662407384ca01dc61e800104c61a1403d80f316f208f45058073059d03ce132807704ba098c153807b00de0184121822505f62fc416f885501e6280c089878f0f0e06943f8876109b2147433d40f390aa2fc4473806480f731f403d80f30086099427781db032a17ba079c0f3032a0b845bc83ca81e701ec63e81da80f71f7403d806f094d01ee0f88265000e01dc1ef83dd05d248a434284ef01e613640b481c3008601ec5e093b3058505a60038077096a271c0b4823d046e0ccc0d2849122a615da079c1f108fa31f4037807704ca018415387dd078a0f7491486850ab220dc16f81cb0386271c11e82c7149a187c8fb806510aa2fc4079830703e62d6a0e5c07704ca17d42ce807b1f864204830815b0b8212bc8e141c38472127c9d982c0832b01dc34240dd80ee47ba037c7dd04c616bc13284ef021a06540e1806f01ba0ee203cc8ef281e01e206ec077078a1bd40328b5501ba2e5c3de80a483871bd403b8265021a0164101922711920c441dc419580ee1bd4132810d00ca065402c8203244e232403e82f90771065637a826500ee13bc0868b5500ca09743009545187a0f143df806f0f5203741dc80a508b604740e1418f8566072a018c195031e00c219cc04106710cde03b8242866b46ac19a874d0a720fa2191ce33064639aa066c0cd066d0ce61e292e304910246021809086470c8c10e80531ca5035e10380d6866f0f740ab848d043501de00a809904ca01dc6c8422181323cc411080391e710b3e1678709081508861108d8e866b1a2411f422d84260cdc19a8053043208b219bd26b07710cd61df8f6e845b08b46ca432d85aa3322192c4e901c10c7608e83b886230384032811900f90c3e2e995c485df140c177430180ca045c03e42f982320382177c2051b410a6e06d829a8407128410142b3915a0fca154c3f100064ac2153d11300e2014c5bd429f808601d214dc2bd05d50a5602c8074852300fc8ce428d820a44d2040c3ed01010a1e143828d03ba0acc6ba428d85620ad46d242878ca21eac15b8d92850b1a0c2c041d39926074a141c017001e01d2139ca4300c62742138c11900c908fe2b48a2480f301e41dc403b807639fa0dcc4470371085e03e8119077103160ef80c4823f0c3408f420990fa02641ba4185862e0ee2062c0c1018903363658413167a14ca04cc099030a13c204cc2630302026401c80cd077a17442fe823f062e14546d686f5042e2e6416e84830a021a4c15c888f01c1033606682092225096e1b881f684370164266421784c60662104c0150412061403b4209830a27c42e88263013208fc6d681991732096a0c2c21b04ca264a085c1c7037a061408582c484030eb4093c12707c9038606e895d17b9037606e8263189903760328bb303c20c1406e8c1723961e3c38e80e1136e018c138820109b2085c102806500c62ecc60b86ed060a082456a80c111a6069c089809b0349085e00a821715621bbc8f7420180ca2ecc1829251182d037606e89b701c3099462640dd80ca2ecc18281e1183603743c78a0281bb) (ReplayFast.packedGroup 6 0xec6d68263047a068c09f807500ee17d42de89c7013e200c0a5839282a34cd441a85bd1b590426153810904dd04b66c88195027e01dc131812d02a61bd410181b1001a005c02e815082a704b41e2823d04c636440d1813f00ea01dc2fa8803072636b41778105138e00ec1b3814a825b098c6c88195054e01d4096826f1b5a0c5418b84ab0cfe0b8c499826d04f20d84114412d83461bd40d5853309ba0984096933482a301dc18a8317120a0d2415d8577083d052e2d0835f17f6577209fc02518f1045e10292b3107104560eb8d69039d000e0be80028203514c0f940a5814a36443e38fc081e31a1c15b847301e103960c882cc81c7098c17a80e3251203840728b5d0b222d7a072c07d0232077c031813d02a21cac3b0877105a603942c8825915b1039612c8ada81c7098c2ed82f504c6077c03180e5027a038c03e819f01c24dec39787ed0a4230dc3ed8c2a81c7077c19280e30306456c4208c3681cb2d7412a8b5e81c7077c0a8877b0e5e30dc3f69202817f1bac0ec40ad80ca00d407185af015a018c0ef80bf176a2ef43248591256e2eec39580770fa20384150811681c716bc05f8bb5027e02b403181df177e2ef432486db0c7e460a05fc0bf175216545de40bf80ca03845de80e300fa02b408c80bf0e761cbc19e40bf81ca038c03e80e1023202fc0a5865912a60452072c03501ca038408080e300fa138c08bc24f176d045603e81af16ea066492e40e5977a0384071807d023202fc01a84a1231e11140568bbf0c7e13b423c87cf0e6a0cf2071c035177a07bc2c88bbb297e16545d440bf906e0c5401a8fc1094202f62c48d90806b01940568bb903ce045c01a8ba908662ef42d7815e806b045c03280ad1772079c1108035176246c438d87ef28ce2ef201acbb9015a01940038bbb0442045c0f394a101ca1fb43f781b5017e02f4397871b02a6038c01a80ad1772088447f890301c204540c68702844323f40038320841703640f941fd896201f20a7c14f052627b20eac3090495007603b801c839701dc58840b1816247520ddc2211e7906c603b8600835701dcad641a380ee48a20cfc0b10361040608080dc83170f140fe41318262055a0a6c0dd0d7905160a28088825b091c1dd4117884a02b2086c30511a5042600384ac81ff1b6c0a640f18ad249dc22492ac81cf039c06e40e98a1e1aba073c0992415039621b8c810a41037e04c807081bb01dc00a83070132162410a40d383e2382404540b587ba3fd204ac12d0115004e74482131d39001e03b8013000e2bd40844013800e01dc57a8180800f01dc2f286010db22bd4ad686851036025405a83d923ee251421f81cd000e0d742d78025033e043418b8315296a1c7c0cc80e100ca01f400980e4816b01dc57a95ad0d0a179440d8095078a129c21f83ad0cea25140118073155216bc102806500fa0ee408b876e812b037437a86c10bca006c04a80b501a610fc074955d009619d2069c09501ba1bbc37a8503040a1bdc2f2801b00ca0a7c2d78e1700c60cba05ac40d012b025405a80d30f8a025c16640b581ba1bdc37a86c10bca006c1ac82fb016a010c02582270bca006c1ac80dd0dee093205ac5e500360d6406e86f70dea1b049d0843f049902562f2844d052a00c40828d90810b00942ba939d0c9e15d49ce80ff24e6021405a8dad012a361a05ac085043e03c204ac18301cd0216007868101fe17dc04a80df043e02cc0428263103602b41338467068a02d204ac5f70aba003c3408575273a49cc6d680950b8201f440881830ea235d48cc820b051e4d946bc40f199ee03fc939808511ee039e03e80958126003a01ec03d0052129c01fc099005200f494480fd007e08f415d824f0c7201d404a81f3069603640e691eb06860c5204ac029007a4a2407e803f0de218dc18683710952049c2d486990a5d00fe944826106b6556409384a8807b00f494480fd007a4a243788cf705760a3c8fa917f152606f491880f0807b18dc31c8029007a113c01f86990d3e068c1e9805909ba16a41ad83c2807f010467b82bb0c6e0afc14780290132570497b823d004603f403481eb067207b4115809501cd00f667b807507ce0c1c6d84029807a01d4944802903aa444a014c03d02de0aec31b82bf0082062c11c803f005201a201fc0410356299c02a85b1037500f607e816f03960aec51d831523ea05bc15f823d039600f467b803b051e01d434084a122260e4c2d085f717ca08fc46c403d8132200a01dc03d007e00ea100c48d15250756183820105b9072e0b782bb14760c540b78099047a18e407e81d503961fcc4b48da0839701d40ba835b0395075604c80fd00ea1b2436792f703aa13f42db83f703970b74889416f82de19cc03a8099047a48840e381cb2b82481c1a541cb82de072c06d82610ce607ec3088289047a2e640a5829d00ea2bc48c7849f15761b4c3328ba6839719cc11e833082e7083c586416f82de07ec6b98a3b0625001e00381ca8007000c0b940d78006035a19cc00306710a6e001829a8357001c0d54273800609ca1b4c003159d03be00380ee84b7000c12d4363800e12ca043c003010d00be001802e848f000c12340db8006036a1b0c00714f50b3600182cc80db000c036435b800e0f3a17bc00305ed07f600181fc86b3001c5484357800e249a065c0030195)))) (q (q (ReplayFast.packedGroup 6 0x4200fc0e1006a0192008c011003e1a64070928900fa136401086f100ca09c401e8035007e010c08894a8808702b408686eb01c2019408c883716be04f403f403f815a187c1848a6b0c8e055c33b8076807b4a2403e8065023247d4418920b02fa194401e859101c602ca01ec0e302b900d603e81190079007e00880e1251201f426c80210de215ac353866f0cda019408c80350152007c01ec0ad0332177c086815d173e02fa00fc8312416007c1214035a51201f4070806502321bc4353866d0cde15ac1628651033220c4905801f01aa07ec121401f803e096418a401180421bc49448835199a14bc0df81c125e21ab435592f70c7207dc00884a1194a4a8c2b7806500fa03840cc81190ca20af493982bf05b620dc25c40118c721aac0fb92f7095200442c6856f0196019403e80e103320464328909f27320af418f401199b20e6400592412852004407a4021849e1bc4279852f038206f440e801500420fe406580de804319c435486ab0c6e09fc1d185ed09ba108200dc38907c100667e08003854e00641ee83df00a6008425080350006006c01ccb1f0b2203fa001c0a501c201941678039007a01dc05680031fea00fa001c065007201840898003012215e43568442807f03841dc8079023211ac292807d08a6168c02883ed20ca03cc09d905c807b1be441a94270122085a01ad20b0b5d008603282a700420c2c09c4021854e014c01c802100060244356815b02890086153814b016a0f7400c805300420a3c1e280a51bca158403b8365077229b43cf8783059a38ac7a0842d03060c641a6402180ee052c032815f05fe00d402183b900420c0420e81c708a100d603b82cf05fa03ac3618021284e04aa010c077077202ec180401b80ca038411b831c8033014c03883df0036128401080e1008201b414182cf003202e441a80310b5e01e2010c075106a008a00dc0530272052c03080210c2609843ff801a804301940a5840501360f1401a81e9027e0c241358579014a15843c5878f14da1cbc3f8879702b203843db81b508e214740d3843a803301041418613017201542d84017823a0382006c6990d3e13741e18019281e017402d8017001a0f641d086a309b2187c25385cb09e64a2429280b900e603a403e80e100ca04640108029007e033c6038121018610bc01e403f82e200f64548e43073a1ec2014cb17019e2c62010c017001a129c94480b905ee0d8a003c03f0d3e02240588007007a33dc15981fb06da008412483e302ee08f45cc8d7302e5008634f8089016200f467b800706da098404682b309a200fc0c68175012e03341f3817707821964014823d0042053a066c48d094d025e100849c807b025c01f803d02ee444a04bc03f007a05dc04480070986025c918869f0d3212ec98a8101019a086c8c780da8203036c59f84a316f5036e5689554807b022400384c3012e48c430886410aea1a8c34f8699007e12ec058803d04864c541ff80db02020f843f582cf2aa90406308931507fe06341d683dd0b520dac5e58fc081b718443208575147e0f9c164801b0262187414040978d461a7c01f80890162001c01e8243262a0ffc261842d0476063412c8175012e0eb4157409783e2105201ec0970485001e06d869f011202c4003803d06da085206dc69f011202c4003836d19ee00fc0bb814b06b60fdc0ba83630b060f8a003c6370c72022434c869f0d46090c2e2924306b613742108ff5085a070464482bb23ae001a044c101007e022427e80db056600f41604089a62a05fc35191d1048500fe0ca803f241613cc0bf808923d500fe2798195007e4c548e8419589e6040635186fc800f001c0804191800e2f920c6c00705090516003814481ef001c07b40cb800e032a0bdc0070695058e003816282ef001c1834171800e0ba20afc00705cd0496003812482a7001c16c4151800e2e9a0a5c00705b904fe0038bd48277001ca0a4139800e07e2096c0070be5048e0038b6e8167001c0594117800e2d7208ac00715b104360038c3681ff001c58e40c3800e308a055c007187102760038c2a8113001c1054077800e07ca03ac04101fa064c034407382ee24fa037c8030d12009e31e87b8800f098c003807d00e6009c94481ef0dea019403782e500ea01dc05681e108860dbc2bc878b02261cbc9328159026e06c40e595a70485009e94481ef0dea01940339451297e03840d885d700c602240ae802701fe0482039c26300de0c5c0378073015a008c003807d03461564a7a809d171a36b204ec559034601bc09180ad05ca494426c811680e70c54037400784c6001c032806f05ca01d4056825d013a01cc033409d815a01bc18b806505ca027403782e50ab202ac61d409d8dce0be42bc407380e608941664073880a018c0ae811523c610f2003c06500e6098c0568007013a06ac256409d97b616546074007800e073c60786e705f20432039c263030201be13180bd000e0f1415380ad06aa3644030806f00e601f44ee80650b5e02942b082df0dce280c0968c0b036624bc061817b034e04ec09c809c825b019497d83328247048c09680070179048e131831700ea01dc121871f024605fa096c0750b8a0cda093c1711b5901d603a812700e603f2093c1b700e904262a6811e813f0b5c2ea407598f201d40968127027e092408481510152) (ReplayFast.packedGroup 6 0x8c0d440098012162401080190146013c153804507b6004c1478283005a01a410987410a160f147238fe71ff217dc8cc847f006e2d443a48feb0b32090c12c86ff010e0c9c9f68c84805b00840d4401980421b14009828f0b120f146f2401380720084167801926d602841588012803308dc00c401f843a007a00cc019039200e200cc0390b120b3c004838900320a941588299003e008c0f58371046e0d442e6829d008635cc166801b80421624194832702ae022c076825304ca043a00cc0211fa1002610e85890032008c1b28009013203f4018807502f2006c0168cf715d63f84724889503921a34330402d814257c200dc5890006184c02c801a801308742c4801900060f14020802303d6184c034837100ae015402c80fd006201d4431816b00121b3c0778081005a0a3c08f89fb0a82179c3624017821a01942c880b3007a1644185801f00ee005c060851701ba014c02e851701ba136403095c100be046c05540178bae0c2c031801f07561b940308cbb022e0c3400b803880c3145c06e84d900be01f427584df0156027497b84f880bf13640d0809d09b6038202ec51d0fd21fbc3b0871b03a2031202dc00d094d014e0f18064807b2b6c2c88114805b09a401c4011815200f400a8091000200b415f8053001a003c03b830d0022009a029c001005a0ae415f803d002a0244253805306e605342f08259048632240b191128023004403240538002014615c8422808f026400782430942011caa292e10a8e153c0994047801e128403b82431062023a01ec4ad005a00740068be90122000404c82bf006b01bc6d6402d81223642000c039006a00341758001003a482c03b80ad05f6003c5f48b0f005900060a88047006a000409784f505ca003426c83a1022612843e580e100ca00f40678c2d090a027201ac001008e04bc01a854b091e129a01ac4ad000204bc0cd820701ba011caab836904a2090a000c12f27de011c0008053094a121c06e805102ee03841c682eb031e062c5f44001878a01440298179008e081c00080e1006a0eb4243814b04ae390c19185610312020c87d846321ed00d602984a68003041400082eb0069014e029800f106a01da029c12f00ca20d405682fb022607bc29786d900ce15e2028c00b008f04bc02885f900a20414023801500ee090c0f6805b00a6012c10880d7154e1784216405b80a2041403b81ed11f6011c00a8051048605fc189800307c6012c108897501ad014e023800307c5014602380031b21011e09792790b1200e402883a9017a026408283810d5a011c6d64051875216246c880510206066c053829d00a6152c128807706e612b494e95cd2b3d014e16a831280a300e42c48067024d011e5f4834706822e0497580ac806b011c8b980348053130c704401d8b2a164c086400f801e096400e84a100060f8c1d080ad0b2201940ea80c2803b05740068259015a110c25085af03ca309403280631511003e00e801504860f6412c8251001e014402583950052031c18b831504f60e92028c3d9001e094411882590006364418b83150596017c49f810b04f2022c16283490a4a4d640068317062a0b2c02f893f04f22d2428080fb1b41003e006800e809308745be401d801a096400e823d009207eca6e8261281200544a4802500060f8c357917905e606641888650809307bc11e800d003a252412c80250942000c1f191ed02f6036436180e9032614ba00ec0e100920964250823d004a02bc05b85af003a04140cd81690069012612c80250942000c0fd94dd00520c5c162845d0385007600e8029062e0c5416588c3058a09e4449857704bd00fe0a1814706c20f2a01ac2c3228200e2017c2ab0ca100260048109007100a615682c7007100860018588803300646c8401f9b2200642c4401181c20b840318dad002218943448b5f15b608346dc401198761644055400d8de200348bf81bd00224a2466684d907de47d417d801f105e041a006d289001a0044070802500fa00841788029106a564c26c8065096200bc25080350c3e0f8c1d0803d019e02742c88c2c807b30942c880c28053003400882f1251201f40d780ad03f644d403284b105f60ee4014878b01a205943978199242e15ac0b78b168053280cad7810c801b00440069289025e01f425881f505f60612006c00d0de214bc27984d905e2004494481fd005e128401a802f09424a2403e827100221bc429781fd00ca071409b84f309b20384010861f01a200fc90582e502aa1cac39687d10f9a11ec1c483e3074200a419f8043246200f4a448b8880870734196403f825e071417d801f00920ee416a9230801b1bc429784f309b20384944807d002201940fe812f005e128401f861f001a02b40b28b19163e53c458b400d802200bc01f80430de214bc9058011262a1344944812f00420bc41898259048608d400682d7088222a40ba83e301161064096400d8de214bc00884a102da01442a085750592013400683b1127d014698a835680874c5412c80e4807f00bc250801125121bc429781fd09e613641788035a51204bc0ee806501c201f43788035156e1a9c0688663007a18a458c8b1702c206e201ecb1f067e2e4201ad2890ad6007a017c011251204bc0fe8021006a0a5c01782a6806b01ec0c840218b12000c8fa801100460bec00c401185e2)) (q (ReplayFast.packedGroup 5 0x3e00b8021001e004400980250076444c4018009004a577411e83930b4204d2009c039002e0084002830d1b5a003c00882590031003e00480170072008400e801305760afc00f802515d600ec889800f2bba17dc0358029847a0e4a00fc017004200e400982bf076a01f2007c0091ec63e8c7b98e8d03760f4400740138d5a005c0108005106a0bba007c0f9030e336a002c151007201dc00b800f002601440024013847a03640a59112800b00e400b8077001e0014264824304a608cc3278315015a0b9401f81a51186136492880130126016c187890103b5004e01c80f71b5a200c1628035004e0b5c04f827302ae12f40094005801200e44018077002e003c0f48245015a0b94092878b0eaa00a411e802507262bacaee81ff0b420de400f802b00760014019955d05720afc3af8223079215f43a3401f801200e44018029047a0e4c2d08017004a57746d68077078a0914249894b005a007c0a9402d847a0c5413b833a805301dc121822f0605007e34091628033002401e807d0fce08345af8591022d005e01c8c79089e060412c8009007a47d41538f150ada083400b8122802700246ba88231b3900260048099003d002e04282a6801300a400c801d001200940174009803a090c01c80130012200c327802f006e49dc005874d102600c41628035005a0044025809304ea0a9c0f78144806300240429112805b002c0048803005a00e400982c5006a009c008804b2aba36840e993d30f76261a017cde5009100661478031000200a2009c0130c22006401740138032004c108801900720d44016402fa5f2004a00cc01900260094014c00918f10066147800900320d94073801f05720aec8998563233a00b401780350c9e1d340c1861a8033002400f82b90576026403b8243005a009c0178803006a193c41180f108d2368400e8019001a2fa40078c78803301dc129822f0012004c18a82d70032024c07b809f02ae12f4260898680330aec004807704a20ae412d831504f60b5404a80d3005212fc4c340138032007c01c8099002600246d682b10f8600bc0818e1b051a4c2a017c009005d0066004801f01322bac14782b905221d3c3ce803b1006012400e9200802700640098041007200b4022829b0895012610f800904f9011600487c28083006401c8031801200b4158802f843e2dda016c0091b5900660098099051e0aec15c807706ca0c34004853705221d343bf8813007636b44018035004e0d3c18c93b302820cd42c8853480270064004802d0025006600e828f1bca0062016c0011269004e004803900260ee41588a6e803300240244013854a00ba004c0210012) (q (ReplayFast.packedGroup 4 0x1414780010552002c121800d000e0a3c154800315cd0036167828306e60dc414782a3053a0c4c16a801b05160f5412982408017001414780010552000c134857528ae2b9a004c0230001001e16780432aaa0b5c00d8d7280030f14002828f18f2000400380250076002c17586810012200caee91630b4200a2005c28f001d001e0058c79000a0a3c00083c52266004400982eb262a003425380090d020dc4002828f062628ec16a88032bba458c2cf85a112960e4c003920704120bb41954013800a0a3c63c800f8002003a008cc79000a0a3c00080110882003a008c28f00020a8c042820e801f00246d68287004e086415a8e74801706b4002c017004200740028013032100160048017004200140078179007200741b282e5003200444018dad00160094aee803b003e0aec06492010f3e1e0c1a6831b0051007e004803b2bba36b401a802706a61e043ce82d1045a517a005c017004200140078019002200e4186837306e24994526819d02ce011c00f84a702922914005804c803f00e400b8021000a0dc40078019002249940ce8167149a047c2a780868033002400b8021000a003c0bc8039003a0dc41b288031b5a31141a987810f3a0064012810515d6577401d838e803300240d2864f0252163c13a83d92bb9004e40185f72225) (ReplayFast.packedGroup 1 0x1510002001400181a8800b3644000c0150002000c002800b032d0016004837306e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33039 : (runProg 6 (evenMask 217) (s33039,get4 s33039 0) p33039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h83 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,Z7426,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5786 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6859,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7683,(R u1 Z200 1)⟩,⟨Z1273,(R Z5141 u106 106),Z1273,Z1273⟩,⟨(R Z2211 u44 44),Z5959,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,(R Z7044 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4518 u38 38) u102 102),Z7806,(R u65 Z437 65)⟩,⟨(R u20 Z1409 20),(R (R Z5533 u38 38) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6301,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,Z7169,Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4748 u76 76),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5663 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6741 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3603,(R Z7264 u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7571 u104 104),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z990 20) 52),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨(R Z2028 u104 104),(R (R Z5803 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2968,(R Z6884 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4155 u38 38) u102 102),(R (R Z7716 u94 94) u104 104),(R Z269 u38 38)⟩,⟨Z1297,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1297,Z1297⟩,⟨Z2273,Z6043,Z2273,Z2273⟩,⟨Z3217,(R Z7071 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z480,(R (R Z4592 u38 38) u102 102),(R Z7832 u104 104),Z480⟩,⟨Z1465,(R (R Z5558 u38 38) u102 102),Z1465,Z1465⟩,⟨(R Z2479 u44 44),(R Z6531 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3412,(R Z7192 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z720 u94 94),Z4838,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6760 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R (R Z7286 u44 44) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7637 u94 94),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5052 u76 76) u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6921 u83 83) u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4374,Z7744,(R u15 Z308 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5422 u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2329,(R (R Z6170 u82 82) u83 83),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z7118 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4624 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z5595,Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6623,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R (R Z7227 u82 82) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5726,Z1815,Z1815⟩,⟨(R (R Z2777 u22 22) u38 38),Z6789,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3697,(R (R Z7338 u44 44) u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4006,Z7656,Z141⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5115,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2135,Z5863,Z2135,Z2135⟩,⟨(R Z3094 u44 44),Z7003,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4456,(R Z7769 u104 104),(R Z374 u24 24)⟩,⟨(R Z1392 u83 83),(R Z5491 u106 106),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2354,(R Z6211 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7140 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4699,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5624 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6715 u83 83),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3536,(R (R Z7244 u82 82) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R Z4920 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5756 u38 38) u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6838 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,(R Z7358 u83 83),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R Z7434 u94 94),(R u1 Z12 1)⟩,⟨(R u20 Z879 20),(R (R Z4989 u76 76) u124 124),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1980,(R (R Z5791 u38 38) u102 102),Z1980,Z1980⟩,⟨(R u49 Z2932 49),(R (R Z6864 u44 44) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4108 u76 76),(R Z7689 u94 94),(R u65 Z225 65)⟩,⟨Z1285,Z5147,Z1285,Z1285⟩,⟨Z2218,Z5991,Z2218,Z2218⟩,⟨Z3195,(R (R Z7048 u44 44) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4532,(R Z7811 u44 44),(R u65 Z447 65)⟩,⟨Z1413,(R Z5540 u124 124),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6411,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R (R (R Z7177 u82 82) u83 83) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z691,(R (R Z4759 u38 38) u102 102),Z691,Z691⟩,⟨Z1712,(R (R Z5674 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u52 Z2655 52),Z6747,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3615,(R Z7271 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R (R Z7583 u44 44) u94 94),(R u65 Z34 65)⟩,⟨Z1038,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z1038,Z1038⟩,⟨Z2037,(R (R Z5807 u38 38) u102 102),Z2037,Z2037⟩,⟨Z2981,(R Z6902 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4168,(R Z7721 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1301,(R Z5170 u124 124),Z1301,Z1301⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6079,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3226 u94 94),(R Z7096 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z502,(R (R Z4600 u38 38) u102 102),Z7839,Z502⟩,⟨Z1491,(R Z5569 u106 106),Z1491,Z1491⟩,⟨(R Z2501 u104 104),(R Z6551 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3420,(R (R Z7197 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),Z4855,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R (R Z5708 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R Z6766 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R Z7295 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7642 u94 94),(R u65 Z68 65)⟩,⟨Z1142,Z5090,Z1142,Z1142⟩,⟨Z2095,(R Z5833 u124 124),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6931 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4406,(R Z7750 u104 104),(R u79 Z328 79)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨Z2339,(R Z6186 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7122 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4656 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R (R Z5599 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6667,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R (R Z7231 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),(R Z4885 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u52 Z1821 52),(R Z5737 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u86 Z2783 86),Z6814,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3706,(R (R Z7343 u83 83) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4032,Z7663,(R u20 Z161 20)⟩,⟨Z1235,Z5122,Z1235,Z1235⟩,⟨Z2144,Z5867,Z2144,Z2144⟩,⟨(R u63 Z3136 63),(R Z7016 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4470,(R Z7780 u104 104),(R Z379 u24 24)⟩,⟨(R u20 Z1396 20),(R Z5504 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2361,(R Z6218 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3272 63),Z7151,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4714 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),Z5640,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6722,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,(R Z7249 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z768 15),(R Z4966 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R (R Z5760 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6842,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,(R Z7371 u83 83),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,Z7462,(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R Z5002 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2002,(R (R Z5795 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z6870,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,(R Z7693 u94 94),(R u65 Z233 65)⟩,⟨Z1289,Z5154,Z1289,Z1289⟩,⟨Z2229,(R Z6011 u44 44),Z2229,Z2229⟩,⟨Z3199,(R Z7055 u83 83),Z3199,Z3199⟩⟩,⟨⟨Z455,Z4550,(R Z7819 u104 104),Z455⟩,⟨(R (R Z1443 u76 76) u124 124),Z5550,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6462,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R (R (R Z7181 u82 82) u83 83) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z704,(R (R Z4804 u38 38) u102 102),Z704,Z704⟩,⟨Z1736,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1736,Z1736⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6752 u82 82),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3619,(R (R Z7276 u82 82) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7593,(R u1 Z38 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2047,(R (R Z5811 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2989,(R Z6909 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z284,Z4176,(R (R Z7726 u44 44) u94 94),Z284⟩,⟨Z1305,(R Z5177 u106 106),Z1305,Z1305⟩,⟨Z2300,(R Z6103 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7107 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4606 u38 38) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),Z5576,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2505 u104 104),Z6579,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3436,(R Z7215 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z733 15),Z4863,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1798,(R (R Z5717 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R (R Z6772 u83 83) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R Z7320 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,Z7646,(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),Z5104,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R (R Z5848 u106 106) u124 124),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6974,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4422,Z7755,(R u79 Z340 79)⟩,⟨Z1364,(R (R Z5455 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2343,(R Z6195 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R Z7127 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,Z4678,Z586,Z586⟩,⟨(R Z1525 u22 22),(R Z5606 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),(R Z6675 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7236 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),Z4900,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u52 Z1830 52),Z5747,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u86 Z2794 86),(R Z6822 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3716,(R (R (R Z7348 u44 44) u83 83) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4046,(R Z7672 u104 104),(R Z189 u76 76)⟩,⟨Z1257,(R (R Z5129 u38 38) u102 102),Z1257,Z1257⟩,⟨Z2154,Z5883,Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z7029 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4490,(R Z7787 u44 44),(R u88 Z393 88)⟩,⟨Z1400,(R Z5519 u124 124),Z1400,Z1400⟩,⟨(R Z2370 u38 38),(R Z6230 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3293 127),(R Z7156 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4726,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),(R Z5648 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2572 113),Z6729,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,(R Z7253 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4972 u76 76) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),(R Z5769 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6847,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,(R (R Z7382 u83 83) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7477,(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5008 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2022,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z6876 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z4146,(R (R Z7707 u44 44) u94 94),Z244⟩,⟨Z1293,(R (R Z5159 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2237,Z6027,Z2237,Z2237⟩,⟨Z3209,(R (R Z7061 u83 83) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z472,Z4574,(R (R Z7825 u44 44) u104 104),Z472⟩,⟨Z1447,(R (R Z5554 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2475 u44 44),(R Z6499 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3393,(R (R Z7186 u82 82) u83 83),Z3393,Z3393⟩⟩,⟨⟨Z712,Z4822,Z712,Z712⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5692 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2700,(R Z6756 u82 82),Z2700,Z2700⟩,⟨Z3635,(R Z7281 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7629,(R u1 Z42 1)⟩,⟨(R u86 Z1059 86),(R Z5042 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2051 u38 38),(R (R Z5815 u38 38) u102 102),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3009,(R Z6915 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4334 u38 38) u102 102),(R Z7736 u44 44),(R Z295 u102 102)⟩,⟨Z1317,Z5189,Z1317,Z1317⟩,⟨Z2319,(R Z6151 u44 44),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z7113 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1501,Z5583,Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6599,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R (R Z7222 u44 44) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4870 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R (R Z5721 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2753,(R Z6777 u83 83),Z2753,Z2753⟩,⟨Z3691,(R Z7333 u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,Z7651,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5110,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2130 u106 106),Z5853,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6992,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4436 u38 38) u102 102),(R Z7761 u44 44),(R u79 Z346 79)⟩,⟨Z1377,(R (R Z5478 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2348,(R Z6203 u82 82),Z2348,Z2348⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R Z590 u44 44),Z4694,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5619 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6699,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R (R Z7240 u82 82) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R Z5752 u124 124),Z1846,Z1846⟩,⟨(R u63 Z2814 63),(R (R Z6832 u94 94) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3724,(R Z7354 u83 83),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4074 u76 76),Z7677,(R (R Z193 u76 76) u84 84)⟩,⟨Z1264,(R Z5136 u124 124),Z1264,Z1264⟩,⟨(R Z2159 u44 44),Z5915,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7040 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4506 u124 124),(R (R Z7798 u44 44) u104 104),(R u1 Z414 1)⟩,⟨Z1404,Z5528,Z1404,Z1404⟩,⟨Z2390,(R Z6255 u83 83),Z2390,Z2390⟩,⟨(R u127 Z3300 127),Z7162,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z671,(R Z4740 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6735,Z2594,Z2594⟩,⟨Z3589,(R (R Z7258 u82 82) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z4978 u76 76),Z811,Z811⟩,⟨Z1912,(R Z5773 u106 106),Z1912,Z1912⟩,⟨(R u52 Z2876 52),Z6854,(R u52 Z2876 52),(R u52 Z2876 52)⟩,⟨Z3767,(R (R Z7390 u44 44) u83 83),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7427 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4984 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5788 u124 124),Z1923,Z1923⟩,⟨Z2912,Z6861,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4096 u76 76) u106 106),Z7684,(R u1 Z201 1)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨(R Z2212 u44 44),(R Z5963 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,(R Z7045 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4519 u38 38) u102 102),Z7807,(R u65 Z440 65)⟩,⟨Z1410,(R Z5535 u106 106),Z1410,Z1410⟩,⟨(R (R Z2400 u102 102) u106 106),Z6302,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3321,(R (R Z7173 u82 82) u83 83),Z3321,Z3321⟩⟩,⟨⟨Z688,Z4754,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5665 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3604,(R (R Z7265 u82 82) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7573 u44 44),(R u65 Z30 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5014 u76 76) u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2029,(R (R Z5804 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2971,Z6891,Z2971,Z2971⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4156 u38 38) u102 102),(R (R Z7717 u94 94) u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1298,(R (R Z5164 u38 38) u102 102),Z1298,Z1298⟩,⟨(R (R Z2289 u106 106) u124 124),Z6063,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3220,(R Z7075 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z483,(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7833 u44 44),Z483⟩,⟨Z1470,(R Z5559 u106 106),Z1470,Z1470⟩,⟨Z2492,Z6535,Z2492,Z2492⟩,⟨Z3415,(R Z7194 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4840 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1774,Z5704,Z1774,Z1774⟩,⟨(R u49 Z2719 49),(R Z6762 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7288 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R (R Z7638 u44 44) u94 94),(R u65 Z63 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5053 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2056 u38 38),(R Z5826 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3016 u106 106),(R Z6922 u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4378,Z7747,(R u15 Z309 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5424 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2330,(R Z6174 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z7119 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4632,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5596 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6649 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,(R Z7228 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4875 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5734 u106 106),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6808,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3701,(R Z7339 u83 83),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4014 u38 38) u102 102),(R Z7660 u104 104),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5116,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2141,(R Z5864 u124 124),Z2141,Z2141⟩,⟨Z3124,(R Z7004 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R Z376 u24 24),Z4458,Z7775,(R Z376 u24 24)⟩,⟨(R Z1393 u83 83),(R (R Z5492 u106 106) u124 124),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2355,(R (R Z6214 u44 44) u82 82),Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5634 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6719,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3540,(R (R Z7246 u82 82) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),(R Z4952 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5757 u38 38) u102 102),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2837 127),Z6839,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3745,(R Z7360 u83 83),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,Z7445,(R u1 Z18 1)⟩,⟨(R Z889 u22 22),(R Z4991 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1989,(R (R Z5792 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z6865 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4110 u76 76),(R (R Z7690 u94 94) u104 104),(R u65 Z226 65)⟩,⟨Z1286,(R (R Z5148 u38 38) u102 102),Z1286,Z1286⟩,⟨Z2219,Z5995,Z2219,Z2219⟩,⟨Z3196,(R Z7049 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4538,Z7813,(R u65 Z449 65)⟩,⟨(R u20 Z1414 20),Z5541,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R (R Z7178 u82 82) u83 83),Z3327,Z3327⟩⟩,⟨⟨Z694,(R Z4761 u106 106),Z694,Z694⟩,⟨(R Z1733 u38 38),(R (R Z5675 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2658 52),(R (R Z6748 u82 82) u83 83),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3616,(R (R Z7272 u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7587 u94 94),Z35⟩,⟨(R Z1046 u22 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2038,(R (R Z5808 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2984,(R Z6905 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z275,Z4170,(R Z7722 u94 94),Z275⟩,⟨Z1302,(R Z5174 u106 106),Z1302,Z1302⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6083 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3227 u94 94),(R Z7100 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4602 u38 38) u102 102),(R Z7845 u44 44),(R Z506 u76 76)⟩,⟨Z1492,(R Z5571 u106 106),Z1492,Z1492⟩,⟨(R Z2502 u104 104),Z6555,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3432,(R Z7198 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),Z4858,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R Z6767 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R (R Z7296 u83 83) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z7643,(R u65 Z70 65)⟩,⟨Z1145,(R (R Z5093 u38 38) u102 102),Z1145,Z1145⟩,⟨Z2104,(R Z5835 u124 124),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6961,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4409,(R Z7752 u104 104),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5445 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2340,(R (R Z6190 u82 82) u94 94),Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z5601 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2532 113),Z6669,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z7232 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),(R Z4886 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u52 Z1824 52),Z5738,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u86 Z2788 86),Z6817,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3707,(R (R Z7344 u83 83) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z174,Z4034,(R Z7667 u104 104),Z174⟩,⟨Z1236,(R Z5125 u124 124),Z1236,Z1236⟩,⟨Z2145,(R Z5869 u124 124),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R Z7017 u44 44) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4478 u38 38) u102 102),(R Z7781 u104 104),(R u88 Z382 88)⟩,⟨Z1397,Z5509,Z1397,Z1397⟩,⟨Z2364,(R Z6219 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3273 63),(R Z7152 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4716 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,Z5643,Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6723,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R (R Z7250 u82 82) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z786 79),(R Z4968 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5761 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z6843 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,(R (R Z7372 u44 44) u83 83),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7468 u104 104),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2015,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6872,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4138,(R Z7696 u94 94),(R u65 Z237 65)⟩,⟨Z1290,Z5156,Z1290,Z1290⟩,⟨Z2230,Z6013,Z2230,Z2230⟩,⟨Z3200,(R Z7056 u83 83),Z3200,Z3200⟩⟩,⟨⟨Z459,(R (R Z4554 u38 38) u102 102),(R Z7821 u104 104),Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5551 u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6466 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z7182 u82 82) u83 83),Z3378,Z3378⟩⟩,⟨⟨Z706,Z4814,Z706,Z706⟩,⟨(R Z1737 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R (R Z6753 u82 82) u94 94),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3620,(R (R Z7277 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7598 u104 104),(R u1 Z39 1)⟩,⟨(R u86 Z1053 86),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2048,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2048,Z2048⟩,⟨Z2990,(R (R Z6910 u82 82) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u86 Z285 86),Z4178,(R Z7729 u94 94),(R u86 Z285 86)⟩,⟨Z1306,Z5178,Z1306,Z1306⟩,⟨Z2316,Z6131,Z2316,Z2316⟩,⟨(R u63 Z3233 63),Z7108,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4608 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1496 u94 94),Z5577,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R Z6583 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R (R Z7216 u82 82) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),(R Z4866 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2744 113),(R Z6773 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R (R Z7321 u83 83) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R Z7647 u44 44),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R (R Z5106 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,(R Z5849 u106 106),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6975 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4426,Z7757,(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5473 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2344,(R Z6198 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4680,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1526 u22 22),Z5607,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2536 113),(R Z6683 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3508,(R Z7237 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z757 79),(R Z4901 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1831,Z5749,Z1831,Z1831⟩,⟨(R u86 Z2797 86),(R Z6824 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3718,(R (R Z7349 u83 83) u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4050 u76 76),(R Z7673 u44 44),(R Z190 u84 84)⟩,⟨Z1259,(R Z5131 u106 106),Z1259,Z1259⟩,⟨Z2155,Z5903,Z2155,Z2155⟩,⟨(R u127 Z3154 127),(R Z7030 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4498,(R Z7789 u44 44),(R u88 Z396 88)⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨Z2377,(R Z6231 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3294 127),(R Z7157 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4733 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),Z5653,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2573 113),Z6730,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3575,(R Z7255 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z793 79),(R Z4975 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),(R Z5770 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R Z6849 u104 104),Z2855,Z2855⟩,⟨Z3763,(R (R Z7383 u44 44) u83 83),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7479 u44 44),(R u65 Z26 65)⟩,⟨(R u20 Z984 20),(R Z5009 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2024 u104 104),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6879,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z4152,(R Z7711 u94 94),Z247⟩,⟨Z1294,(R (R Z5160 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2238,Z6031,Z2238,Z2238⟩,⟨Z3211,(R Z7062 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z474,Z4578,(R (R Z7826 u44 44) u104 104),Z474⟩,⟨Z1452,(R (R Z5555 u38 38) u102 102),Z1452,Z1452⟩,⟨(R Z2476 u44 44),(R Z6503 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R (R Z7187 u82 82) u83 83),Z3395,Z3395⟩⟩,⟨⟨Z715,Z4823,Z715,Z715⟩,⟨(R Z1761 u102 102),Z5693,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,(R Z7282 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7633 u94 94),(R u1 Z43 1)⟩,⟨Z1075,(R Z5047 u76 76),Z1075,Z1075⟩,⟨(R Z2052 u38 38),(R (R (R Z5816 u38 38) u102 102) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6916 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4336 u38 38) u102 102),Z7740,Z300⟩,⟨Z1318,Z5191,Z1318,Z1318⟩,⟨Z2326,Z6155,Z2326,Z2326⟩,⟨(R u63 Z3242 63),Z7114,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1503,Z5585,Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6607,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7223 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4871 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,(R (R Z5722 u38 38) u102 102),Z1812,Z1812⟩,⟨(R Z2774 u38 38),(R Z6778 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3692,(R Z7334 u83 83),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R Z7653 u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5111,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2131 u106 106),Z5854,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3068 u124 124),(R Z6994 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z349,(R Z4444 u106 106),(R Z7762 u44 44),Z349⟩,⟨(R Z1388 u83 83),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2349,(R (R Z6206 u82 82) u104 104),Z2349,Z2349⟩,⟨(R u63 Z3265 63),Z7136,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4696,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5621 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6711,Z2541,Z2541⟩,⟨Z3522,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R (R Z5753 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u63 Z2815 63),(R Z6833 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7355 u83 83) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R Z4078 u76 76),(R Z7678 u44 44),Z194⟩,⟨Z1265,Z5137,Z1265,Z1265⟩,⟨(R Z2162 u44 44),Z5931,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7041 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4510,(R Z7799 u104 104),(R u1 Z415 1)⟩,⟨Z1406,Z5529,Z1406,Z1406⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6267 u83 83) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3316 u124 124),(R Z7163 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z676,(R (R (R Z4742 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6737 u94 94),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3598,(R Z7259 u82 82),Z3598,Z3598⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),Z5779,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2883 u24 24),Z6855,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3771,(R (R Z7391 u44 44) u83 83),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R Z7429 u44 44),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4986 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6862,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4102 u76 76),Z7687,(R u1 Z213 1)⟩,⟨Z1282,Z5145,Z1282,Z1282⟩,⟨(R Z2214 u44 44),(R Z5967 u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3188,(R (R Z7046 u82 82) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4520 u38 38) u102 102),(R Z7808 u44 44),(R u65 Z441 65)⟩,⟨(R u20 Z1411 20),Z5538,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2401,Z6311,Z2401,Z2401⟩,⟨Z3324,(R (R Z7175 u82 82) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z689,Z4756,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5671,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6744,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3613,(R (R Z7267 u44 44) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,Z7577,(R u65 Z31 65)⟩,⟨Z1023,(R Z5016 u76 76),Z1023,Z1023⟩,⟨Z2035,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2035,Z2035⟩,⟨Z2977,(R Z6894 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4162 u106 106),(R (R Z7718 u44 44) u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨(R (R Z2290 u76 76) u106 106),Z6067,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3224,Z7081,Z3224,Z3224⟩⟩,⟨⟨Z484,(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7835 u44 44),Z484⟩,⟨Z1471,(R Z5567 u106 106),Z1471,Z1471⟩,⟨Z2493,Z6539,Z2493,Z2493⟩,⟨Z3417,(R (R Z7195 u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z722 u94 94),Z4848,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1786,Z5706,Z1786,Z1786⟩,⟨(R u113 Z2727 113),(R Z6763 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,(R Z7289 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7639 u94 94),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5054 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6926 u83 83),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4386 u38 38) u102 102),(R Z7748 u104 104),(R u15 Z317 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5427,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2331,(R Z6175 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R Z7120 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4652 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5597,Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R Z6655 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z7229 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R Z4876 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z5735 u106 106),Z1818,Z1818⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6811 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3703,(R Z7341 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4016 u38 38) u102 102),Z7661,Z159⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5118 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2142,Z5865,Z2142,Z2142⟩,⟨(R u63 Z3127 63),Z7008,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4462 u124 124),(R Z7776 u104 104),(R Z377 u24 24)⟩,⟨Z1394,Z5499,Z1394,Z1394⟩,⟨Z2358,(R (R Z6215 u44 44) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4710,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z5635 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z6720 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R (R Z7247 u82 82) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),(R Z4954 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5758 u38 38) u102 102),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2840 127),Z6840,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3746,(R Z7361 u83 83),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R Z7446 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1993,(R (R Z5793 u38 38) u102 102),Z1993,Z1993⟩,⟨(R u113 Z2943 113),(R Z6867 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4114 u76 76) u124 124),(R Z7691 u94 94),(R u65 Z227 65)⟩,⟨Z1287,Z5149,Z1287,Z1287⟩,⟨Z2223,Z5999,Z2223,Z2223⟩,⟨Z3197,(R Z7051 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),Z4542,Z7814,(R u65 Z450 65)⟩,⟨Z1421,(R (R Z5542 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6431 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R (R Z7179 u82 82) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z695,Z4763,Z695,Z695⟩,⟨(R Z1734 u38 38),(R (R Z5676 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2661 52),(R Z6749 u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3617,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7590 u104 104),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2039,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2039,Z2039⟩,⟨Z2986,(R Z6907 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u86 Z276 86),Z4172,(R (R Z7723 u44 44) u94 94),(R u86 Z276 86)⟩,⟨Z1303,(R Z5175 u106 106),Z1303,Z1303⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6095,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3228 u94 94),(R Z7102 u44 44),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4604 u38 38) u102 102),(R Z7848 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1493,Z5572,Z1493,Z1493⟩,⟨Z2503,Z6563,Z2503,Z2503⟩,⟨Z3433,(R Z7200 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4859 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z5712,Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R (R Z6768 u83 83) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,(R Z7297 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,Z7644,(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),(R Z5095 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,(R (R Z5845 u106 106) u124 124),Z2105,Z2105⟩,⟨(R u63 Z3036 63),Z6972,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4410,(R Z7753 u104 104),(R u79 Z334 79)⟩,⟨Z1356,Z5451,Z1356,Z1356⟩,⟨Z2341,(R (R Z6191 u82 82) u94 94),Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R Z7124 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4660 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1521 u22 22),Z5603,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2533 113),Z6670,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R (R Z7233 u44 44) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z751 79),Z4894,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨Z2790,(R Z6818 u94 94),Z2790,Z2790⟩,⟨Z3708,(R (R (R Z7346 u83 83) u94 94) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z180,Z4038,(R (R Z7668 u44 44) u104 104),Z180⟩,⟨Z1247,Z5127,Z1247,Z1247⟩,⟨Z2146,Z5870,Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R Z7018 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4480 u38 38) u102 102),Z7785,(R u88 Z385 88)⟩,⟨Z1398,Z5510,Z1398,Z1398⟩,⟨Z2367,(R Z6226 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3274 63),(R (R Z7153 u44 44) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4722 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),Z5644,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6724 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R Z7251 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z787 79),(R Z4969 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5763,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6844,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,(R (R (R Z7378 u44 44) u83 83) u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R (R Z7469 u44 44) u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z978 20),(R (R Z5005 u76 76) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2016,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6873,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4140,(R Z7704 u94 94),(R u65 Z238 65)⟩,⟨Z1291,(R (R Z5157 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨Z3201,(R (R Z7057 u83 83) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z463,(R (R Z4556 u38 38) u102 102),(R Z7822 u104 104),Z463⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5552 u38 38) u102 102) u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3380,Z3380⟩⟩,⟨⟨Z708,(R (R Z4817 u38 38) u102 102),Z708,Z708⟩,⟨Z1754,(R Z5689 u106 106),Z1754,Z1754⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6754 u82 82),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3632,(R (R Z7278 u44 44) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7617 u104 104),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2049,(R (R Z5813 u38 38) u102 102),Z2049,Z2049⟩,⟨Z2991,(R Z6911 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u86 Z287 86),(R Z4182 u124 124),(R Z7732 u94 94),(R u86 Z287 86)⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨Z2317,Z6135,Z2317,Z2317⟩,⟨(R u63 Z3235 63),(R Z7111 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4610 u38 38) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z5580,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),Z6587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3439,(R Z7217 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4868 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,(R (R Z5719 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R (R Z6774 u44 44) u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3689,(R Z7322 u83 83),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3939 u38 38) u102 102),Z7648,(R u65 Z115 65)⟩,⟨(R u88 Z1165 88),(R Z5108 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,(R Z5851 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6977 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4428,Z7758,(R u79 Z343 79)⟩,⟨Z1370,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1370,Z1370⟩,⟨Z2345,(R Z6199 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4682,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5608 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6687 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R (R Z7238 u82 82) u94 94),Z3510,Z3510⟩⟩,⟨⟨Z758,(R Z4907 u76 76),Z758,Z758⟩,⟨(R u52 Z1834 52),(R Z5750 u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2800 u102 102),(R Z6829 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3719,(R (R Z7351 u83 83) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4052 u76 76),Z7674,(R (R Z191 u76 76) u84 84)⟩,⟨Z1260,Z5134,Z1260,Z1260⟩,⟨Z2156,Z5907,Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R Z7037 u82 82) u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4500,Z7792,(R Z401 u104 104)⟩,⟨(R u20 Z1402 20),Z5522,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2378,(R Z6243 u83 83),Z2378,Z2378⟩,⟨(R u127 Z3298 127),(R Z7158 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4737 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),(R (R Z5654 u38 38) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6731 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,(R Z7256 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z794 79),(R Z4976 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,(R Z5771 u106 106),Z1897,Z1897⟩,⟨Z2859,Z6850,Z2859,Z2859⟩,⟨Z3764,(R Z7387 u83 83),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R Z7567 u94 94),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z985 20) 52),(R (R Z5010 u76 76) u124 124),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨(R Z2025 u104 104),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6880,Z2961,Z2961⟩⟩,⟨⟨Z249,(R (R Z4153 u38 38) u102 102),(R (R Z7712 u94 94) u104 104),Z249⟩,⟨Z1295,(R (R Z5161 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2240,(R Z6034 u82 82),Z2240,Z2240⟩,⟨Z3214,(R (R Z7063 u44 44) u83 83),Z3214,Z3214⟩⟩,⟨⟨Z475,(R Z4582 u124 124),(R Z7828 u104 104),Z475⟩,⟨Z1455,(R (R Z5556 u38 38) u102 102),Z1455,Z1455⟩,⟨(R Z2477 u44 44),(R Z6511 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R Z7190 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u94 94),Z4825,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1762 u106 106),Z5698,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2705 49),(R Z6758 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,(R (R Z7283 u44 44) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7635 u94 94),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5048 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2053 u38 38),(R Z5817 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3013 u124 124),(R Z6919 u83 83),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4344 u106 106),(R Z7741 u104 104),(R u15 Z302 15)⟩,⟨Z1324,(R Z5192 u124 124),Z1324,Z1324⟩,⟨Z2327,Z6163,Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4618 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6611 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7225 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4872 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,(R (R (R Z5723 u38 38) u102 102) u124 124),Z1813,Z1813⟩,⟨(R Z2775 u22 22),Z6783,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3694,(R Z7335 u83 83),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,Z7654,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5112,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5855 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u52 Z3073 52),Z6995,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z353,Z4450,Z7765,Z353⟩,⟨(R Z1389 u83 83),(R (R Z5480 u38 38) u102 102),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2351,(R (R Z6207 u82 82) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z7138 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4697,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5622 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6713,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3524,(R (R Z7242 u82 82) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),(R Z4917 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1853,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1853,Z1853⟩,⟨(R u63 Z2824 63),(R Z6835 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3735,(R Z7356 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4080 u76 76),(R Z7680 u44 44),(R u1 Z195 1)⟩,⟨Z1268,Z5138,Z1268,Z1268⟩,⟨Z2189,Z5951,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4512,(R Z7802 u104 104),(R u1 Z426 1)⟩,⟨Z1407,Z5531,Z1407,Z1407⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6276 u44 44) u83 83),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3317,(R Z7165 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z679,(R (R Z4744 u76 76) u106 106),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5661 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6738,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3601,(R (R Z7260 u44 44) u82 82),Z3601,Z3601⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z5780,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2889 88),(R Z6856 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3773,(R Z7394 u83 83),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3810,Z7432,(R u1 Z7 1)⟩,⟨(R u20 Z878 20),(R Z4988 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1978,(R (R Z5790 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u49 Z2921 49),(R Z6863 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4106 u76 76),(R Z7688 u94 94),(R u65 Z221 65)⟩,⟨Z1283,(R Z5146 u124 124),Z1283,Z1283⟩,⟨Z2217,(R Z5987 u94 94),Z2217,Z2217⟩,⟨Z3194,(R Z7047 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R Z7810 u44 44),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z5539,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6331 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R (R Z7176 u82 82) u83 83),Z3325,Z3325⟩⟩,⟨⟨Z690,Z4757,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2652 52),Z6746,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3614,(R Z7270 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7581 u94 94) u104 104),(R u65 Z32 65)⟩,⟨Z1037,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1037,Z1037⟩,⟨Z2036,(R (R Z5806 u38 38) u102 102),Z2036,Z2036⟩,⟨Z2978,(R (R Z6901 u82 82) u83 83),Z2978,Z2978⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4164 u106 106),(R Z7719 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1300,Z5169,Z1300,Z1300⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6071,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3225 u94 94),Z7095,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z491,(R (R Z4598 u38 38) u102 102),(R Z7836 u44 44),Z491⟩,⟨Z1490,(R Z5568 u106 106),Z1490,Z1490⟩,⟨Z2499,Z6547,Z2499,Z2499⟩,⟨Z3418,(R Z7196 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4850 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1787,(R Z5707 u124 124),Z1787,Z1787⟩,⟨(R u113 Z2731 113),(R Z6764 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R Z7292 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7641 u94 94),(R u65 Z66 65)⟩,⟨Z1141,(R Z5055 u76 76),Z1141,Z1141⟩,⟨Z2084,(R Z5830 u124 124),Z2084,Z2084⟩,⟨Z3018,(R (R Z6927 u44 44) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4388 u38 38) u102 102),(R (R Z7749 u44 44) u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5431,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2338,(R Z6182 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4654 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z5598,Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6659,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z7230 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R Z4881 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1819,(R (R Z5736 u106 106) u124 124),Z1819,Z1819⟩,⟨Z2781,Z6812,Z2781,Z2781⟩,⟨Z3704,(R Z7342 u83 83),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4024 u106 106),(R Z7662 u44 44),(R u20 Z160 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5120 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2143,(R Z5866 u124 124),Z2143,Z2143⟩,⟨(R u63 Z3128 63),(R Z7011 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4468,(R (R Z7777 u44 44) u104 104),(R Z378 u24 24)⟩,⟨Z1395,Z5503,Z1395,Z1395⟩,⟨Z2360,(R (R Z6216 u44 44) u82 82),Z2360,Z2360⟩,⟨(R u63 Z3271 63),(R Z7147 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R (R Z5636 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6721,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R Z7248 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5759 u38 38) u102 102) u124 124),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6841 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,(R (R Z7365 u44 44) u83 83),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7448 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z972 20),(R Z5001 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2001,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6868 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R (R Z7692 u44 44) u94 94),(R u65 Z232 65)⟩,⟨Z1288,(R Z5150 u106 106),Z1288,Z1288⟩,⟨Z2224,Z6007,Z2224,Z2224⟩,⟨Z3198,(R Z7052 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4546 u124 124),(R (R Z7818 u44 44) u104 104),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5544 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6443,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R (R Z7180 u82 82) u83 83),Z3373,Z3373⟩⟩,⟨⟨Z702,Z4767,Z702,Z702⟩,⟨(R Z1735 u38 38),(R (R Z5677 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2664 52),(R Z6751 u82 82),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3618,(R (R Z7274 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7592 u44 44),(R u1 Z37 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2040,(R (R Z5810 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2988,(R Z6908 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u86 Z281 86),Z4174,(R (R Z7725 u44 44) u94 94),(R u86 Z281 86)⟩,⟨Z1304,(R (R Z5176 u106 106) u124 124),Z1304,Z1304⟩,⟨Z2295,(R Z6102 u82 82),Z2295,Z2295⟩,⟨(R Z3229 u94 94),Z7106,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4605 u38 38) u102 102),Z7851,(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),Z5574,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2504 u104 104),Z6567,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3434,(R Z7201 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z4861 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5716,Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R Z6769 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7306 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7645 u104 104),Z88⟩,⟨(R Z1154 u24 24),Z5103,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,(R Z5847 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6973,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4411,(R Z7754 u44 44),(R u79 Z335 79)⟩,⟨Z1357,(R Z5452 u124 124),Z1357,Z1357⟩,⟨Z2342,(R Z6194 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7126 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨(R Z1522 u22 22),Z5605,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2534 113),Z6671,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7234 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z752 79),(R Z4899 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u52 Z1828 52),Z5744,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u86 Z2792 86),Z6819,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3715,(R (R Z7347 u83 83) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4042 u124 124),(R Z7671 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1248,Z5128,Z1248,Z1248⟩,⟨Z2153,(R Z5872 u124 124),Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R Z7022 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4486 u106 106),Z7786,(R u88 Z391 88)⟩,⟨(R u20 Z1399 20),(R (R Z5512 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2369 u38 38),(R Z6227 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3292 127),(R Z7154 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),Z5647,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6727,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R (R Z7252 u44 44) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z5766 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6846,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,(R (R Z7379 u83 83) u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7473 u104 104),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z979 20) 52),(R Z5007 u76 76),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨Z2019,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z6874 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R (R Z7705 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1292,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1292,Z1292⟩,⟨Z2236,Z6023,Z2236,Z2236⟩,⟨Z3208,(R Z7058 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z471,Z4570,(R (R Z7823 u44 44) u104 104),Z471⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5553 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2454,(R Z6495 u94 94),Z2454,Z2454⟩,⟨Z3392,(R (R Z7184 u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨Z710,(R Z4819 u106 106),Z710,Z710⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5691 u106 106) u124 124),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u52 Z2668 52),(R Z6755 u82 82),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3633,(R Z7279 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7619,(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R Z5030 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2050,Z2050⟩,⟨Z2998,(R (R Z6912 u44 44) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u86 Z290 86),Z4186,(R Z7734 u104 104),(R u86 Z290 86)⟩,⟨Z1308,Z5184,Z1308,Z1308⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z7112,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R (R Z4612 u38 38) u102 102),Z512,Z512⟩,⟨Z1499,Z5581,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6595,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z7220 u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R Z5720 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2750,(R Z6775 u83 83),Z2750,Z2750⟩,⟨Z3690,(R (R Z7332 u83 83) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,Z7650,(R u65 Z116 65)⟩,⟨(R Z1181 u83 83),Z5109,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2122,(R (R Z5852 u106 106) u124 124),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4434 u38 38) u102 102),(R Z7759 u44 44),(R u79 Z344 79)⟩,⟨Z1371,(R (R Z5477 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2347,(R Z6202 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R Z7132 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4692,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6695,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R (R Z7239 u82 82) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R Z4909 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u52 Z1837 52),Z5751,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2806,(R Z6830 u94 94),Z2806,Z2806⟩,⟨Z3722,(R (R Z7352 u83 83) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4072 u76 76),Z7676,(R (R Z192 u76 76) u84 84)⟩,⟨Z1262,Z5135,Z1262,Z1262⟩,⟨(R Z2157 u44 44),(R Z5911 u94 94),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7038 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4502,(R Z7797 u104 104),Z406⟩,⟨(R u20 Z1403 20),(R (R Z5523 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2384,(R Z6246 u83 83),Z2384,Z2384⟩,⟨(R u127 Z3299 127),Z7159,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,(R Z4739 u76 76),Z669,Z669⟩,⟨Z1659,(R Z5656 u106 106),Z1659,Z1659⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6732 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3579,(R Z7257 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4977 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,(R (R Z5772 u106 106) u124 124),Z1911,Z1911⟩,⟨(R u52 Z2871 52),(R Z6851 u44 44),(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3765,(R (R Z7388 u44 44) u83 83),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3845,Z7568,(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5011 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z2027 u104 104),(R (R Z5802 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6883,Z2965,Z2965⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4154 u38 38) u102 102),(R (R Z7714 u94 94) u104 104),(R Z268 u22 22)⟩,⟨Z1296,(R (R Z5162 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2241,(R Z6035 u82 82),Z2241,Z2241⟩,⟨Z3215,(R Z7067 u83 83),Z3215,Z3215⟩⟩,⟨⟨Z478,(R (R Z4590 u38 38) u102 102),(R Z7829 u104 104),Z478⟩,⟨Z1464,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1464,Z1464⟩,⟨Z2478,(R (R Z6515 u44 44) u94 94),Z2478,Z2478⟩,⟨Z3399,(R (R Z7191 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z719,(R (R Z4829 u38 38) u102 102),Z719,Z719⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5700 u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R (R Z7285 u44 44) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z7636 u94 94) u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5051 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2054 u38 38),(R Z5820 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6920 u83 83),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4356,(R Z7743 u44 44),(R u15 Z305 15)⟩,⟨Z1330,Z5420,Z1330,Z1330⟩,⟨Z2328,Z6167,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z7117,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4620 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,(R (R Z5589 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6615,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7226 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4873 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R (R Z5724 u38 38) u102 102),Z1814,Z1814⟩,⟨(R (R Z2776 u22 22) u38 38),Z6785,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3696,(R (R Z7336 u83 83) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4002,(R Z7655 u44 44),(R Z139 u83 83)⟩,⟨(R u88 Z1217 88),Z5114,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),Z5856,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u52 Z3086 52),(R Z6996 u44 44),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z366,Z4454,Z7768,Z366⟩,⟨Z1390,(R Z5490 u106 106),Z1390,Z1390⟩,⟨Z2352,(R Z6210 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3267 63),Z7139,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4698,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6714 u82 82),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3525,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4919 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1859,(R (R Z5755 u38 38) u102 102),Z1859,Z1859⟩,⟨(R u63 Z2826 63),(R Z6837 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R (R Z7357 u44 44) u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7681 u44 44),(R u1 Z199 1)⟩,⟨Z1271,(R (R Z5139 u38 38) u102 102),Z1271,Z1271⟩,⟨Z2204,Z5955,Z2204,Z2204⟩,⟨Z3175,(R Z7043 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4517 u38 38) u102 102),Z7804,(R u65 Z434 65)⟩,⟨(R u20 Z1408 20),Z5532,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2398 u102 102),(R Z6287 u83 83),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3318,(R Z7166 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z682,(R Z4747 u76 76),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6740,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7263 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4981 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5784 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2900 88),Z6857,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3774,Z7424,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33039 ok33039)
