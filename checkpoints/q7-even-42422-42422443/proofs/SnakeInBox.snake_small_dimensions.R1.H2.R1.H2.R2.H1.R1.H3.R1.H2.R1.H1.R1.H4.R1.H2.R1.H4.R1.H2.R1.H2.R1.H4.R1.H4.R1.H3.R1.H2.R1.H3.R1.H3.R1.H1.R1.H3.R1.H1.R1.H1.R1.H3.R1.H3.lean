import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 4094009381) (lf 100066027552796) (lf 4094009381) (lf 4094009381)) (node (lf 925769) (lf 122605478772744) (lf 925769) (lf 925769)) (node (lf 16846315699) (lf 120953259130888) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 13423108168) (lf 13624270987) (lf 13624270987)) (node (lf 1405158271937331224) (lf 927853678659469356) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 48934106603545) (lf 1004413778584485924) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255135803) (lf 747687705076613156) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 79170474704912) (lf 14429642899) (lf 14429642899)) (node (lf 12953559225) (lf 138552156323916) (lf 12953559225) (lf 12953559225)) (node (lf 138553297830044) (lf 1004421476508172344) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249018097) (lf 7969876236634862157862) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 131948911886360) (lf 1564815) (lf 1564815)) (node (lf 118760746303684) (lf 9298239982621621616704) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860028488) (lf 1099000919389798492) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 1581231) (lf 9150449837458353291292) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 122609103093768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 7748380189865518874644) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 927847087293972544) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393267) (lf 105564793733166) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564376776) (lf 860290894061338662) (lf 14564376776) (lf 14564376776)) (node (lf 8389369917) (lf 7453313358275015016484) (lf 8389369917) (lf 8389369917))) (node (node (lf 6107389979) (lf 7084369458605781860368) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 136354072559706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 891820491177246788) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 828755796904312874) (lf 3293449) (lf 3293449))) (node (node (lf 105563922071696) (lf 900819985864507416) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813212455051) (lf 1080973869248577608) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389533773) (lf 90166933094408) (lf 8389533773) (lf 8389533773)) (node (lf 3260743) (lf 9002893916859104002108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 13086588952) (lf 13221798021) (lf 13221798021)) (node (lf 102816619585683) (lf 9298140883638609985564) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 1004396185324437524) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187983) (lf 1135019264605519939) (lf 1187983) (lf 1187983)) (node (lf 68723570860077) (lf 109963377180726) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003407855771) (lf 1004410480452206634) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 882795693897973796) (lf 1056887) (lf 1056887))) (node (node (lf 10478164998020038606868) (lf 7600977371862391160848) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118211393167559) (lf 927841584434233398) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 1004418178912763974) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 972870984980430890) (lf 3178789) (lf 3178789))) (node (node (lf 125355399856260) (lf 112155823800344) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241755211) (lf 1135019264605585484) (lf 6241755211) (lf 6241755211)) (node (lf 16175194347) (lf 882806686598234120) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 8117513256112264724548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 100066497314860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957911) (lf 900822184887795756) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 105013293416468) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 9002893894868871446548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46731190542357) (lf 819734300642705424) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351550108) (lf 119859653066816) (lf 138551351550108) (lf 138551351550108)) (node (lf 6241820701) (lf 972882534818578482) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 6789167522324991524902) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 85764859985944) (lf 270351) (lf 270351)) (node (lf 5973286983) (lf 900825484228100160) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 1004421478253002834) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 972875383026942002) (lf 3162419) (lf 3162419))) (node (node (lf 1515685) (lf 1135026961187029016) (lf 1515685) (lf 1515685)) (node (lf 999912930287337614) (lf 9298239990318203011150) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 891820483057057800) (lf 8657969257) (lf 8657969257)) (node (lf 3195235) (lf 8117540285406610391122) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548869) (lf 3309941) (lf 548869) (lf 548869)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 122606686879752) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 6789140490831622602772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13758505099) (lf 14631067738) (lf 13758505099) (lf 13758505099)) (node (lf 12953526455) (lf 113255335444524) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 1004421475165995044) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 7231889378995314442276) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559289) (lf 131955220676686) (lf 17248559289) (lf 17248559289)) (node (lf 761945) (lf 122607895380024) (lf 761945) (lf 761945)) (node (lf 3162371) (lf 909818391173873702) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 1116988373152940056) (lf 2214830097) (lf 2214830097)) (node (lf 14497161412) (lf 8043699260418551283784) (lf 14497161412) (lf 14497161412)) (node (lf 876587) (lf 828743699054886920) (lf 876587) (lf 876587)) (node (lf 3506497) (lf 7969939296925250109496) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 900805693018800156) (lf 1974465) (lf 1974465)) (node (lf 64327403610195) (lf 122610042732552) (lf 64327403610195) (lf 64327403610195)) (node (lf 138555110105316) (lf 7305676346494193844244) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5301723143) (lf 1080969474624847936) (lf 5301723143) (lf 5301723143)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 9002839860469435924516) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698127515) (lf 7600923328666862616592) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342661) (lf 138555109113976) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 7748479281151949111338) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 900825483422728216) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 9150548940839411433544) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389238829) (lf 882796790993436680) (lf 8389238829) (lf 8389238829)) (node (lf 3195211) (lf 909830485801779260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 131952334995480) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 12885426220) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1004406080929234964) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 7305757411287486660628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 119852807913507) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 136351656640566) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029609626) (lf 945860936517435434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8117477209723059650596) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 9150503874056812068880) (lf 14832345243) (lf 14832345243)) (node (lf 118210990497927) (lf 9298276005921082507318) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 122608834904134) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 828760194950823986) (lf 3309861) (lf 3309861))) (node (node (lf 10847144907794593103878) (lf 113255335444504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241755205) (lf 9150666036628746534988) (lf 6241755205) (lf 6241755205)) (node (lf 16040943823) (lf 972878680487821320) (lf 16040943823) (lf 16040943823)) (node (lf 3440987) (lf 972885278631592004) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277828) (lf 109962102112300) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 100617327796375) (lf 1116994970222805036) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 860278799299035172) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 7969939277134040809492) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 79170474541072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516151) (lf 112163608428616) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 105015306682418) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067577) (lf 6936777503711955402790) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551816850932691550222) (lf 927827290380009496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 57729259986953) (lf 7600977398250670227520) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 122609640210514) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 7305757431078695960632) (lf 3359031) (lf 3359031))) (node (node (lf 58827831894059) (lf 10469343260) (lf 58827831894059) (lf 58827831894059)) (node (lf 647245) (lf 1117010363385823316) (lf 647245) (lf 647245)) (node (lf 7852679219) (lf 990899676335603720) (lf 7852679219) (lf 7852679219)) (node (lf 3178857) (lf 1098993765584797778) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 138548935098396) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 105015708942344) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 7748371182666264117268) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758603409) (lf 16912769148) (lf 13758603409) (lf 13758603409)) (node (lf 136352328261814) (lf 119852807913516) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 122606553202724) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250171) (lf 8117333094534983532580) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846089) (lf 112159850332176) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 14630469716) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 6936777505910978658346) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 13422362648) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 927851480038883400) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 990873288056143880) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 972878681561825336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 89619861700624) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 918820091528314908) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 14966128648) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 9002776801278559600660) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 109962102210632) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 927837186387722286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 122606687420454) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664395965) (lf 7748479277853414228004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 7527172381168909221904) (lf 14698111115) (lf 14698111115)) (node (lf 1026930679425286276) (lf 7527136373262611120182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 1004423676336767044) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 7453367404769078444074) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 918844280247222296) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 927853679062138956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594112835628) (lf 909820588183601160) (lf 13429788193594112835628) (lf 13429788193594112835628)) (node (lf 3162451) (lf 9002983988851651575868) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 837759151358033948) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 688172) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 909832138022010900) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 8117414150532183326740) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 136350381572180) (lf 12013707411) (lf 12013707411)) (node (lf 106115557187741) (lf 131953878499386) (lf 106115557187741) (lf 106115557187741)) (node (lf 6241869901) (lf 105014769811498) (lf 6241869901) (lf 6241869901)) (node (lf 2105535) (lf 945846088681275428) (lf 2105535) (lf 2105535))) (node (node (lf 14832378013) (lf 9150512881256066826256) (lf 14832378013) (lf 14832378013)) (node (lf 7896134315035445444742) (lf 8855301948771138011194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 972888583004946506) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 846774593460338738) (lf 3260711) (lf 3260711))) (node (node (lf 15503581351) (lf 1135020364117164056) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 981897974504915022) (lf 14832738501) (lf 14832738501)) (node (lf 16040714415) (lf 882808885621522440) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 1098986069003403332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885902347) (lf 117658683621420) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925142) (lf 1080969471201902636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1004400584444756004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 8117540251321749930004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10000416900) (lf 85771570872336) (lf 10000416900) (lf 10000416900)) (node (lf 1564855) (lf 131954818023496) (lf 1564855) (lf 1564855)) (node (lf 105181121517887267174711324) (lf 882810542673657912) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056889) (lf 828753597881057318) (lf 1056889) (lf 1056889))) (node (node (lf 1826977) (lf 95660598984728) (lf 1826977) (lf 1826977)) (node (lf 57730333745221) (lf 9298077853035035983936) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 1004423677678944344) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 8117414170323392626744) (lf 3277113) (lf 3277113))) (node (node (lf 837765199679471754) (lf 918820090991181852) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925775) (lf 1117024657037197396) (lf 925775) (lf 925775)) (node (lf 7718199347) (lf 108858631045128) (lf 7718199347) (lf 7718199347)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 16040452239) (lf 9150422815860589019164) (lf 16040452239) (lf 16040452239)) (node (lf 133605092909203) (lf 122608700391432) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566740) (lf 9002749779680795328532) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 112159850840196) (lf 927843788759089210) (lf 112159850840196) (lf 112159850840196)) (node (lf 67623924949035) (lf 1117010363385823276) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 860285396503117862) (lf 8120901657) (lf 8120901657)) (node (lf 8658067573) (lf 9002812838871671652388) (lf 8658067573) (lf 8658067573))) (node (node (lf 1946378251) (lf 119856431841296) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 119861129461846) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 105015977771068) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7305739408983605051434) (lf 3350935) (lf 3350935))) (node (node (lf 532513) (lf 14362001432) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 9150512912042392404040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 828752495148040200) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342661) (lf 7453367414664683094076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 927831143100301328) (lf 1351813) (lf 1351813)) (node (lf 11289668611578869858322) (lf 8855364982673246896156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133264076869) (lf 1004392886789505044) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 7305739396888977145876) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 1135017068199903304) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026797) (lf 1116988373153251374) (lf 35738222026797) (lf 35738222026797)) (node (lf 12765696388745191309338) (lf 860288695306485802) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606779068) (lf 9002857874867945439268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10478020867438799962132) (lf 8043681215233716191248) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 47834057990151) (lf 8855337975369133785142) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7969903260431649685546) (lf 3359007) (lf 3359007))) (node (node (lf 1315106069726666786) (lf 981894675969933336) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6241755211) (lf 9150512914241415659596) (lf 6241755211) (lf 6241755211)) (node (lf 7584211023) (lf 882803388063301640) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 7969885260326791331908) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 16643981356) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713788998) (lf 972882532805312532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445145505848) (lf 7748515297854340235284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 1135026963804553306) (lf 12013756563) (lf 12013756563)) (node (lf 105565801365660) (lf 112163071557696) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398229021) (lf 882810542271004722) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 9002983975657512042532) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 1116971880478834704) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 9298077849736501100602) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 122609103339594) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 9002893911361545863218) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 136347495596056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 8043744299713359953998) (lf 7449731143) (lf 7449731143)) (node (lf 7584211049) (lf 972880879511109640) (lf 7584211049) (lf 7584211049)) (node (lf 3490145) (lf 8117513259410799607882) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 927851479636181036) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1004410480049553444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 9003001981259928535060) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 864770297587662864) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601592) (lf 13690896460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103053652125) (lf 1004413779926663224) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056833) (lf 8117414160427787976742) (lf 1056833) (lf 1056833))) (node (node (lf 1826971) (lf 112155286667288) (lf 1826971) (lf 1826971)) (node (lf 5973286921) (lf 9298086860234290741312) (lf 5973286921) (lf 5973286921)) (node (lf 13282196226605860044900) (lf 1099000919121363032) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473723) (lf 7748515317645549535288) (lf 3473723) (lf 3473723))) (node (node (lf 8633913991695749628042) (lf 981870486713892892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583932489) (lf 9150666042126304673878) (lf 7583932489) (lf 7583932489)) (node (lf 16443662515) (lf 1098993765584617480) (lf 16443662515) (lf 16443662515)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 598033) (lf 105014366601224) (lf 598033) (lf 598033)) (node (lf 16309182643) (lf 1098999263142838280) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058732695606) (lf 112155823800364) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 5973401673) (lf 945860936114782244) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 9002758795676143108132) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1080943082922672144) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 13825114190) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 990896933730746424) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8117450189224807006246) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 136347495268376) (lf 1826959) (lf 1826959)) (node (lf 13490503876) (lf 7600977402648716738632) (lf 13490503876) (lf 13490503876)) (node (lf 1925227) (lf 134153237332072) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 7969885253729721565240) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 9298023790048298139676) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 115461539381256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105330) (lf 9002758786880050085908) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154239499) (lf 105564055699520) (lf 3154239499) (lf 3154239499)) (node (lf 103916399583387) (lf 109962840309806) (lf 103916399583387) (lf 103916399583387)) (node (lf 16644776150) (lf 1004410480183771174) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658288700) (lf 7969822192339821985828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 9150404794865009737744) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 138553095848026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 9002839863767970807850) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 918834384642424856) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 1117002666804412488) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389533741) (lf 1098968476816801800) (lf 8389533741) (lf 8389533741)) (node (lf 3293511) (lf 7969885255928744820796) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1335320) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 9298275991627431346204) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 860285395295158292) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 828743702276407316) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 113255335444515) (lf 1319057) (lf 1319057)) (node (lf 68723570860061) (lf 112162400469046) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 891817740988891178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 9002893903664964468772) (lf 1007735) (lf 1007735))) (node (node (lf 10478164998020239958036) (lf 918813494458548240) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 127007486189767) (lf 9150512902146787754038) (lf 127007486189767) (lf 127007486189767)) (node (lf 958565) (lf 1004421477447696454) (lf 958565) (lf 958565)) (node (lf 3195173) (lf 990885383489945642) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 963882476215304216) (lf 1368103) (lf 1368103)) (node (lf 6241755205) (lf 8855401037858544992332) (lf 6241755205) (lf 6241755205)) (node (lf 16175194343) (lf 891813885987192840) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 945863680867319876) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 102265520603180) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802102669491) (lf 918836583665713196) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 122605479460884) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283609) (lf 9002902902068126203924) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182728842672787832836) (lf 864770297587499024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1004421476105519154) (lf 8389369933) (lf 8389369933)) (node (lf 1958079) (lf 6936741474914936373286) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 10469212184) (lf 221207) (lf 221207)) (node (lf 7047028807) (lf 8043681241621995257920) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 990907379560972370) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 990889781536456754) (lf 3227955) (lf 3227955))) (node (node (lf 12349391012) (lf 1117024657037197336) (lf 12349391012) (lf 12349391012)) (node (lf 1071978770998050958) (lf 9298276019115222040654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843694) (lf 909834881834975240) (lf 17181843694) (lf 17181843694)) (node (lf 3228003) (lf 9002984000946279481426) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 10469670940) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 105014769303560) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 6936714443421567451156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758603403) (lf 16107462768) (lf 13758603403) (lf 13758603403)) (node (lf 136902151184567) (lf 1080977167783411756) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 990896932388569124) (lf 5973385289) (lf 5973385289)) (node (lf 16846315739) (lf 7305676355290286866468) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 102264245534736) (lf 31337759285257) (lf 31337759285257)) (node (lf 9445602264933595545760) (lf 136353267253326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1056861) (lf 1098983324787834936) (lf 1056861) (lf 1056861)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 12214255640) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 846758097832804360) (lf 7449960491) (lf 7449960491)) (node (lf 3522881) (lf 8117513249515194957880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 89620667195420) (lf 1409359877) (lf 1409359877)) (node (lf 1974417) (lf 8043681221830785957916) (lf 1974417) (lf 1974417)) (node (lf 48933972369429) (lf 120959097602056) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 1116998271643877440) (lf 5301985295) (lf 5301985295)) (node (lf 138001260044443) (lf 864786791604420654) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 1004421475300212774) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 7231970443788607258660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 864770298930003984) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649893058) (lf 7084387493895012302902) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 972885284470063172) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 7969840210036866383914) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 918839882200645656) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 8855419050058031251528) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594113032268) (lf 828755793682972680) (lf 13429788193594113032268) (lf 13429788193594113032268)) (node (lf 3244363) (lf 945859282820808764) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 89620667007004) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177395601554) (lf 13422362668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 882810540257738772) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 7453331363877431509012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 119857706909780) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 105565599039546) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956382669815962) (lf 972882534281707562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 909817291662245924) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730843) (lf 9298077826646756917264) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 7379562422871689527354) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 1098987173548294214) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 9002839868166017318962) (lf 3326245) (lf 3326245))) (node (node (lf 10847144912192639614982) (lf 963883575726948376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 9298239989218691383372) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 990893079265738760) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 9002983993249698086980) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 112161125400620) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 900825483422728236) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1004393987374891044) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284696) (lf 8117513229723985657876) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85771907383428) (lf 963849490866044944) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 113263120072776) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 122607492726834) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056893) (lf 9002812839971183280166) (lf 1056893) (lf 1056893))) (node (node (lf 1319067) (lf 981870486713761816) (lf 1319067) (lf 1319067)) (node (lf 5973286981) (lf 918839882737614912) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 1098993770618060882) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 7453331383668640809016) (lf 3424567) (lf 3424567))) (node (node (lf 90068884478223274941366282) (lf 819740897712635932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583948877) (lf 1080983764853276756) (lf 7583948877) (lf 7583948877)) (node (lf 7986896947) (lf 107759119400968) (lf 7986896947) (lf 7986896947)) (node (lf 3211625) (lf 9003002018643323879512) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 8855256896282189807644) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 122607894986760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 7969732111551181389844) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13758603397) (lf 864793393975787578) (lf 13758603397) (lf 13758603397)) (node (lf 1531963) (lf 131948912214060) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 1098983323445657636) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 765702103586127908) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210772) (lf 113259361976336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 680003) (lf 16107044948) (lf 680003) (lf 680003)) (node (lf 942181) (lf 945860937725395004) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9002812842170206535722) (lf 3293443) (lf 3293443))) (node (node (lf 270361) (lf 13690830872) (lf 270361) (lf 270361)) (node (lf 58829174300683) (lf 7896134315027861192776) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 81370839941128) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 9002983986652628320312) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 32439284424723) (lf 8855355975473992138780) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 134153237331976) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 9002812830075578630164) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 963880282359513160) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 963865983540953134) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1098983323579875366) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 7969840206738331500580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698373275) (lf 7600959357463881646096) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 7600923349557583544374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 107764958167108) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 882798992432857130) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 927851479636181016) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 7896134317226884448332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788190295175299116) (lf 93465468026888) (lf 13429788190295175299116) (lf 13429788190295175299116)) (node (lf 3227987) (lf 990895279094595644) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 14362001452) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1004413777510744084) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 846758100785922068) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 1080981569252753494) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472891) (lf 136351925076026) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369947) (lf 122606955855914) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 9002956954059747770404) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 9298086833846011674640) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 9150449853951027707962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 1004421477716131914) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 9002857882564526833714) (lf 3309863) (lf 3309863))) (node (node (lf 12282290311) (lf 117653516222488) (lf 12282290311) (lf 12282290311)) (node (lf 120960038027460) (lf 1080977167783460942) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 891816085010481160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 8117477228414757322822) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033385995) (lf 119857706909740) (lf 5033385995) (lf 5033385995)) (node (lf 9076653869361651826838) (lf 1116998268757737516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 860288694903832612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 972858890352525332) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85771907383428) (lf 8043483056850111528976) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 136352864600136) (lf 1564847) (lf 1564847)) (node (lf 139103053766861) (lf 1004410481391730744) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034753) (lf 7231970444888118886438) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 360472) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 927847081992372288) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 118760074444888) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 846777891995222072) (lf 3359035) (lf 3359035))) (node (node (lf 1053944579064422562) (lf 927827290380140572) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647185) (lf 1135039055815114836) (lf 647185) (lf 647185)) (node (lf 16577896691) (lf 111057654333448) (lf 16577896691) (lf 16577896691)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 7379562406379015110684) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 108864469516296) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 6789149498030877360148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112160656195722) (lf 981886984287633466) (lf 112160656195722) (lf 112160656195722)) (node (lf 94905178124558541550600218) (lf 1135026961187029036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426767385) (lf 1004400584578973734) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566557) (lf 6936804524210208047140) (lf 8389566557) (lf 8389566557))) (node (node (lf 3959660571) (lf 131951059927056) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 876579) (lf 122608163815484) (lf 876579) (lf 876579)) (node (lf 3178761) (lf 7453313361573549899818) (lf 3178761) (lf 3178761))) (node (node (lf 10805813393) (lf 14630469656) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 9298086864632337252424) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584178253) (lf 846766893925957640) (lf 7584178253) (lf 7584178253)) (node (lf 3162439) (lf 7969876248729490063420) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 1080953530431176720) (lf 1613957) (lf 1613957)) (node (lf 11289920815357227327522) (lf 981870486714220572) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672078421) (lf 860278798225293332) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 7453313349478921994260) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 927853684363739212) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 1135002771931168814) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733439179) (lf 1004403883382341674) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054572732) (lf 7748515306650433257508) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164982626875818004) (lf 8855337954478412857360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687883271) (lf 9150485880549023481910) (lf 56630687883271) (lf 56630687883271)) (node (lf 860261) (lf 909835989198389318) (lf 860261) (lf 860261)) (node (lf 3408159) (lf 909820590197129258) (lf 3408159) (lf 3408159))) (node (node (lf 10773348923200854310916) (lf 1080973869248479256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 630859) (lf 9298086866831360507980) (lf 630859) (lf 630859)) (node (lf 7584210991) (lf 97863514603528) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 891820485338775620) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 1116982328255512604) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 16912449580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617969311018801217558) (lf 1004421474092253204) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955257345633878072) (lf 7969876226739257507860) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 1117024657037197347) (lf 14161240211) (lf 14161240211)) (node (lf 138551351550138) (lf 113262583201856) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605853) (lf 891817741525762098) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 990882084955062308) (lf 2023663) (lf 2023663))) (node (node (lf 14832607389) (lf 9150548910053085855760) (lf 14832607389) (lf 14832607389)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 1098989372571549770) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 9002902918560800620594) (lf 3408175) (lf 3408175))) (node (node (lf 1368229) (lf 138546787287064) (lf 1368229) (lf 1368229)) (node (lf 131405532717255) (lf 8855419053356566134862) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969257) (lf 990895278289027080) (lf 8657969257) (lf 8657969257)) (node (lf 3514795) (lf 972888577166475338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1400971) (lf 11677491246) (lf 1400971) (lf 1400971)) (node (lf 66524816023607) (lf 109956800512044) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 891817740586237988) (lf 1777753) (lf 1777753)) (node (lf 8255332411) (lf 1098959680724336660) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 900799095143497744) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288241696) (lf 119860458373196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297944780) (lf 945860937456959544) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 846767996390572070) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 113254932512792) (lf 1237135) (lf 1237135)) (node (lf 7047028745) (lf 981890277923520576) (lf 7047028745) (lf 7047028745)) (node (lf 13282160193960349040712) (lf 120959097700444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 7969876246530466807864) (lf 3506491) (lf 3506491))) (node (node (lf 33538124898341) (lf 1080949679992438812) (lf 33538124898341) (lf 33538124898341)) (node (lf 925773) (lf 9298276025712291807322) (lf 925773) (lf 925773)) (node (lf 16577880275) (lf 990910671452045320) (lf 16577880275) (lf 16577880275)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 105563585773596) (lf 25841409253391) (lf 25841409253391)) (node (lf 925713) (lf 122606552645640) (lf 925713) (lf 925713)) (node (lf 9224480056519836713138) (lf 134148204068872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 13691543628) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058262908952) (lf 1080976068271767596) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8120901719) (lf 1004418176631062564) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 6789167521225479897124) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1134986279256424464) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 117661569302606) (lf 17248559293) (lf 17248559293)) (node (lf 1827031) (lf 1004423675531460664) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 9002893904764476096550) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 138546786959384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 918844280784126024) (lf 118760746303684) (lf 118760746303684)) (node (lf 909419) (lf 134155384815720) (lf 909419) (lf 909419)) (node (lf 3408193) (lf 7969903268128231079992) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1974447) (lf 7527172387765978988572) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 122609640030216) (lf 51133264076883) (lf 51133264076883)) (node (lf 136355885498596) (lf 6789167512429386874900) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301723147) (lf 963875884313002048) (lf 5301723147) (lf 5301723147)) (node (lf 138001394393259) (lf 11677630510) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354006221000) (lf 1004411579695415334) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 8117396144929766834212) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 7379562399781945344016) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 136355548954736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1004413780731969604) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7231970447087142141994) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 927841584031383576) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 1135017065582329928) (lf 129207314800843) (lf 129207314800843)) (node (lf 7583932461) (lf 828753594659684360) (lf 7583932461) (lf 7583932461)) (node (lf 3342663) (lf 891816087292264508) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 105564055535640) (lf 1006706695) (lf 1006706695)) (node (lf 133602945163411) (lf 12214255660) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 1004400583371014164) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 9002839851673342902292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 113260637093966) (lf 1204243) (lf 1204243)) (node (lf 35738221912093) (lf 12214501430) (lf 35738221912093) (lf 35738221912093)) (node (lf 8191345281055680184474) (lf 1004411579963850794) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 8117459195324550135844) (lf 1007727) (lf 1007727))) (node (node (lf 10537361557) (lf 8043699229632225706000) (lf 10537361557) (lf 10537361557)) (node (lf 113812943986823) (lf 9298086854736732602422) (lf 113812943986823) (lf 113812943986823)) (node (lf 827461) (lf 1004423676470984774) (lf 827461) (lf 827461)) (node (lf 3227941) (lf 6936804531906789441586) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199943) (lf 1080976068271767576) (lf 30239724199943) (lf 30239724199943)) (node (lf 630853) (lf 9150548943038434689100) (lf 630853) (lf 630853)) (node (lf 16175194319) (lf 909828284765110280) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143286557491204) (lf 105564055535660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107859607) (lf 927843783054671916) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1098983322371915796) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283577) (lf 909808495569223700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980732527781374738436) (lf 900799095143333904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532543) (lf 136352327729216) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 990896933328093234) (lf 6241755165) (lf 6241755165)) (node (lf 9445859000902036996286) (lf 7453250308979743342630) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 864776894657298456) (lf 221199) (lf 221199)) (node (lf 4899528713) (lf 8855337980866691924032) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 1004423677276291154) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 1098976173398753330) (lf 3277107) (lf 3277107))) (node (node (lf 32438747504683) (lf 1135039055815114776) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998018190) (lf 981902372551442516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 945863679390810120) (lf 1990771) (lf 1990771)) (node (lf 3309923) (lf 990907373722501202) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 11142328850567594819598) (lf 131951865233436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 105015306240008) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 7231862348601457147924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279621) (lf 16644333688) (lf 10537279621) (lf 10537279621)) (node (lf 16711622839) (lf 1135020364117164076) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1004423674189283364) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 7453250307880231714852) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 105562780467216) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 1585337443753328672) (lf 1099000916973879352) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3219847) (lf 972868785957175334) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 12482723864) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 9150503904843137646664) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 882786895388639240) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 9002956965054864048184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 10939293740) (lf 2483101701) (lf 2483101701)) (node (lf 16174817425) (lf 8855337961075482624028) (lf 16174817425) (lf 16174817425)) (node (lf 51132995625029) (lf 122610311200776) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 8117333085738890510356) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1135012670153392192) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 900815588623450158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978131) (lf 1004423674323501094) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719037) (lf 7305757420083579682852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 8855301925681393827856) (lf 14698111123) (lf 14698111123)) (node (lf 918844288368394372) (lf 9297996782744185028662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 1004421477313478724) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 8117414162626811232298) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 927847081589604376) (lf 1351843) (lf 1351843)) (node (lf 8043708269824413548682) (lf 9150666034429723279432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594113032236) (lf 846770192460890120) (lf 13429788193594113032236) (lf 13429788193594113032236)) (node (lf 3211601) (lf 8117540273311982485564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617368583) (lf 85766403620892) (lf 2617368583) (lf 2617368583)) (node (lf 1089973376418857106) (lf 13690830892) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 1004410478975811604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305946681) (lf 7748479269057321205780) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 131952334995540) (lf 10134659219) (lf 10134659219)) (node (lf 11658900734477227884572) (lf 109963645616186) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1810525) (lf 990896932791222314) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 7969939285930133831716) (lf 2105583) (lf 2105583))) (node (node (lf 10805813397) (lf 927820693713305616) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 7527136375461634375738) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 1099000917913403462) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 7969840214434912895026) (lf 3162407) (lf 3162407))) (node (node (lf 12282355879) (lf 1080977167783411736) (lf 12282355879) (lf 12282355879)) (node (lf 13758980293) (lf 9298276018015710412876) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 101162049536008) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 990899677141106756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885804043) (lf 113260637044780) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 918839882200645676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 860280998322323492) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 945837292588253204) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581247) (lf 13422461000) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 1098983324385181746) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 6936804525309719674918) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 1080949679992307736) (lf 1319063) (lf 1319063)) (node (lf 7047028805) (lf 8855355995265201438784) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 7748479288848530505784) (lf 3506487) (lf 3506487))) (node (node (lf 90068884532266470469812234) (lf 864776894657429532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231057) (lf 1117012562409111636) (lf 5302231057) (lf 5302231057)) (node (lf 8255332435) (lf 1098986069003108360) (lf 8255332435) (lf 8255332435)) (node (lf 3228009) (lf 1098997064119681112) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 7379535384781250838556) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 105015977410568) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 8117306064141126238228) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85771571773572) (lf 900822190994817082) (lf 85771571773572) (lf 85771571773572)) (node (lf 33539064487979) (lf 136347495596076) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 1099000915631702052) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 6936777502612443775012) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 9664364560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1614019) (lf 16643981396) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 972882535489667132) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 6936804527508742930474) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 13825064984) (lf 4362346513) (lf 4362346513)) (node (lf 58829979607051) (lf 8043708267617806041160) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250155) (lf 1098959680723648520) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 9003002001051137835064) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 4630814725) (lf 4630814725)) (node (lf 63225878470707) (lf 9298077833243826683932) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 134155384815624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 963880284506996808) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 981880382318870574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388745191374922) (lf 1099000915765919782) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606975676) (lf 8117414159328276348964) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 900799095949033488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 122608700686404) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 7453376411968333201450) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 109956800512024) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8043708269816829296716) (lf 1679437) (lf 1679437)) (node (lf 13429788193593710182444) (lf 828760191729549320) (lf 13429788193593710182444) (lf 13429788193593710182444)) (node (lf 3277139) (lf 9003002003250161090620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 89620667334684) (lf 13355835527) (lf 13355835527)) (node (lf 31339772698647) (lf 14630469676) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 945860935041040404) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950812216) (lf 9002857866071852417044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 1080983768276009050) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241869853) (lf 1098983323848310826) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 8117540260117842952228) (lf 2056431) (lf 2056431))) (node (node (lf 12684861589) (lf 981863889644453904) (lf 12684861589) (lf 12684861589)) (node (lf 8486466154191170060422) (lf 9298023806540972556346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134155788124324) (lf 1004423676739420234) (lf 134155788124324) (lf 134155788124324)) (node (lf 3162411) (lf 7969876243231931924530) (lf 3162411) (lf 3162411))) (node (node (lf 15503646887) (lf 119852807913496) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1117005965339295822) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 909830483788398600) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 909835983359918150) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 131952334995500) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 1135012667535654956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 860290893927120932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410180837560) (lf 9002983966861419020308) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10470203524) (lf 9664036880) (lf 10470203524) (lf 10470203524)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 121510733389981) (lf 1004411580903374904) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056881) (lf 7305757421183091310630) (lf 1056881) (lf 1056881))) (node (node (lf 1269903) (lf 105557411594264) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 8855365002464456196160) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 122610042863704) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 9002857885863061717048) (lf 3391803) (lf 3391803))) (node (node (lf 1053937981793255562) (lf 85767544471580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948817) (lf 1135043453861691476) (lf 7583948817) (lf 7583948817)) (node (lf 16846332147) (lf 972892974139195400) (lf 16846332147) (lf 16846332147)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 7600923335263932383260) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380672499858) (lf 122608834625544) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 6936723450620822208532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112160656146564) (lf 1080966176089964602) (lf 112160656146564) (lf 112160656146564)) (node (lf 103916399648939) (lf 1135039055815114796) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 860288695038050342) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566525) (lf 7231952429390097743908) (lf 8389566525) (lf 8389566525))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1098983325056270396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7969822195638356869162) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 16107044888) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 963880277192114248) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389484621) (lf 882795691481792520) (lf 8389484621) (lf 8389484621)) (node (lf 3211591) (lf 8117450201319434911804) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 89620666875928) (lf 11074183301) (lf 11074183301)) (node (lf 11289920813158002606098) (lf 1134992876326518812) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133264076821) (lf 1004393986301149204) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 7748461254658811691028) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1080976071694614604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 102266795671606) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139083) (lf 860290894329774122) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 7969876235535350530084) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280084) (lf 9150485859658302554128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 7600977392753112088630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 9002920928561263624234) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069256880132) (lf 1117002666804314136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 981896874993287244) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 1098976173398310920) (lf 7449731119) (lf 7449731119)) (node (lf 3490133) (lf 909834883848290372) (lf 3490133) (lf 3490133)))) (node (node (node (lf 891803995751956615) (lf 1134996726765027356) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93696104730989123407757334) (lf 837769590141796396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 990896931314827284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775554777) (lf 8117450179329202356244) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161436819) (lf 1135039058432458864) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730652) (lf 12885590080) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241820749) (lf 1004411580500721714) (lf 6241820749) (lf 6241820749)) (node (lf 2023647) (lf 9003001990056021557284) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939732) (lf 9298239956233342550032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259987013) (lf 7527172407557188288576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1099000918181838922) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 909824988243640370) (lf 3457327) (lf 3457327))) (node (node (lf 12416508069) (lf 1080981565829988376) (lf 12416508069) (lf 12416508069)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 925801) (lf 103361072824328) (lf 925801) (lf 925801)) (node (lf 3539297) (lf 990902975675990090) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1663115) (lf 12215148598) (lf 1663115) (lf 1663115)) (node (lf 66524279136281) (lf 1080973869248479276) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973401685) (lf 1004411579561197604) (lf 5973401685) (lf 5973401685)) (node (lf 8255266907) (lf 6272640672762163413028) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 918813493921415184) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 131955086458956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510666272924) (lf 1004418177973239864) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 9002857875967457067046) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 5637505048) (lf 1564823) (lf 1564823)) (node (lf 57730333745161) (lf 9298140903429819285568) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 122610311299164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 8117450199120411656248) (lf 3522875) (lf 3522875))) (node (node (lf 3020251173) (lf 1116978477548273692) (lf 3020251173) (lf 3020251173)) (node (lf 630801) (lf 14966128703) (lf 630801) (lf 630801)) (node (lf 16577880243) (lf 118754235842568) (lf 16577880243) (lf 16577880243)) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 61026049810471) (lf 109961632350236) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716463577138528272) (lf 105014500835336) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2007157) (lf 6272631656766815633428) (lf 2007157) (lf 2007157))) (node (node (lf 10537279627) (lf 14630469667) (lf 10537279627) (lf 10537279627)) (node (lf 1405189058732695576) (lf 1135019264605519916) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 5973401625) (lf 972882533879054372) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 6936741473815424745508) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 783705505637187600) (lf 14429905047) (lf 14429905047)) (node (lf 12953526433) (lf 119860592590926) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 105015709335608) (lf 1827023) (lf 1827023)) (node (lf 1157563659344281792) (lf 7969885243834116915238) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 2214830105) (lf 95663149137944) (lf 2214830105) (lf 2214830105)) (node (lf 14497161414) (lf 7896125307828606435400) (lf 14497161414) (lf 14497161414)) (node (lf 876619) (lf 738671705165299720) (lf 876619) (lf 876619)) (node (lf 3440961) (lf 909828286778523704) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581201) (lf 7600959364060951412764) (lf 1581201) (lf 1581201)) (node (lf 48933972369477) (lf 118760074313736) (lf 48933972369477) (lf 48933972369477)) (node (lf 138554908754148) (lf 6936741465019331723284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239495) (lf 981890282822516800) (lf 3154239495) (lf 3154239495)) (node (lf 102816351084699) (lf 131953073193006) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776136) (lf 1004413778718703654) (lf 16644776136) (lf 16644776136)) (node (lf 139105067245757) (lf 828752498369429540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 7527136352371890192400) (lf 12550643867) (lf 12550643867)) (node (lf 125907840344261) (lf 138554572243056) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 945863686705791044) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 7305757423382114566186) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 8855401035659521736776) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389435437) (lf 846767993437601800) (lf 8389435437) (lf 8389435437)) (node (lf 3162443) (lf 8117477222917199183932) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 10939432984) (lf 1543577607) (lf 1543577607)) (node (lf 837769598262853778) (lf 12482723884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 1004403881905946644) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 7231970434992514236436) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311917) (lf 131953610063926) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 909832139498405930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899582) (lf 891802893152731172) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12684861595) (lf 8855355968876922372112) (lf 12684861595) (lf 12684861595)) (node (lf 127008023060679) (lf 9150666024534118629430) (lf 127008023060679) (lf 127008023060679)) (node (lf 827429) (lf 108864469794886) (lf 827429) (lf 827429)) (node (lf 3260709) (lf 7969822200036403380274) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 1117004865827602456) (lf 56628540203047) (lf 56628540203047)) (node (lf 761933) (lf 8855419052257054507084) (lf 761933) (lf 761933)) (node (lf 16175194287) (lf 945857082320945160) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 8117540277710028996676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143287027277830) (lf 105557613084716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 135802102669463) (lf 1080966172666970156) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1099000914557960212) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 9002920916466635718676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981044251920580612) (lf 918813493921251344) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516155) (lf 138551351017536) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 1004423675128807474) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 765703203097755686) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 900805692213133336) (lf 188431) (lf 188431)) (node (lf 57730333745223) (lf 9150485886046581620800) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 115461539561554) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 7231970454783723536440) (lf 3326259) (lf 3326259))) (node (node (lf 32438747488267) (lf 783712100156801052) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 1080981565829988436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 972885277557686280) (lf 7852679251) (lf 7852679251)) (node (lf 3342691) (lf 9003002015344788996178) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 63228026200147) (lf 122607492284424) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 7453223277486374420500) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13758505093) (lf 16644595832) (lf 13758505093) (lf 13758505093)) (node (lf 16711688377) (lf 117653516222508) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 105014367158308) (lf 5973385241) (lf 5973385241)) (node (lf 16846250203) (lf 7969759141945038684196) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 109960827043856) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 14362001492) (lf 581699) (lf 581699)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 9002983976757023670310) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 12885426200) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 9298077857433082495048) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 945837291111350280) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 8117540271112959230008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 102265520676922) (lf 4630585349) (lf 4630585349)) (node (lf 131954281660560) (lf 7600977378459460927516) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 12818645000) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 765693307493105684) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 918844286085726280) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 918829987132964910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278171) (lf 105014501376038) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224522429) (lf 7453331372673524531236) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 9150449830861283524624) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 990899682979577924) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 846770195413827626) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 1080969471201902616) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 9298239987019668127816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734147099646853164) (lf 882798990016725000) (lf 13429734147099646853164) (lf 13429734147099646853164)) (node (lf 3244369) (lf 972880880585080892) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (node (lf 8929061901273685835922) (lf 13825065004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400518164) (lf 1004411578487455764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926621024313) (lf 7969840197942238478356) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10403094675) (lf 136347495596067) (lf 10403094675) (lf 10403094675)) (node (lf 11658900736126696652828) (lf 12482936890) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6241869909) (lf 1004423674591936554) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 8117513238520078680100) (lf 2105567) (lf 2105567))) (node (node (lf 12684894365) (lf 8855364976076177129488) (lf 12684894365) (lf 12684894365)) (node (lf 8486466157489772093634) (lf 7600923351756606799930) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 945866985240674378) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 8117414167024857743410) (lf 3211559) (lf 3211559))) (node (node (lf 11745419399) (lf 1117005965339246616) (lf 11745419399) (lf 11745419399)) (node (lf 14832738507) (lf 963883575726997582) (lf 14832738507) (lf 14832738507)) (node (lf 16040911023) (lf 1098979471933243400) (lf 16040911023) (lf 16040911023)) (node (lf 3244381) (lf 9003002007648207601732) (lf 3244381) (lf 3244381)))) (node (node (node (lf 5033287691) (lf 10939433004) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 927847081589604396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 860285396368900132) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 9002956945263654748180) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10470203538) (lf 702640709660016656) (lf 10470203538) (lf 10470203538)) (node (lf 1564859) (lf 119860189937736) (lf 1564859) (lf 1564859)) (node (lf 68725718491165) (lf 1004406083345154104) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 7969822193439333613606) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 1134992876326060056) (lf 1319055) (lf 1319055)) (node (lf 4899512329) (lf 9150503900445091135552) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720617126) (lf 990910678095855704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211577) (lf 7969840217733447778360) (lf 3211577) (lf 3211577))) (node (node (lf 129204361715851) (lf 900805692213264412) (lf 129204361715851) (lf 129204361715851)) (node (lf 647241) (lf 1135026961187029076) (lf 647241) (lf 647241)) (node (lf 8255332403) (lf 972886377069330440) (lf 8255332403) (lf 8255332403)) (node (lf 3260777) (lf 1098999263142936668) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 107764957872136) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 738671709728833556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 918820095555354756) (lf 918836589504331834) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 32439015923739) (lf 138546787287084) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 860280998456541222) (lf 5973286937) (lf 5973286937)) (node (lf 8389615733) (lf 801730900605157412) (lf 8389615733) (lf 8389615733))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 16912449620) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1004423675799896124) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 7231952432688632627242) (lf 3326211) (lf 3326211))) (node (node (lf 270353) (lf 688152) (lf 270353) (lf 270353)) (node (lf 99740291233317385855918146) (lf 8855365006862502707272) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15772246187) (lf 765702099425329160) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1098979471933636664) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 864780748316999696) (lf 1220741) (lf 1220741)) (node (lf 63225878437907) (lf 927827290783072284) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158293) (lf 860277698713649172) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 1080973872671359048) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 1080959575597416494) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191374874) (lf 860285396771553322) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872513900345000124) (lf 846766896878944292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 7896107262643771342864) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 7527172402059630149686) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 1098986074036666436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 8117459198623085019178) (lf 3490077) (lf 3490077))) (node (node (lf 1315075282931302404) (lf 963880277192015896) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5167996997) (lf 8855365009061525962828) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 846774590507466760) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 1098981670956892220) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 981874339434151964) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 16107044908) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 1004418175557320724) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643491687329514818043960) (lf 7305793440084505690132) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 1117012565295038554) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472861) (lf 109964048269376) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294557) (lf 1099000916034355242) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 972867686445547556) (lf 2056415) (lf 2056415))) (node (node (lf 14832345237) (lf 1080943082922999824) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 918836584202731578) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 111063493050442) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 882803390479368242) (lf 3244331) (lf 3244331))) (node (node (lf 15503515783) (lf 131948912214040) (lf 15503515783) (lf 15503515783)) (node (lf 5302214727) (lf 1135020364117213262) (lf 5302214727) (lf 5302214727)) (node (lf 7584211049) (lf 945859281344233480) (lf 7584211049) (lf 7584211049)) (node (lf 3440993) (lf 972886378143219782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171595) (lf 136350381572140) (lf 1171595) (lf 1171595)) (node (lf 1515577) (lf 918844280247222316) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 882810541331480612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 990873288862040084) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 837748699420786704) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 113263388508236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103053766813) (lf 909832140437930040) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 7969840207837843128358) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 109955994976280) (lf 1564827) (lf 1564827)) (node (lf 7047159881) (lf 9150512907644345892928) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 1098997069152944216) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440955) (lf 7453367412465659838520) (lf 3440955) (lf 3440955))) (node (node (lf 1053944578863022218) (lf 963856087935975452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 630857) (lf 8855419057754612645974) (lf 630857) (lf 630857)) (node (lf 16443662547) (lf 990907372917112840) (lf 16443662547) (lf 16443662547)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 111063492804616) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 7231871355800711905300) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112160656195716) (lf 918839888039215168) (lf 112160656195716) (lf 112160656195716)) (node (lf 103916399648923) (lf 102266258800686) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354006221000) (lf 1004403883113906214) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 7305739405685070168100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127819) (lf 138548129792016) (lf 6107127819) (lf 6107127819)) (node (lf 97926681115943860034904130) (lf 131956025983066) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1099000917242314812) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 8117396148228301717546) (lf 3260681) (lf 3260681))) (node (node (lf 12953329809) (lf 16643981336) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 981894675970031688) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584129069) (lf 891802890870751240) (lf 7584129069) (lf 7584129069)) (node (lf 3227975) (lf 882808888037507132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 10939105304) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357025861650) (lf 8855419025868775440412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327403610181) (lf 860280997248581652) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 7969822183543728963604) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1080976068271767619) (lf 1187857) (lf 1187857)) (node (lf 33539064438813) (lf 105565330604086) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855819) (lf 882810541734133802) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 8117450188125295378468) (lf 1056891) (lf 1056891))) (node (node (lf 10478164998020239958042) (lf 9298059812248247402512) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821732469624815622) (lf 9150503894947532996662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 945864786217418822) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8117540263416377835562) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 927853678659469336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996997) (lf 1080976068271833164) (lf 5167996997) (lf 5167996997)) (node (lf 110620845065368920025317422) (lf 846777889042399240) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408215) (lf 7969939303522319876164) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852274697) (lf 1335340) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107957927) (lf 1135007169977434156) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713690646) (lf 1004423673115541524) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554745) (lf 882786897804951572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 9663873040) (lf 1220629) (lf 1220629)) (node (lf 138551150198940) (lf 117660629778496) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369941) (lf 945860937054306354) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 1098968476817358884) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 9298275985030361579536) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 7600959383852160712768) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 972892981051457618) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 8117540267814424346674) (lf 3506479) (lf 3506479))) (node (node (lf 1515687) (lf 1117010363385823256) (lf 1515687) (lf 1515687)) (node (lf 1071978770998051014) (lf 9150666037728258162766) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1056881) (lf 1098981670956531720) (lf 1056881) (lf 1056881)) (node (lf 3162467) (lf 1098989367538286666) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023577) (lf 1135017065582231596) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882133) (lf 909832139095752740) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255266875) (lf 6936723459416915230756) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 927820693310373904) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 136353133035596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138553297944732) (lf 972882535221231672) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 7748515307749944885286) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 117653515894808) (lf 1826967) (lf 1826967)) (node (lf 119310502125765) (lf 9150666030031676768320) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044872) (lf 1098999268176199772) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277117) (lf 882806689014251576) (lf 3277117) (lf 3277117))) (node (node (lf 4094009387) (lf 1134992876326191132) (lf 4094009387) (lf 4094009387)) (node (lf 7583932433) (lf 105013292728328) (lf 7583932433) (lf 7583932433)) (node (lf 16846315731) (lf 1098997064119549960) (lf 16846315731) (lf 16846315731)) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p29657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1432849c6ff0d71424637682faa11f0c842d0857aa11b0c341e285450641422e81d86fb0dc9422618b85070a0a0d5a843c10d0886039a3b0c8190ec142162a18ec2a1030374211425b85d2096a83fc5250f211fe617287f8a0fb00bc1905079862e015405d8356848b009c807824504e141be03e83aca0cb04a409283aca0c71414808802702460612830c40507e2250282fc7830eb3208c3ac50558faa1cce40f8732a0771a143418536813f163c2e9409b8136005404f503780fa0eba7a3c68709ee1ae21f1c50701760f8a460c07d076122fe3c487d98fb61f623fcc19905fd1fae01b9035004d1ede2e086e48f37180c06e824a8e9b17cc29b86350c491c7622580c701d106f62a081bc8e2b158c028833e8e1f06ec304c0630ae31d0c292c81b0e3906fe10081be897f3e442b881e31b9215c475185250a72182438a81bb0e8a1c3c3fc84bf1f0a41947c9874d0d2a1a6c34e8f8f1ede0f440ad85008e9b161c2ee85ac8e2b149c29081fd20aa40dc78e46099b9215c475181a50a4a14e430481bc8e17055407546099b923dec1ba90650a4a12fc7c283111f2614e43a487150f2e0c8419183bd089618247c78e3f00b600dc0ab907901d918266e485711d46149429c870d0e161822386c1a50e8206f2304cdc91f06012c7bd83750a4a12fc7c283110f360f5c81145719b92154c7bd83750a4a12fc7c283110a720efc19087930e1e1fe42c386090ae216aa304c53920ca3e4c6e48525097e3e142a98f7b06ea0c441df83210f1e1c2c3ef87910e1a1fac82f81a70aba41fc304857c8ceb1a2437246718cea1b2c338471982b602722b8c7b71b92154c7bd83750a4a12fc7c283110a720efc190878f0e161f7c3a690651f26149c29181db0e323bbc2b88049039641fc12885e920fa092c7a347b7834e417a38cc5391b92149425f8f850622154c7bd8375077e0c843c8870d0fd641842be4525805e00b48378f7a897f01f48328f930a4a148438c830d06263dec7c483cd076212ec25f8f8f0d360f1c2ee88c1117e1eb637e86b28e3314e481d8f7b0aa63a8c1e6803b20b61d2c38c87b70f59416e0d281bc8f5b17746e4837b0a4a148403e83af07aa0ec425490651f2614e429387430e1a1eb43f5857b0a2e156c2ae8f831dde016c01380c520b60f1c7c784bb1f12105421b8e3f02ae027282dc407017e0262823d0710e8940ee03e8dc920ca3e4c29c85250a420dd483187910f261c3438787eb0ff2411c7c7905b07620ed434d85dd207616aa82dd04720ca3e4c82d8dc906ea0c747c78f930d360e242ee8ba517421bf434386b2a08f41947c9905b00fa37241ba90630f221c3438e878f0e161ec418e9081095212ec8238f891c7e179c20a800b018a421401b8157012e02fc031508589ea1554841c03d01e5420603e85250a420f3c1d8505b889611142198e3f1f1e3e24069905aa0c714e4292852106420c8c1da84450866418c1d8505b8a4a148c219905aa0ff0c442c3851ca0fb179c2f48f8901ba3d1a83dc5870b5d41e606287490e2a1e5c3a0870b0f620c348328f930a7203440698f471f1217a4219841306461144292851f06b20d741aa8f82a0ef02540a2814d030941d619085b320e71e4c838c80d0ff141be2a98ea2a0db1a7430b506b8bba15ea832d0650aa23a8c2a78f7b006a069429c81bca0d307f40dd50678f2e1c543a481baa0cb1d2438a87970aa23a8c2a78f7b006a0c3429c9065078a0c82832c54f20af415c7bd50639f1e12ec7c447118e22201c30b50618aba417e0ed8eeea0bb190c08382708f4f1e9c38587410375416e7c484bb084141663c9870f0ff217742d7505786da3e4282ac1fd00f63c72829c5330a4641461e88332a09f1804349824ca09b10dc06480e8a097190c0838474a09306340b4850d0e72208c3e95047895212ec7c483130bce032420a50458e8e1c9e4008726a08703ec31681150cb2410639787db102940f617480f90c5e097432c87691046203a07ac687098d03be07a801701dd16d603d809480130eec00445b1863240f2288c5b50a2216c281fc587078216ca81ec597010a0eba81dc5150af540e603d9037841e07d281ac0cf019a0612819c76110322012003c55d000e15f4814d0290e990f8e2e883e29d2307fc74846bd9d1a07fc757432d862a0cb235dc6bb0d921af280fc059004d401e0d9900680130024001901ea037141c1f147a38fa21e8a3aad01b0ea940c640c87a6a05f0c54199502d8e161e6a003c007000215740e4502b8f3640a640c87e8a0330c5480c502790321d523d4c79d0f5107ae00380030b1207aa3dac7110f69409600480012047156c19e50218e1a1faa3b2c7110ec91e76386879ca03f161c1cc4331862a0cc280ec7a7203720643fa474f90361d3a80cc54f06651d8e40c874c8eaf1d8c4068756a02f06b40e050158aba15f2809c0d301e540460808105004d403e08180ff004d40363438129098d402e281839d07c50bf617282fc8c53034412546238c52148c3115009891e123423e89dea00f03442fc824a978b271c2438bc4a00b049409483b0a007097c14841bb834a06ea121c1af0a56090c0ec50018da21b2409382b09fff17747b94ffd880a24c27fdc3fd12753fe636886cf1fef014c02b81849fe300ec7f84ff5806e03ca7f9c427087239aa7f8c3cd0665) (ReplayFast.packedGroup 6 0x42c457282b720fa29ca881c39d09914406247899ea1ff0e741f150fd873a43ee0998693099143e6070813ca0fb41f44cf50f7831643d637b82fca1e71b1414d50f18b6e082a873c6f905f9430682a813ea163138458a50ab80fa027284fc3e907f62c2c59280b10b8a08b41f28ae50682439c539472f8e5e1e2284ac7b50f29424633b84b6a11f20043ea50878f2e1cf283bd077163941f62478b14a0ef11f458a507582d21f92821c54921bd40f62e285e2a0730d0423b502381ba180c1264ac98026007407948298a76423a413c5490e19209601b9076848b0bc41224823861a41d2410c36921611c3e016870e903f1224821481d9dfe430240dc02b210d20663789094902709f481e480d805e2b223dbc6850f6d201e17590aa90070b9484847db861a427a3e8c30d20f91f2e1879022837b06940de471d80661c723c6c1b1207108e60d58238836f06940db42ff85ca0bfa105c2eb041507b60d481ec867f0c3c19f425d85d209720e5c1a7039507260d381c8841b0bac106439986220e620dcc1a5037108fe0d5823e847706ac11d42fb85ca0bea17cc2e505f10bde17282f686430c34190431f861a0c7a192c30d0649104e1898412867b0c3c19e47398f1a1ce23c5c78d0f151df63c6877c82d31f6c0b447bd8fb61ef239bc7db0e6d1e063ed87ca8e5f1f6c39740118f0200423a5c7810e951c8e3c087228ecf1e043b347138fa21c4a3aec8030eb91eee40987ba8f83204c3e04801903e20723e3c81f0f8d1ee640f87b88eeb207c3ba47e390461f8a38bc8230e2d1f1641187c48ee7208c3b9476990461da23ffc801100d1dfe400877e8ee320043b847cf901a1f3a3d7c80d0f5d1eae40687aa8b7f206c2df476f90361dba3efc8190fbd1c2640c87088f6320643d846c790521b1a3f3c8250d8d1f9641386c68fc7208436345bf8ffe16fa28ec7e30a391f863f0851c8fbf1f7c28e473f8fce147239ec7e50a3905a639e81688e731cfc0b447178e7205a2008c71700211c4e38980108e131c2400841bf834a150c0df429b85ce0a6a1cdc31107350e5e1888396882b0c4c20a4ff388823fca86ec1b121b943560cc90d4a1930bbc86440f58a0603d285ac2ed2169414618a905086670c541994df785de37da85ec31b21791fe637c87f8a1431634850506586324192837c31920dd4206301908091830c64460504f8366413a81bc319206d1c561878714a0a700ec829500d89ee403210fc2f3043d0f9e28383e683e306c40f841f5836207d20f9c1b103e53fc618c8ff0865f0c5419744c38a06130a195c31506550ece18c83b2875b0c641d643ab86320eaa314c1b30c510f8628383e087bf141c1ef43e58a0e0f92137c2f104dd09ce178827284eb0bc413a441b8636106a15ac2ef05690abe17782ae855b0bbc15641d9835e07620fbc1b103ed091e0d98246849706cc12544238636108a20ec31b08390d5618b835488f3141423c44778a0a11da23ac50508e909b6178826c84e30bc4138424f8366093a124c1b3049109360d9824c83f306c40fc4357862e0d5a1a9c31706a50d3e18b834e86a30c5c1a843af86320eba1d8c3190761108618d842088e3141423844738a0a11ca185c2ed061543be2e2900a8997140c26544c78a06131a262c5030989132628184c8a00b0c6480250d9862e436285cc31b2171429e0d890a6a0971414825479b83661e6a82ec2f120b943b601f9018a1d7056407750e982261f5c396c8130e591cee39d8168a1cf121c58e50e580660c8a871c52b0c411db63b687c38fb61f0a3b5c8130ed543860298184a1bf185419187971011387e0638a2096a7387c5a950dd842201fc0fa50db8e52202286cc05b0ada0d5a86bc0b70166009a191c30d0645435637c850ca0c30fec8304eff9dfe10a4221843f1cb13bfe77f84370866396a77fce6908963efa710c68709ee1ada20fc31b083d387e70f8e2108963bfa70fc4370866387a869c2c521a3138453950cf886e3f02539c19914e5433609086812197102c25b50c98d120aba85bd0b71d7638342188ebe893f141424f50c78b86170429b50c58fae20464098810a1870634270850ca18339847e5842b1f893c2e73c8fcf086a3f9a534c6cb0da61aca510c30d0066039c84c8322883f180c20f4a1994d2288450c82b913f93c16282863f068e11da5a9ce231e1610d4782441f81ba107a539c6f90a1a22fc17e4a6996a629cc15d8a68a17f00dc2da505180764142158c2ef05610cce0208332a17b034c21050bb8a0a128a85cc5030a0a106a2b5c56b0ace1b9211ec1ab04792d4e15f82c516a537ee18d80d3083d37de34482b09beb37d46fb842b1bf537d621e84311be942de85b8e11085a385285bc447086a3b3a3dbc6fd0f6d42d637f830aa1670c6c20f50b18ab6012c2be90af80ca42b63f887218fa21c82855c0a104190ace17782b2a1530bbc34482b2a14f165c04281f6838306b42a881c0a14b14fc2be45cb8b9e172c29b4fb9a14a3f241b48fb8a14b0dd41af8fd695930dd429f83229317262c8528abf04fe2b22852c27904fa2b924c5c99f131609ec4c750a38da61b2433950a1835201d40f6509d835a427284fc54506491e5e3e887968e531f44394509d8072070284dc6b10c4542663cc872b8f021caa84bd097089210c46fc50979bee10dc7015095891a)) (q (ReplayFast.packedGroup 6 0xbb484e82d90aa246f60ad86b2996717e41244c97992e46f465982ef0db21b4417691bf19421ad434e8ae714220aec56a51bf992e326617782ed05b1325e8de82f105de2bfc64c8caf18d200f436c86d105e60bb480b852103e6325c8df81590d660b6a8dfccb30db20bbc3688ca10d6a1a7414a8ad4a37b32bc63491b1807a07028cad19520b546b617882ed2337199c148476d82ae3fd212ec76d04b932be60391ad195e15048cd82f105da00b40de8743204246c41ac91bb8bba16028dcca0514060af450851b785de0bb416d51b580f607c28d9c0e7208a06f28d8c647052146b68d68c06a35f0da42ad804b067d46b665786e30da2178c1bd85dd15e146ae07391a9a08a416a8d3c35d0ab642928d2c5e323470bcc176822ea34311846fd519f8be2032c209519d81a603c28cdc1b503c52b06560899104f22b5a8ccc6d10dbe19b28cbc1bb232b18543ff8746a32717a430a51878bee42f249dc489230d24ce49d840507e224ca49dc93b07e62e5a8c8c41908f144ee300913aa31f01942b8905aa03f061406b901ea31b04cc34984c68d471bac351425d8c6203f412e518b8596079483e518989ce04fa8c3c0fb0c5a11724bdc3f112f5458e34d8fb28fd701ec0d887ea9733458c20083f11731461620083ef1471460e1f88a2ca303063408e84d5218343042864a0f831a283a8bdc27d01f218bc12e5175a2ea276424589bc975345ec5d4517f953613544ff517b892e45ea8bec10708f125be269896e822b064c08a4ba9a2fa2ea424c89b6a2fb121424389bca2f7125424189dea2f318b432a40db89322f1206bc0db01ae06128bbc497091e2e8a8bac495091a26d28b9c4e309ca137451e495187fa0fa44a8517185de049c0c25159817217148ac516f824e0aca8b6c129074613228b4c4df091e29ca8a4c2432291458e5d683ef17bd44d689a8786a2a307d42e49162a28f174405d83e4a28b0ae4887c1e5221d44ae14d912b05f9439e0cc81e505721a0409090e7225b0a6c895c7750f09447e4008320a23b0b548a351018332439a49ed10112a20fbc49e510188060fcc5cc509f87d20ff41fb89329bef049c6fb508f8bf2450283bc5f90c49283e08d868109aa0a6c507813e962b2c540968246965301240e54b158f362c541244b258b2a07da58ec6d30c7a190c6fd84c6962b18042634b0b81fe09b2572c4df03262b9257fc0d1048d2bce083847695cb123c351c50d211e1a8a569c131099129661ce86c90d9a13240ba901a941f1cdc3bd499f806e025248ec11d096d223e0ba84c8911b40843f048018afa1ade8108790896b2004447888d141e12d458e899f15e624740cd822d164a2b9458585070162296416382b916522b4c37e82ef0d6d2bce57f8af316512bfe58a8b1c95e72c748a2899f963a267c5928b0b15e6457c5944af3933e41dc57f84e307ee427c5795077a23a267a592ca0f07d244b24cfcb1d123a267c5948b158dfa44aa4cfc91d032e447c57290e70f121f644cf8b1509be2c8624790d4963b2c94202891d141e0fec89644b5941e13348808aff22d224748b6822d15ca41dc8a88b2909ee2c8458a83f707d2066437c8af3161602c42e2901b07ca0e2c19a8341163a102c23e850d0fae1f4c3e087c508b21b0c25a5077a2da45a448e822d15ca440457f84cd07d22c2c05885c507ca0fdc539907715e545b68808aff07f62c928b4d10107fa2bfa8a2ca59058e4512880d11d220145461169150a23b02445075101a202283c88e84f91652454657282c714b1440658a84cd2202283c27c8b2922d245428b5cfb11c9e112c7cd51698b4629628b3c2c5229d4406572910114e54596396878705fd283e58a8a0f223e2b9488090d314b1458e2cb901aa2c315a41aa509fa13e267a881c6872205457e37e903ca2bb0d141f0515b8a4214bc312511183ea07c42cb9110a2b30d141f251578d72455636a85e2a2a7038409d515184522c928a7c2fd027e453639b8788a287449419146b7824e1a240c282b102ba021c04691430d6d452e0469062824b048c0928026a29309a41255147824e42a28a2c22915c9450e8079006a283153c312513f8d961b4c35c513d8c761b9289dc5fd0dc944e62de820aa26700f480b512f8afa44368108742a21716540fc51078592441a83ec11b0cf20a6a554c54f06612006897822b123a44bc83e82b7032e100c1f983fd15e62c2c57f822915ca439c3c487830f0a1e043b9880122162ca427c8aa8a21744bc114907d0d2a0b6c0939133221644bc2e2822915ca1be415b84d3221944ce89785c504522b9437c82b7099a44365398b15221a11f41ef834116392aa683e8a5905aa2b4c89782b722662c84112868102422aa489bc1e5053544d63e0845ea25f44bc59251338d0e44c60949102a25f41f420283fb123a44b60488afea24340843fb507da24241f4592822b0dfa2474895c3f3207a2c2a83ec405123a089c83e512980760cb2893d05b224b1d2c3cc5123a01e09ca890c2e1223f089c88ec229123a1014592511b8d26132a88cc63101fa117a88bc5230495445601b8096a2271f14398511182661322887c1210d020a6a879c7590ee643cc105510d87160e745908677096a1a8c2148b14a0ef0d0483b510b96421a4c88151098b8e178a883c6ed05f9441609484c8a16315b41aa507d941e) (ReplayFast.packedGroup 6 0xf3463f858707ae01d43e592078f520e62902c013066147ee4c691fb03b6323a8fdc53f07160ed44c691d524020c843c890210f321c8c3c7902d03b631ec60191eb8096156c8f551f9931a47541ba835f1a8d47de01891d917fd47ce2fb90b290471a6c41151f18d4240fa8edd05b224a0c826a5c0351a952d9e0aa809c965f2cbc13e8b66a39f14bc0fc5143805e0c8c83f8062871726340ed838aa24f00bc3cc87910e464084032827d2149421e323898a99bf0bbc17882f303e6473c0f8438b99be0e2c820d0410a8214fc63b50419a661534647438b99be0e2c4c6503781961c2270fd0410225352e0178c029a7f112c70f45b9806a16e482d4cdb80960192305c0310216463a2cec52f0c41166e009801d01e10e2e6a591d5071634846998c770ab6305c1b4802d20b61d0c810857d0c96077c678438b9a9647542ce85e9206e166c63d91f723aa0e2c9028c1f0b121f0c66145b98e8640848d3459ba06e17a42cd8c03005e0d742ad81ab061a0b8c2dc8c7f0f8631b42c487df0f1e42322cecd4b23aa16746a38c8f19d200d464e8d67086647c482d459d861a47543058c7b19b6069401a8c9d1a7e179c219905b0e821d243a387970ffe20343ed8617240e16743ef460b8c16476a413d14320b5182e64e835d0ab60c3417782f105e6166c64185e70866182c0ec85290a56093c01080d103f230dc63680330352162484383228c170c3417782f105e6006c00e824f180614bc40681f90f1e31b40d491f28b3700d40d2835d0ab60c3482d88270e921d0c3cb902106460c848d3857b0c16166c3ef4d4ba24e352c8fd51dd8096042c03251dba3aa336466d8c6f006a47e40de4d4ba3aa0bbc1798d4b241a4844637803523ba14a48fc81bb03fa476a8fcd1f91819477601a82ef05e20bcc0ec801b181a47e40dd81fd23b9484617782f105e60924123852b241f00740ec520d85de0bc469b8cb319b1352e17782f119b632cc6a5520186ba0dd460d51fb85de0bc46c18cb319d147c63a4879706b60c8a893d1f11a6640de6478c2f23aa351c1af8035206e355c1df91270fa140de8ea8d4706be012c01a82f105e61f0c66881fd23f606ec009874103b240b481b51fb8f8633440fe807d23aa351c1af804b006a077c0dd8d070e921c843cb806300ca1f4405f810b0792025c63081571af540de2948557206e0f5419e51f1a3e2480460b838b183e1f0c8fd8589181547ee1c58c1f240a17942f891faa41740842bd51fb8f8600d48ea82f105e6306c6058c2306ba07f40dd87490f2e0c841e491fb1855481601a830d240e06ac177873f0e9606ec0fe9203214e302a1c5c38b24064812904c74b0375481e8ea855b1835480e36c82ef0dc60bc417992030a5216640ec801b03e148161df803523aa06ec3a4879706420d7460d520385de0bcc0fe81f31815480660191f1a3aa47c46908c7b23ef00d41ba91f71a760efc19091ff8f3247f63a581bca3ef0dd401a91d50f86330c0fe91f7037547c68ea86e30da20da48f88c770bc60e0c2ee83c5171516e6017855b06d2012c18781ab077e161c190878f0f321e4481687df0e4616e28fdc4bb00fa10841d8801d0a5207628fcc02f06d247de3a48797211947c62ad8369009600b40de91ed8e821d243a1902d0e4240848f5c7cb00c60fd42bd47c385de0bcc2f5c597010a07e22dcd0210f960cfc2f885ef0bd601942bd857d0b7224ec37787c30fc9337e4c691d505de0bc41798b7f0a3e14e429085230aa6153c0ec8043003600740fc824f23d647b41ac8cdf1a96360c6768c9319aa0c3c2ad81ab005a16240fe81bb0e8240b43ef833f0be211448598d6a99bf0d6417782f1049e0bcc0fc91f119b631bc6748cb7061e156c0d2802d0b1207f40dd8741205a1f7c19f85e719bd47c617782f303f21b8c0c091f123ee323c668802d0b120f9482d83af0e82355c81883d700ea0eec1cc51f7861e17a40d5835905de0bcc0fc855b23ee40b43ef91f30f960f542c383af198d47de1ac87e920d547d601681bca3e7156c1878bc4a3e30bbc17981f90dc606046a38c7b19861774016858903fa0f940de83af0e8a34ec83891ef877616ba8f6c98d16fe0bcc178851f03b2004c19651eb9866306c6178c03181630342c4830f0ab606940fe85e90fbe1d040dc51e9911a15f28f3d10d0af52f162c487de81b72f1406d89c2a3cb1ca407451e38b1a0e628f0c9c716df2dbc59f51d9805a00ac61b4bc588a212145e24b6f84f209f45b747b58a7a47623d0c7b50f4144be2a0912f0379477e2a5905a92b7256c24388ec91c715c40dd48e191c209ec47151dd83e232da8edc1f3196d46ce06391b2a3b317a48db51d78a96360a66fc4512166337a8eac2f105e6474e2b6805b03b14746018810b2365473e294801b03b140fe2a381bb208e40fa8e6c74b20b5472e2d787fd23931d2c0dc51c78d2a14028e2c4bb11810e6e03a858d0735470e0ad82dca383056c17782ed237f1ac416e51b78c92110c30a50db8a9e4142657c3c50b6532862fb861e993b0bbc17880dd0c06093a5bfc03b205d1d5e001800503da1d5c11f4b3596fe09f459a4c9785de0bcc8da4c6981ce436c30a4c3b82aa0b62603c5532139263664b8c3b236e32846578c6905de0bb40f08c07193a042c4c7898d057225ca8dbccaf18d246dc36c82ef0da2))) (q (q (ReplayFast.packedGroup 6 0x79452840e9a35203a2414c0cb1051320e2a68035037520260fe854d006a0c348e08c83037620243a04c838a9a00d467283c918eb419c1924c7382b646fa414c5f108291e2e0e3878b1a1e20a464b8cbc905300d42a6905b0e8640843a290710e921e5c186838b03fa16246578d190aba20a41ba8c1490130e2c0d382ef05e20bcc5628acf154a08d46b5478b838e07e4404878b03f631ca3c5c1f919b20bbc64b878b197d31ce64b8cbe965b0434032400f801e08fa404c80905de0bb452ecacf15ba0ae452848099012310c2258ced0a9a00d482d87450e8641c48108a5d03f62cb434a8c6f8b1232ba596c38b0c46191c674855d0bba15e252ecc97196d20261c582ef05e20bb44048a5d086a112c2238441165a094c8e64b2d8a9a00d417782ed165a08042c383bf03761d1483885b3148e31b615e8a48965b2cb43e18d211ab6354467b85210a5e199c3124b2d99aa332465c8ccd1996331c2fb87670cce14843124abd8cce188a52ecc97187d202617781fb0f170a5452342318f16205a0e3c1f905e20bb46378c77046231cc52e8809186e071c22584411926466c64341c798ea31dc186838b05de0bc417982ed192e31b414a8a9f157a071c8208c8f18060dd4406879120420a44323857c901300dc0fc8c770462297463a8c7318de0bbc64b8c6d052a20242f485f11926320c8d680d3190e2b3c079843902ae322a404c2ef14ba31d40fc8c6f18ee08c46398c9718da0a541788c8f18060dd45668d4b20820bb41c491ad0522324c32390df006e20223b3c3cf23891cfe11f87670e7d2cae3798655102e1e2c17f4a5d83f231bc63b823118e60bbc17682db05b205540ad8c370db21b443598033018e297417782f105da0b6c16c8b2b026e1e6439580e50522199c601810d190d2cae3588c8b07921f6a026c1a700da01340084a5d9ace109c2198c87235a324a118c23114ba46f417782ed165630dc2238c9c96570bbc176815505b929768de8c6f0716094c17782f105da31d464b8c6d052a2cac59682c714b946f663791bd18ea0e2c12982ef05e20bb48e6cabd157e0ae452251bda37a359e64182ef05da359c64591c382b60b626b3c447186e00dc6b351bd886610b464986b1191541b617782ed05b91676290859c9acf05548094d4781a61db2404c433088a320c6458157202508c6637838b04a60bc456241f983f208c46a38808993b470c6454809993a0bbc17882ed048e2bfc12480c50bf2202416d86d905de1b4417691bd05b120266498c8318ee30dc63a88090db21b4435a4d4785de0bc41238249002e148c80b4809889600cc17782ed0d3a41b456a8ae710120aec8f24a1986da042c510481f8c962862118c2310a7a15246994231846214fc8ea4231846248320fcc1b5208247346a381f9193a31846b391d5086a032401a905b2432207a8ead1d51b0548663a4872901ce042c6175215802e008404c52138b1216ba908c01b0131482619290730b5d425684a8412a407005c010809ca3d701241b79142a3ab0bbc1788cb2a39b07e4699481fa0b6179c21b80c906260e2c0d382e30e821d243a387b10e521ffc2098415209a039c30a8617091218b407d867709b604740c386e90cb2207c40a80490f0205a4384806f09710186024810b00c141b621b85e720d935ae0e381e90fbd351e17882ef15fd34ee8e6880a9a430bbc17981f283f30bbc1788aff03f1330e325861483f307e464e82ef05e2330c62a8d21086632cc6324d278716070c0f14d21806a0c345ff91ff1019306e01a81bd837a1d243cb8c1a998707e401a81bd0e921e5c661844b1835330e01a81bd193a0bbc1788cc3196635aa661c7490f2e10d460dc36d064507e664e8d2706260e2c2ae81a705de0bc4179824715fe09240108c4b0bca14bc01881f9037a32fc5e287408f530dec8f547a78096351a1c5c7a90f4e150460d8cc3071606ec3a1898da04247e21c5cd2107160f346618c1b0f521e9c2a083b5131a475469d85dd0b0e48062d792090ff947e62ad85dd06c615ea661c7a70f5234848fc898d19be306c2a091d50dc61b4417982ed0bc608bc05f81fd1986156c1b4804b0bba47ee03190ad0af547e63d4838b131a0f3490151ed8ca215f2690cc1b23f247ec60b87a7131a4754690855b0f5215041b4804b23da06ea8fdd1f918361ea43d3854103761ea43d3854107160ed44c691d50e921e5c9008320a3f3306c8fc898d0f521e9c2a0838b076a475490091fb0641302e0fe8c0aa3f71e643a58c1b0f5206f43d351f9931a337c3d481fd197d306e3d4802d006a1e9c1c5898d23aa305c60d8363079a002460f5025870e0cc26a3c3d7067931fe08780e68f4f1ea44c687a703fa47e23d3cc2f23f61e9c69990250f321d2c63f87a88f4f31ec8fd898d23aa351c61787a9005a0e2c1da83cd1aae0f5c90a8cd100ea07f41cc87a70f5147ee2a387a8a3f3337c66850258f5200b41c583b523f20c8263fc02d037531ee2c4858719a21f0c6ab4757852a1d5a3d4d21118f500261eb80090f52409263dd1fb00020e2c4c691d5191e31ec6018d4b06d231dc63f9212a34b1b8c36891a4a3f747ec1c5898d23aa337c9088c8f18f631dc6368c0306c6012c63f52178ab615ea90accdf1319448629d855b06c617742bd91210b5d484e66f8c6ca423076c4c64c7f876a) (ReplayFast.packedGroup 6 0x450c63183f3200e47945a043378a06141c19c83370e121f7c03583910b060ecc6ac4bdd9aea266c2438bd78a0a2c3a28dc50506b246dc2508d74809b01341da851b208234d25ddc5030a0e2f745dd84ab079a3562026c04d1a6a146e90c8d7d0a36361437086d70d9e141c35985e30d362f5c1f88bf2977b148c81747c98a0a140c20e90b9003a14ac844451b9b0a146c6318437089235a46be90532171146e6c28d671ad210bc90c8d7c809b36148de804d0a3635ac684451b8a3635d436786dd04ee34ba28dc04d1b0a1b3c36e847b0cd635ac684864d096901366c28549064a1e543ff804d0bce146c30a477d89660f3c6ac45efa38a334a28dc99b1b0a01342f38549064a1e3c3d885ef0192426c209406f80de013c1cc851b002117be4cd85ef0c8e42ec24c8d748bdf318c6c2804d0bce152419287950ffe183c34d8d7d0d3a43ac68d404d977a36142a483250f2a1ffc3c787610f32266c5fe85050a0635a418d908119d647342f4872b0a920c3438e80c70c2e18540c3811d0bde08fc11e84db096e0b0c07c87c90f9a1dac3be873922f6013483e4bbd9b0a152419287950ffe1e6439585050a062ef46b4831b210233ac2f491d51afa359c631871d09ce185a8eacd850f2a1ffc3cc872b0a92475434a85050a060c6c8408ceb1ace13fc63181370e3947566c285050a060c6c8408ceb0bd2183c3238be50946475284dc6470912426a5decd850a920c943c787b10bce10540648c63018a140c5de80ef012603c28dec44b086646f463152198dae1b3c28183d109f613f40ad86b4a41b12ac34d8beea413161c1e084ab072d47be8d88c908e231c443ca51ed9412135457d51e584a633aa8eac5030d9e1b746ba866b090a2fb28e6cd6718c547162818507010a165c1d951c18bf209328c1c3cb230546a635884fea0d7006c04a499ba38a35a4281899b20d61a5427f91a907a2055c8e08d35086a318a8e2d1a91336359c63183d123822fdc69a51c18dc21b3c8dfc5e3015146f66b38d68a36f0dcc618506ba0d646a64cd8993230b140c27d84fd0dae1b3c8208d3502b6436c35a51838a06141c1d683ab002a45f6290902ea08341041df8d58938b0fa41f889c4a29f26fc1fd89cca0d7266c37086cf0a0e453c63185e301522fdc69a83cb1ab226541eb8d4920d611f41f883ef1aea0dfc4dd40a98a0e27241f889d6814b02940548708a29f41ac2818d671ad2453c4f0840b13b5453e4cd84f901dd44e62a8909ca1bf0a7416d50c58a0a140c65e4c75806a31d285ed1b10d6542c606880f0a13742ec6ba496b92d6135427389e0933735f4281899b099e265a841c5f90c4d02ae0559138a0d7141428389cb20d60fcc11588eaa0d7141428389cb07e227726b5c0351ad5039684c80e4a083140c283906e97ef112c21a8d851a5635a25ecc5050a06141c5fb83f117b135ae0f08c9091c7238c0344d678a0a140c6904d4b81a2420a697c66d217534ae2fb90b89a43034c20e4cf78a0a437c666c647094532f618d908082b3056427f4cb98c8e42ea51eca3d09a628ea65bc69302660aca657c545241117be2f78679047d327602d90b09033137c3068819218a19524b7d1852306289a4b5c96f12d5326638086728ceb1bf433a4c73863e319635b857a98bb0dc429f91ec98ab035c859495b8932256a628c53d236d310e29781f6987f1c043358c1b8db6178a567c41300160cfa550c30105b52a7e34384c293cf15040dd49718b2e0ec20f3c1e7047d21ee253884d0e021b92433c12909952136253863709411e9e2c385dd23dd07262ae804903911e862ad836900960cf23c5c55b06d21e9a3b3c4150f421f2a39ac55d165115862ad83690af90b8e1bd906a852f190c8be4235819608fc0f381ba83d317dc25d90bc838b153401a905a837b071c0fc878b037a33646258031018e1d9c0e281e90e82410482d41e987161d8c3b0823d0a2e072c0248c1683cf1d843a041c5838e2b3c6958c97197e07e466c80310716069c17782e305e60bb4129825919e207140f38d370cce21ec54f8aa1096a0a6411a86f30caa151c2c4880f20b61f8c3a085610fbd079e64b8cbf089234bc0ad82f303fa279c0708970838b07e466c838b04a633c464b8cbf018e071c01882b7034e0bbc17681c5235a34dc2a585e90892416c69787410e8a056c3b0907105ba08fc34a829703ce07940f487090b5a213439a8866959f2b3c1798aa48ecf0bcc3b38aa5159f325c65f82ef193a2b3a3b3cc4b05de0bb4221843d1a6e31cc69741bd8f16071c0fc81bc8937199c84d41bd85de0bb40de849b1886111c2258ce518e633b224dc1bd09361d9c60d844718c1306e0de849b0ece31846bd844b2382360a3b3c38b0aba306c61f8c5d0ece470463247678a9a00d4186838b034e17a4219905b18aa1d043ef85830b1a1d9c6284c3f888a10e46328c59235a349a60dc2f105da111c220844b1932056c6bf8d6f2336349a404c18b229d1cd60c586f7229d126e64b82ef05da30fc223844b199a31cc66a41bd8a9a00d424d81bd192e334224dc49b09df306c674449b8a9a00d40de8809195e0adc6c1854d006a0e2c82d85e9018e1d043a487470ec21ca43cb87ff047a08fc38e80e706460c9430b861504a6096414b8187093613bc374813f0cb2204439a4caf98c2306e2a68c1a993b)) (q (ReplayFast.packedGroup 6 0x2d246338a23178a01343638c390a82069428583110a3a41c42bb8519189a486462f869b0782146a2bbc6c7187206945a4804d0a822f142858c6714460c4428e90710fc240841dd85dd0aee16ac521869b189a486462f4b49809a2d2428c8bbb0a9e31325a4cbc5009a1b1c61c8541169214842a78c4d006a2f3462983bf23b52f36281850700fa0eca5e2c5870b12314c8e28c4097770d6428c8c4d175b00ec1984b4997761b1c61c804d0dc21b3c28185071692313486d8c5f16fa314c25585e30bba2f6c5d583d70a12313c1bf8c5a96fb140c28383cd20dd2d262a085030a0e00d45a48c53238a41bc62083b503fa41641904b49834a15042858313006a0efc190878f0fbe17943c89021214a191c31246c7a27207843634a438a3a1cf483887970b56183418f4a238a0a140c2f385e918ae32f462246c7809a236c633853d0a161b1c36786dd0cda288c1da83d1189a0db435b8c009447319c623864b0a06141c8378c531446056c27e4a2398ce1b5c36785030a0e312435a869d17c62fec1c68bcc91b71b1c0ab850309fa46c402686c703c2236c1b686e10d9e178c36e866d21761b3c36e866d0d8e0f4402684b3071217745d646b78fa21adc17148db8dc21b3c2f183d1079e013429d8d670dba141c22b8cf31a5234942ee83130b0e46c43368d390c96179c46d8bdf0fbe0fbc3f48576809f1b8436785050a0e2e4c2f1804e93c30d9c1ae8d2c92bf0dfc19841a9835214ec5e246c78dae1b3c5f290bd17ca1b1c0f0817f0dba076c139803d0d9e05c40e091330a46278401e895e93c30c2c4f08d810d42347a4f0c69b0d3a345c4b5c15505c11b1e5f2803d009a1b3c36e81c103c219b43638d811a0a192c0ed8d0502fe1b741398cad1692094c67380d1222e44ca363c6dd007a07840bf86c72266148c0ed827312bf1b5c0bc815505c20b7c113899f0b6a008412582b48d8f1b3c36e803d03820784336804d12d627846b38a4312be1b1c2678bf492bf013428185070956288c68f8d110c9641bc5f1809107e6257a511c04d0dc21b3c5be8d5d238a288c66b4b7d8c9610bc5fa4a4399de33f452184ab19f1290e02686e10d9e471465d8a238bc607fc2ee8a9c93c305c40f086cf061600f40e0850317f62df46b386c713c234342178bee93c3140c13f89e092d705c40f086cf061600f40e0850317ba25ac5208bfb16fa0b145118cee92d72f740b881e10d9e0c2c4b58cef03fe32ec8e28cf90956359c67e496b89aa25aa511c64b1a3d25ae2818a23148609fc4b54be598be44e4633869b0dae1b3c359804d0dba2f9426781e1188e19b43258bf497cb0784633804d0d9e1b742818c470cda192c5fd4bdd8a0645fa5ebc3f315192eee6958c5696f71adc8524acf8bba2fca4cdc0490e1d255611781df043d03ce010801501e523261eb8cb0905314ec17147e586ea1f423eec375224d00261b180088f9b154c80b477d8aba15ea363cd6d0c9633f233ec359094117be2ae855b0b1731ac86c8c7c8abf066437c82ff117e435228dc5dd0b5514661ba8c008a171414283855d0ab630f486c8c4e8973141425044b38966192c3248d00896735e43288d0c8963191c8d344af8a32145456744578a0a141c2ae855b07b3328c86c8d22875714142838cab21b2350a1c8c5050a0e32d486c8d4c86771414283855d0ab60ce665690d91a89047e255882880e317e4068824c809f14141f88ba6809b01c46ba811f009a013c86d8d34866f1264282848717d101ce2478bce80e301340278d3500e2436c6be4071809e34d4026807118c643b41da850509420dfc6a480731a36153c6958d690dae1b3c2668ff10d72356435083d7177501ce0398c6302b30554077411f8a1235f2039c99b00e235d40868c3080e301344cd8505094630c4333810b1a11013e0268d2b1ad2140c0278bf7085a318c6be80711a361ac40ac407180e232442a68035009a34ac6b4804f085a35f428d820103761d243cb8321076a4612038c04d009e2fdc8d88c62809f01342a2804f006600d48f78c62809f146c0268d2b1ad20c8c3cc874b009e03140648c6301e200f482d8c90809f2f7428d83230f1e0e446a4804d0a0a11ec3d88d2b1ad20c4c2818507009e2f444648be5082a029419c85ed0e12047c19b807100e617ba19bc04d1a5635a4281850517ca115c4cd80fb0a0e2f440c98bfd0e720f6428586c6823f266c281850517ca03ec2838bd103262ff46be811f0e721f7486a83f307e22dec4aa822d17d5047e281850700e63564037c3cf20dd013e5ee851b06461e3c1c88d49009e0f5c0268d2b1ad235648e28cd303522f5c1898411066d013e5ee851b06461e3c1c88d491336064c02685050f2641c4818902d0f3234ac6b4831317fa1b8436785030a0e2f3c46180fb08ae013c384833d00d6047c28a855f00de35648e283ad19a601b42f1816917a60f3c2ef8d7d095a1f92037c11f1336064c0268d2b1ad20c4c5fe83b7096201bc39c86c70dea1bac2d5404f809a34ac6b485070a0a2f3c22b8411133603ec461819306262ff4027833b0fbe160c1d5873902d21f342c3867d17fa356425c91c50a16334c2c587e48757140c28384af096635f46ac877d075517be2f78d58996301442b1833c87230134282899b0946199c684851b02fe1b7428390d9196209cc618810b0092) (ReplayFast.packedGroup 6 0x104c6ae449f991a30b46aa841387ae47d43d087a30e910f661ec8d2b082636042218d708827112421e8d7887b30f6421e84311ac10f666b2842b1ae10b8e1718d2b03b632a421890db19590eae6828c2d071f00ac8ee42e385c60e3c2219051195a35c40ee8bf4871f41446c042e38d9e141436e8449087a32d46bc81dd17c9043e29d838f194a043c0ed82e2872304344da438f821e0b8c3638bfb0a0a141c3e48c0106260e3c1c885510826127c009804106a20f641ac83aa893f043c17186c7071e0e442a884130f9230041898bfb093e0f641ba83ab901a1e4481083ab21762fec1ba80e70c8e42921d5cbfb075604341c489b4893f2fec37086cf06620dfc1d5810d237d104e3e48c01082610d41d584b907b10e3e3e48c01021e0b8c36384370f923004189838f0c8e19242b9438f862e1c9430385070a0a436408782e317f6039c36786dd071e19ac24f857d0fe21e5c40683d90aa612e6020895e893f141433e438f97f6039c1c7857d06b20df424f83aa871f141c5ea850317da233c5fd80e70fd21fc43f787df0f2e1ffc1c7880d0c1e329c1ec84d3230632b2171c5050a0e162a087c10f0a320b8c6b38c0085c72fec0168541034a039c18984b90722179c1718ca50bde1f7c38645ef8b062f342f78d3c85c7141428390d909720e442f383130a82069407386b70fbe1fa417146b78b06161c5e68ca689730c4c08784b90a3200dc28285070d6e0f642a78b7d20a20cc45fb888d21b20dfc6568509075522362818be31a7a12ac2ee8bea8d6f043c25c8bfb101a1e4481082e397f6150407382e287b3141428383d8897314642a08bfb01ce141428185071ace300425c90d9111a348c1ba842d0d6e3512446c5191ace300428385050a8212e486c89df06262fec0d280e7063a2df45f18d3d17ee12ac2c38bd905c6103444649df872210bc2198d452432348a25cc5191ace300465289df072210a421983ab19460dfc25c49df8a32359c600803717f6039c28189df19460dd42168cad0d6f055c27e83b50d6d277e652854f20a20cc4656837f084a0eaa087c5050a0e2c3c1d5810f13be300421b843508620e445f190d919460dfc2a7920506a12f8e69190db1a89277e28285031a56107485c8391003a14ac224844b211235148298d22821f043c58783ab17f6474461881df17c5043e06480c713be3004301810e9863329418b8bfb005a150482d874320421d1c3ff87490f2e14148e88be318620d6425286470cce0e4439286149863039c28283230afa328c3238bfd86fe1292587cbfb005a150408684132366043c8628c01019246aa209c4430856104a510d1e720b5277e2828503018a03242118c00904f05544cf47258a0a140c2f385e91802420408745ef8b1a1e3466245258062416a22bc35906610cde064842b18fd043e282850713bd039e2ad855d0aae039c1d5833708ae149465281df021d1496282850706fe0d3a19bc55b0aba0cdc292844b086a104e20983908a4b156c2ae80e70756043c29283910cce15ce85d83aa8a4b156c2ae852506ea2fea292c3370066156c2ae80e70756143c28b8cf6867700cc191878f0ec2031c11e917b14410cde2ad855d01ce0eac087850f0d8e14642f78d67144600d460083910866209c28785170ae64652073c3370ab6157407383910c9211ec36e86cf0cd60cec4ec43378dba11ec36780e70cd60cec19b40e78ab6157407384139a563002073c33b0a0a039c2438b0e81cf104c19d810f0ab615742ab8bfb186217bc36381dd019200ac65280e717fa14943924c318aba156c5fd837d0a9e0cec23d850f0aae00b482d87490e521c840328bfd001630c428c803f204930c601880e697ef1b8436785e28827115c1b8833b0a1e104c3638bf70bdd30763c98a19a0e216aa209c50f0a2e03240198a2106461e3c3d884870825142e0ab80ee8677156c2ae850b072234ac19d8c01084e115a285c55b0aba10a42218a1918010cee2ad855d1a5630042128c1c821f156c2ae850b0756043c6008c31084a109c214833b08ae436c1c84c318aba156c5f1850b0756194436e86cf0ce630c261cc15709f930c619b89d897ef00d41b88826821f043c50ccd670a31277e66e90d91935043e285855b0aba0eac5f1810f0dba1b3c33986510a0a277c23e89d88a1715742ad8be30a1e141428590c517f62fd45fb810b1802128450c8457132e0dfc6184a19819210d450c4c018a0a141c65490d91a812fde5fb85188a1715742ad8be317ee142c5fd810b18021b3c36e90bb0cda265c618c55b1a56350421a843108ae307686d833a9803157428785570a0a140c28390d9069e422464d8c0906b20dfc00e80c70216115c5108435083a32a25fec5050a0e0d3c8448359008601925fdc5050a0e307486c8c0897ef156c06f88db0bde141485d84a10c8e2fdc01a802d08ae0dfc60e4bf786b2143c82d8743204246ea5fac6cf0a0a1b745f2c66d09452f8e282850719ea436464f4bdd9ace32a25e2c0d1177700dc0784b49806a209a2f7c5050a0e17ba521c07b03e9288e33390ba8e1700dc36b817901a201c4013807b0e160aca411c7230f4915de1db8d548a3b00b4024918e8a37121424c89988a3301343638c390a82140c2838bc51692319c28c8c53238a41bc5be8c41076a0f3c62681fd18be0db401a88228a33)))) (q (q (q (ReplayFast.packedGroup 6 0x1ece3218af28f4b123440c425b8c5e096a385c70b12651e8609484c68f3b1b6c36a8605218d1c96345872486b73ee46f7835b1bcd1c96094841709ea131a386c58f07651c2e201840107de253a36bc4f508411ade2b283528cfb1b8c36d8505020a11dc310c055030917be1fb840307de25022f2c40308020fdc4a345b983a609ca2c5c48b092e272217bc2f720be201a278c445089639da25cc4f10b1612e41b18dea8b17162c278c36f09e1162e25c8de08ae70d9476344f186f60d947dd44b986da0d6c6f844b18a0e02c40c244af8322044a1dec1af062e15b481d430f890a0c3a08fc3bd0956047c27887cf0f65127e24784e11ce1114e5028add01c2263a209c40b09ae39aa208c5c90a6d103e0c686f922cd103603d81f687571b3436a86b287271bec3354381833a0c2a199c11d06650cfe0c6813c8667063409f430f8de245e20eec5530665013e2f4823c80130e4c00440118a9e2dfa004c009021e0c3c07385030a0e27841c0853f03ba1b1c28c8d670022013c6448d6119c6069401a85f1067e1f7c3c78321076a0efc8378d52867f160c2c38bcd1aa5013e00881dd0a32359c004810f07020cd41c286c7081a043c4f0830f009e31c464283ab08a617c406584272129013e28c853f006a0cfc3c787990f221ec43919021234e013c66d8c25181e114c8cf404f88fe013a19fc50306420c8c1da8c39067d103629f810f13c20c3c24c91a70fe21e5c1d58035091e0c8a1d5cc05190a109c406433f884e10e46b24011821e0cd4004838103ba1b1c28c8d670022401c12f83850dba1b3c339853f13c20eac6448035067e42321d5c6e10d9e141c2f183ab0ca22e621d5c6e10d9e178c2828cfd08a617745d341dd87020774004810f13c214fc01983230f2240843cc87230f1e0cd42828385075610342438b9c881b40b4019853f0012043c3d48c28875700240878335070a07744f089b487030e046958d2887030eac08780091a5a114c0ee89e10a0a2e74087833507010eae0048d2d021e1b1c28c8c791ace34a422985411a5a043c4f083350a0a30641c2802d173a123c2468820872317e431040e9806203a2006c155217d00260068391072631e408785030a0e0eac0048d25238a2f348378cc10b060ed40fe9120875715048fc91fd0fe50e4e1c983910a76043c8fc87e90fe640b43a587a107ae14ec5be8c81072b00b482d43938a9e34ac08785030a0e30948288b7d17ee30b461085dd07ae12ac5ed439183b60042006c10f06ba14fc6958011001a0e440ee803306461e643a581db20b632121c8c53f0a0a1b1c28c8d67075632121b3c6f1230109765e983f312ad003600881db021e0d7429f800d04ba1464019839084bb0d7429f839306ce09721c9c35d0a7e0e4619f832286cf0f2418f833f931a1e42006c10f03ba10b428c800d04bb00d42858c8c801b10b41ae853f061e039c281825d06ce40b41c887df001a0cfc205888687231414281840d081e2c621b3c5030e821e3c82d8321191a0ed461c425d8a7e160c2c38bcd190232e42dc401180221b1c1b38cab0a32359c654839104ba32d4219842f19464864656439186ce32ac00885190d8e31ac6b38ca90a82043c1c88cb50bce0e4c651835d093e33da1c9ccb51ace32a436b86cf0a062df490c8ca7195a1acc906439180221b1c1b38cab04bb288c0f1401183ba043c0088ca306ba127c29f83230f2240841b38cab096242ea008c25d195212e40ee810f181200ac5be8ca70a76012c18780e70a0a140c28383d711862f3c5e887a108221e943ce8011072a1f8212ec1dd06ce32ac087817f0a0a1b7428185070636102484082751a5642e420e8bf50a5e008413b83b3194e0f5c5e78b410c6203f412e845c86cf043c1b383930826328c25781dd07223022257c5050a0e14646b38b7d1952329c22983d71725104e1c9810f06ce039c29f849f08261b1c28c8c6b034a2f74187850508a6109c45988b506461e3c81687b1095e0cfc3ef80430bce17c465a870b1935104e24f853f0726043c1b3850503ba0c8c3ca87ff082632a42298b9c8827141428184128973141428180c9018e32a465e8c9a893f00cc01a86c718d5104e18d90811a56326c3da8cb487270e4c087833508f60e021c9c509195a0b8e86d921883bb0e4c69581dd0a82043c28282e3088210d41d58d6085c70e4c69581dd00621504171810f1a5210ac696905b19721d0c810854101ce0d8c2be439383ba00c4171810f01ce14142818507082634e421b8d29083a42e406280210bca14bc1d98d2507263062209c1dd0a82043c282844b088235e41d5cccd0b710e4e2a081a5061e012c82d8741205a1c243ef83930f41077617183ab03ba31e42258c9483bb104c24f844b03ba32d224fc1dd1945104e2098d3908862fd46964413889611045fa8d788757104c171810f1a5634a46428ca90a7e00cc2208d6103ba33f41d58c2488270b8c0878435085634b419a850507b30e0c25043aba176042c323882085c70b8c29190b90a9e486424f42e3821e0b8c82883d90826127c1d58431190a30942a0802d06d2012c25c80650216288c67e43ab87b2127c6468c2d0a820da41d584b98e461fcc8fc43ab94460eaa24fc49f1b0210dc6b2449f889210c46b644138a0a140c2838d2b083a42e4010852f0766127c2248c95186a) (ReplayFast.packedGroup 6 0x10cc72e433f823a135419f51858dee0bfa8c1c54d03cd45fe1f88b82934709ec13f89a2a2f706bc0d681e296eb0dbc7994b5f96ea10041f88b5e96eb2d941f78b74a20f45ec2009106893f038424f517b96da0fdc5b25153830e454a8bbc7c108b52fa65f4848713b145d61ce83e094cf0b1415d8a66a2db0224047900ea17312644d84bdfa1720e221dccbdf07860ee47cc4bdf9f4e0edc7ce46778cee047426d84b6968f2d1c5ef4bd185662f4415751498c1a123426f86a2a1f3244c1f7890e8caf0fcc5af42318462195a028c051039513b627690f89e0b3c1429b51038e561fca496d149125943868818026a00f1b8c370900721c207628b3c14f034145261fd892692630374210492f896a243413f88de9247427c2f78930924310141fe8b6c91c3248c470827f04fa2482491c92f11da09e44915131869a0172893c34500b9445e35082cc9b0b10046c2510787f62d72881c6e30dc2035465d50e9894e12fa5fccbf9093212144ee50bd88c20e0a85dc56506ad42e61a084a2a13717e4125509581620f825a3c3fb07e22ee24d7c0af00b9269e4d3827b135d2cd65a38b34836f00b430481b6a00f015c8034defa12a0dec1b18deea12b37f41b28fd692cb06640c6819312c9422657a84d315dd420626a84e1173d41fe2b2834ea0fb02bc081805c9a93007c00d801303a6403c02e431b86363522783c55d1e0d41ae13f899098cb31941f883fb16d1419e2a28bf4a00f1b8c36a86e10d9a401a82cc58f075d415603c80770309410601d8094a05301541a950258b2207d2806c0830309401e2b581d89f7710d440649d3890a274a249c0130036027217dc4930de609fc17d4ae58cf20b045724fb980360d4a70fc0f704e9338e27184d315f52c862738ce3164113ae2c881f285f70b1407084eb05f537c62d185a5160136161f889b29afb00e42da4d758daa1b3435a4d6d836609d24bbc48f091625da64dc40311f5174e295852f0ba50bee0c38c9b05f5200e0708191059213b44018c9b8f0e1e2439687371935343607c862f1a19293e52783e914992e664f482bb148d2a561578b990561260e6b682749083210454a89829adb05cc15a46e983261ba26b5c1af036609ba6b4c5911485326e64d8112882317342084d6793f60b2454e4a5f84f2297a6aec13305b90c6e18d831708e135660d9831b0c0614da420c48d152a25f241fc83f108214da6a9c14901393536247819301c243a48614cef99de25ca6a4d01108ed196e2fb86248caf196c36086569a8302f40c248ff89e6132247dc8ff07de23ea69ec2d50d69335e23b8cd708e134e603f81f48e771dd439d4d35949209fc4b94d2f819203a2691c4f90d71347e07081409a3704a427a84c89a2313dc8824d0d9c3e1952684c29d03e533e6010801d017933de083827481fb03f422e4cf5941a03845894cef93d203845284ceb880a0fc447f4ce3a0aa1432411c04b235e208c0314cdd881611725a3c27f04f22d1a258c19b0961336e27382c905f1335e080842084b703e412d4cd38992130c09690b297bf2f7c1f48bc888bf18b422f4ccda1b20e0a5f3c48717cd331601a8324981f012c6079216998740d40844cc1854e061265ec62f04fa196254ac48f09322a52471c02d11c532ee06c8184997309e45224cb58d421a747ca4cad86f63cba655c13302561082654c10704e5329e16a86b883cf00d40f341eb8fea1ff4813874b03d606ea652c4991531313606c8c4c9947035c21041e7a0ce233a0a1c5e903cd05060a0815f0285327e01881ba9937058c09e4c9588962c625fcc9e3090e2fe2648cb0907e6246a644c9b116ba09fc5c64c8582b60b8263fc4b511be09f44844c7d896a2b1c13e899c98eb0f441964c3d80f230f2638c15b07a531ae2d185a5171d319e27986b297e3313c4f1848f17e131965b683e916e9318e09982b498bb41fc0344c5780922fd262ac55d0392314e814857a929f253c1f48946989f126424689d6989b0a7c1264a23944645d2624ce5f09e239ea623c62f01f241d2622c01320d53106242897e9533260c2438a98987b051c04a47158ea61e8c38a4c3980f2051c04e4c3580563672618ca5b0b42293245fc15b01350be686a88bf05f1303e856806281d703ac604c0210129108e06b84229803199c2534bf5805e2fd25fdc3f315152fd60318beda0fe1f425f5c07b0131203e15e8a6c8ed31da44074be581aa092a5f1c2b322de04bc04e4bdd8066112c2f4904297b70db48464bd98bd2031c11f4bd181b2092a5e7cc6506412f36063804e901f203c32a4b99810607d25c9c547239508d62f882348a6734ac62a42458a6609123f7c63b0fdd1e9629e8cc285ef065417b411f885a047a374c6e90f492d0602b9148964306348c44ae58dd62b9258cc54d18e90cce26a83328ceb0bbc33a4b0f8aba3172579c53b23f11e9e29d87a6944712648bb48cf8a9a233a2dcc1030b71278616290f693bf00b44f3498f8c7646424c6c1b523ed257e27a916c92af062c883494189e6440a46dc4f522612036186880c85f31be417c40df81be236a499c5032019233e01a8320918706cc0d888b585b622ce170812705691f9629f87e4911b00ec1e690aa910f15342238c7490330dcc2208322900f12ec1d847ef8a6a14cc8088027069211da3e7c4cf16411ed61d080b507c1)) (q (ReplayFast.packedGroup 6 0x8f2054cc2d01523234363802b0672013407385d903c2341408580650aef1c8c3f9882883cf010491740a9809a02a40f38d31185a277c3a2907116fa1e9c6aa41e78aee079c61645778a06141c1da906f0aed0ce628285070092012c19c41e78152153462f81e6815302a46988ccf1aaa0efc37091da999f471466746e181521b846984c5f86ea0132370c36d00991766026837b185902a66738d2b1aca153c1008d17007617646a2815918be30b437086cf06620dfc2f18d71021a10ac05445d999ce2df46aa83d71a5617646b24ce799ce333e0fe8cce9a77152c69d91ca99cf360402691c51aaa0c44673854b034a039c2c387df0fd220a46164ce78bd2179c67390c51ac9443606484370bce10525e2c3cd012f00ec04b45618a82277c8868560923b139c0c686a28f8f32940938bc502b91b0626b891c88bb1b0435f840b08ba12dc3dfc7c70f7d498e17985cf0dc943060c690c0826304c493152758c3e178a8aac6c922a9187e38086fd0c3d49ce23084a2a4b7129c251834124b549c682e89312095496e92d83e4a4df0d041c1526186824982936c5f50bee1e82935c1330d260ac2934c03b06860cc281cc637093a40e2933c36d23b549962a7832aa4bf17341a583e486330c642a783310656006492f5263825a009a930c47308e205ec36d83e4a46b48d429b525f873e14da92ec3df07c21b6c92dc17b08f1223e1ef83e10daa223a88dc13322351a2e345868f0a6d49662e2901a8d3f152c217869f2395495e05883e4a4ab00fc19840ed80320094076525380720252928c20323a5493e0ad888ca49b1714925c7010bc540a61ee9028a49301f404c524782ae267a922c01d2165490e03b807d20353c1618a83271e091ebe3d787eca32f00dc0ab90aaa13f17c411e4b838ca20df42c047dd8aba01243c787dd0ec62ca22d6c69d0a8616b2491c923213e0fcc5c144eb89d617ac80d502b8c3618742084ff785e218e43724971810a25c249dc05b1275340631b866c99ff00640118098964b3fdc0ec493b8ada0d4a3c9c2a516491d9e89d82488e5f152c8cb46598c1a12d22fdc5ff0bf61b920c4c7af0f2504fe0c482cb027d17b634482b48bb314142818507160a2c1c2058b028aeb340467f8184895b1be40cc82ff0f0e204431686590caa03ec397857504fe18b437c819905ca0fc42ec855f05fe1e1c3c1872d0f821f8c257845f127617b425680c900961d9a397c27f0e5d1f2e3c387c108be0fcc90b902b0f95490631a86330a6d213637d884d0cd948fe7c48f9308663dea91ec62d09121962397c1150e5e1fe232ac0fb0c5a1bcc17f87870e5a1f0440884af127610dc32a445f81f6122422f522b845e02ec2e8922a99af1a1c34186d3093a0e4c30e8cd7068e40ea91dc6fb0d6548e61a09146a46f09fc3fc523580460ec2034c61b0725019e236805906a90006034800100cd48ce1a7907f246315a4372522f8aa60cc27f4c42d088a3fa2916c1af043d48ae1f190a7043d06560ca82fca08b00c482d904501c508c60ca8230a2573f342188fc2a1eb17dc20d501f8cf2057a804c1ff1d6d31b61a7835500aa406a3adca4718da296a0b0c6871231057e15c81e50dee16ec0af820b02c20594895415f8eb61d643ba87830536057c87a4df7862e402251fc4e1099e28fa40cc02b103101860158060968303545a0425b84fa096a688c6871a2132a63218ca8931f04044c7495f8d1e257a652c2d51bed310618b901e8e7f06ac39f4a999532329462050098aca14da7bbc6f10a192fa61dd8f7693a740245f4849913a525f64be849714f52a3e4be8487151d25fe23e848f12fd42ae1e790aa95032a041f88a84a45310041fb83ef176d489e40e8eff0882109c737522587d62e428edc54d006a476a8e8d22523a23862912c433089638425f3cbe713ae11f44ee4be7891e2f9a911cea703fa3c82910c5870b123c6a90fc54106d2012c304521d9b920dec7c8521b9b0a26ea8bfd17f1715478e03a91e2a433152c8d7520d885610f47f34e6b888610ec2148e6aa40b285c5384ecf9d9e385421b8edc95272a4c1f88a88a3fb2efc1f88bb0a3f3152476f51f79c6e39142198e3ca3df0f4435951e58d6a436c35c51dd8daa1b3482886b2a3ab10d40744df99bf2112c21a8f8c9bf33e0421b8f789bcb37946c68d8f086636526f2cde5089610d46fc4de59bda10dc6f251d1886a3b4a8e6c5e90c2d419e1e29066a397179c30b4ec39d76383421b8ec2a37f2e841f88b90a37b26a42478b60a32b0aec8ca51bb87ee100445e50b98b92230484a4b9787d22e5a5c6d0b9171946de72f836f1b252dd65ba8daf06da36ca5bac37b16e946ce8d98ddd06da37428d9c37b06de3e7a423d009108d269613d89a4a35f012430451ab809223462a38609805a182482d409f87b6027a423c84711a131763e8802f18b943860d990e0a08700cc22590429263180c49851a7806236328cfc54720b53a7681687e915e52d2e01791ff0fc929ae6d581fd1b31298678b81fd1d39285650a8a1b14d60afc5a54a15942a0b1415d8a60942b27bc15c8a14a32b046c4044a3987f60fa451c4b3384fa2cca686c27d1a1946465df84e11465211e24c884684631bcc11882fe94cf1b8c370841d81ae107250bca6713f60ae450b518f8032008c04e4ca38dc61b8465151899cd6) (ReplayFast.packedGroup 6 0x20e620283f11071233645486f911ba227442c84e72329217642e8857099e215242ec4d509c2232a424c84910b2237465f88d490931bdc424885d11b2047440448498b46212c65f88728577212442582bb10c5212615c82c510a1104e0768535004a42cc42c88cd1092234c20988d4a19b14d429386270cd522b643288ad0582224a187c0bb0ba20c3a377c18f0dde311a3dfc7bf2199104e0708412a52f08ac04a528782664a1a94ac24105694a4e18a808d02494a462e890588f470b5c84943ed8a9a0dbc8d7435f86be1524017804904a601443a987a30e421e5c658806307da0c82947c46119394a3615882ad2517165452152898cba198c37252278af60c7c8f4c51518393e2e22384351f15039601980e49dff101448a4de18db61b3433540e581ca0c8a40eceff103a47a4913436186b60dac1bc83611bc13f0621f84291f81109621d8439084a3f12943c1b303621a4c15a4f8d8996131434385009107152419146319d4607f478e43159f1a0c5444140fd8c6203f2942c7010cd94a0e81891e28edf1dbc3a146a38c0e1a8a375c6eb0a192fb616883808dd300bc5f643178c5e0c5a26cc11d09b20b14404431784fa1ba207ec40b01f90c5618a831707054a062158fc0a4ff109472c4f8d862a0c5c25c4d819b0210fc2138f8ca4fb05e4372527b8c7209ba93cc12705590b9617482e5050147268e4880aa4ef0f147bd523d805a48062a3920096431bac590522f8fba1f9211dc63904752fb65f68064a45b1b4c364866e80a3158c02852279cea10d47f151f98cda47de36986b4a3d311ec91351c5833a0b5c85a51c182e605b40ae516b9fca10d473b51659fc23f1c2198feaa29f3a4479681fd1d693a461008e90a28717141ef513d844a07d2896d1c12046036407a51178bfe106a87bc495093226420c4c189080d28ee26884e509ba28ea862c6fb094219ca6a0d0551a8123ce20288f2998309a466050a199ea26725fdc6fb0ce5240e5fd8902a13f0374825506f958e267413c8ae29d7b3af476684351c2541b60808d6ea0d31b6c3668672874f02d41d3500d8a8e151429d8ec09f3b186c30e85369f130ff448d4ed99dae192c76c428b8e060a2a6fcd16b1bf2391c21f8e549bf311042218fa09b033de42148f809aef398421d8e5c9ae707d40f88595056135c61e283bb1f7935be31b84749acb1b2c13a4d5f80660c82056c0b1015a0eba20cc317068e040423a84190a6d355629f855d179d354675386491d51003e14a800f03d90e9e1d3901a969315345a44d458b8a42ea69bc0b124b108f62f4823c99ef190c67b4b7b86ea2dec3f24d338682495a698c6910569348e2b681df20ba076268bd0ad0af912f62c984bd07613456042859703e933862fd8420999717dc659c4bb0841321e7da844b1f39316615d90f68eab07fc2d9875521411db637f82d71a4513ae0f880b509d517ae290852f0c4d07a60f48cb31ade321c3b68d15192e332c0fe85470bd60bbc17682d905b6055434a8c59006206ec3a29071078e16ca659c76d1a2a056c65945eb85de0bcc2c48587199617ac6a84cb385da0bbc3b682d91a2907a60f48c07009d1db60f4804f0eda301c6434c6f8aba47a23b6c1e9009e1db463790db1add31be0f4804f0eda153c36c8177099a32cc3508c6e99670adc36c86d10d7131be2668627162e17dc26784c716452b5656a8ae70572296a3b6cd77056e1b6436886b50d3a080452d43258bee189a0f4c2ef05e20c946bb81e9196633820f4c3251aee1db40f490270e82325c6658545006a41a20f4c3251aee07a43b6d139190d07a664b8ccb0a8a0c740da803503fa06f40dd87470efe07a409b815502ae34546b78295222d07a664b8ccb03fa151401a81bb0e8a41c418e81b5037a0c946bb8c6f03fa1a548368d15052a1a8411a90a11ade357c0f48d50864b0c942198d5f0896316406984450eda35ba192c325192e332a192c3c50649309e2978420864b345c67085e90a8a34c4192802f184d34c62c48545061a0e2c0d3878f0fbe15746b94d17863a07e2687c5052279341689d824e98d3179c0648c6899e311bc1ab4ce7a06a03c266cc19b02b9333e59a89e29987161c1dd85b28e730ba407c8738938b27148a7444f8a1a113c3dcc7b90fa932fe376811d09b6202265dc2bb21ee046c8964c8d8746334a63bc6892125317e024853f06ea450a625c51f0a56189a61dc1f100fe4032145c28b0c7219ca616cdf923ed305e498829696fb12d413f899296b306448b24a478196427a518ccc303091f2e3e58a87057a298a3e5c2c705722d623b2c53f23f11d467bd8f89086a38fa370c51f06a90c3e0d8922c84771c041468672846f0bc407f8cbb039718e4138404f8396013c17782ed03f206f464b8cd9197e0a5461d8d0e8397013c0de82ef148e0bbc0e58d0f05da30ea0e5c04f040231da027c38b03f233640f08d33182e33c42ae804904a6072c3a88765009e08e411d80c70bd2312c8d88d36809f0e2c699855d03f233640f08cf104a6305c02481cb0ea21d9411b9139009e34da11bc38b1a6607e466c81e119e2305c11b80c7189646c469b864b0a7a0dec11e41158932100c3c388110f821cb413f84050de2117c07d923d061e045429e804b0f9517662c485b2867328c42738bc0847b1574129857d0fd21d8c3b081cb0016))) (q (q (ReplayFast.packedGroup 6 0x348a2ddc5ef124506de0fe81b68b4f230c00c41618a6a05822b3c12b252914ce2b48cf089db1a1c47f44578a9a1d921f6c5410a490e9e03e8bc480d318cc03442bb80f61e4a14cc5c9074d095e18a820304b2435a122c2e9188d08ce85c9256845b061c276420d86b2326a0f5c369104506de2a381ea82cf17dc29941618c7a09120afc443241904fe2b39006827b02e489340258a6a0094859881d116102ae2a285aa803306dc09f80ab0dfa057c00c825902ce083427c813d0d72058411490e7106d083609e8cfe82cf02fc67f813f01561bf40b38018836f04f441881b707e621b20dbc0ab22be04fa09ec22b0157217c0558019012204f40d8825902be07940d68e87035e3b8c05580bf0a8e36b402491bb0c11059e27c9156827b00640d981b1027e432409e820d0122059c15c822b036d059e116813d003202441158166845b089c09e420d827a0064106809110d5083609e83fb045621d2103c3fb07e222ea102c0b1203506de44e83fb112d068e44583fb1109059e45483fb113d04f60af813d0572217a09ec13d027e02ac37e801902ce3d1c4534167827a219400c813f035a06c40b384f9197e3a420b3c167027a0ff444f4167827a057c41b82b91061057e0d981b1027e432443f413d845202ae0d981b1027e43240558835080a2272055c019027e068c37f8f47238a096417588331116222405085bb02421a041478289096a210c377887c814f440482f820c803300640d981b1027e432441d40198032212c0c681b3036204fc8648863023602ac12c82eb035a06bc0538e7f1d2a081c102813d10ea1bd412b886110f20fb209ec1b3036204fc8648863035a3a5414c8259035e39fc1028207027a2184119825905d606cc0d786f922021e243c181690eae1f8a09ec259040a081c17582ba814f0064425818d036606c409f90c910c6046c0558259035e4a740af8ee90532029c116819f10ea42d42dd86f504ee236409e875f041a059c29a85270a6214b44378d4d107d04f63c087370fb21bd40c681b3036204fc8648863023606bc1fd8ef9027a143443584f310de21cc21586c0814f219412c91010f061d6405f81af045621d42dd820d014e10040db8da682bf096417585350a4e14c4296820508ae2184113886522021e240af816888af0964102822707db06cc0d78cf710e2096417585350a4e14c4296886522021e240b480fb107d0aee12b86f9046708a4432415f81f220fa00cc0ab03fe06cc0d8813f219209640f288510046006404a918f02be4404113889282bf06cc0d8813f21921e2439b833311361a1c27986b90dfa296444e83f1113102ae0af80ab044e08a4418840510e9057e0af80ab036606c409f90c904b20fb41158865105a212c43a82bb197616ec1198c5887db06cc0d8813f21920964432884b10620aec08d80a1220243cc3c141a384b2080c117415f815606cc0d8813f2192218a055c1b3036204fc86482590a6a00940d681a3035e057c41783ed11260aec94e91011dc63c4474380bf0f061d640558899045622742dd820b014e028c20088951b5a00b4031871b205a1c2465880cb1e4e3ca41a090b287db06cc0d8813f2192089c41a8405045222720afc15f07da4a72119c7830cfe19ec3ac820b014e028c11943ed83620afc05f8dad036206b474381af1dc6149c00c83ed2356115c792415fa53a06cc0d8813f219220ec0d88259045621640d78ee30b7620ac11388531b5a44040af80490f0619fc33d82330eb2028c1054233836206b474381b31e2206bc77181a31e5e36b42ae8541005a1cf43f087130e9e08cc594413f8046006409f8095045604fc424889110be41d42d188cc82cb20dc1f988a0827f169c83a8259040606c442f88ad01224a6c0f2822f027e1334448853502ca20dc269850907e6229c79588a10252171436b416584b2217c94d81e5036222b42d39075040602441178891027e19e4266853522021e0c3ac87730156451414d8165022e082c2db84df0a123cac46288cb0daf43bc1ce83df02de13148d0815c8b4f1de467f413f909221fc09f88ad10be09640d881e51e5a06c40d688ad04b2217c0f28e8703663c4409b88910a6a00942d381571c4e031c3bc8cff07a21b5c79291d51e511de642f88910b52168c048875d845622f209fc8491122217c83a82590046006409f885310a219e40af929710b104fe42488ad1122217c83a825903624a7c44981e50236462c796877b0ef21cdc3ae813f0b4620dc4548d3710ad4a7e42f82591122255c3c1877323164a6e424887e9a6f00648558d3690af02ac4504849836606c41568127250e224442484e710ad21260d981b1055a049c94f929b250e22b41158848a53f06cc0d882ad024e4a7601180190129215e2698856a53706cc0d882ad024e008c00c809520ea224442f822b0b4622a2456c89110be41d40d981b1058e0b2c456927910a5237611588dca53306cc0d7828d24f5387e3d591e28eaf18ac70f42358be21d5c11a51959dc607f473f5075844e08a4469c88b080a20ca43cc1b3035e0a24427c26f04da1b2c0b6830a9077217c43f82bf109d096643c822311a609641f98225107532fe26788a2861f009400c80f084b30c3c11288c684af0a6412b825920e92366270886e91ab17b416c48a58dfa178a422c845090e2292469c879061e) (ReplayFast.packedGroup 6 0x83610688fa91a71cfc23c48cd81aa0422465cb35134e333a463cb7704f22d0a106c20d07e629e2462c29f0269230e2a58524917b1cfc23944b38966092a459c8b307de22cc2008b088daf164c1d944c189821b5a288c6a10a211d562c487548caf195c49248bb8d161322459caf107e22baa456c1fd1d3d04be097812b004d11be2379160915309e413f8b3e9143191c32c848d09be3faa157c8b3055d227e1138a48913b066c21148958a9a331212bc257043d22461078d1490f7015c0298184904b012c1b4882490eb14f480a4825821600ac0324821854e0612406c54921c91c76225871d2132220a3f0c14503091f2623a810101e11efe3df87c91cde111472c47c9885a10bc73047bfa31239e23dbd1d3051a41723b3c08303090b0e33c82c31239131e2638a7d14ee168453f44c798d62e2c2d48bae875b0ebc1d68593098d188631b849d0ce5002600486208ecb00243df472780124a2238fc0090ecd1b960048d408dbb002467046cf80123302363c009146119d60048ce68c9f002461d45fb801234122f8c00924c508de0048236883b002420e4597801241522bac0090bf515ae00492328a330024592450780123fda282c0090ce9140e004887a8967002489d44ad80123102211c00922e10ffe00487e081af002406b43998012209219bc0090f6d0c8e004856a85cb00243b242e3801240d212ac0090dc906160048184847f00242fd842283930f8c8a841a7801218841a9410f8012429c68a8597010a06c401d83cd118222345f585b1015a4634099819b1882451a073cd1521f502a628a839880df09fc256404d92a22ee41f98948801301bc43a80a905c600240d38c211a4a32041b7854d009a039c08791f523b618243a183ff241501be43a80a90a06141c03741a790ea02a4171804d0012069c6028c79005e0dbc1db853f06421e448108009180a039c41441a7834e0edc93341a781ce30640c1d1f50e864084414417f8e86408490b41798be208fa0b8c02d225d046623e848f136d038e5ce84871369037e2a48d3e801300240f0850501c6037c25189d318b622446bc8c290056013429e84b3104227646a184370f923582071c0090dba0784367866c814711f44cc4009809a078436380df02e221d4054800921b633ca004c1e101be1b1c0b880a302f221d40548d2b0012436c69440098d8e042c087802b00ca1c7c39383370a760022051c50506b2079c250889480130324189810b0012043c01581a701ce21d4032871b0e3e1c8c3b187090e4e1dc43f987350392028c07182e50afa095408c864f209105e60f086c701be05c443a80a921b630620b8c00901ce34ac28280330a7e05c4612889d086a12842518359064505c629f803301ce141408783750a3205c42518647214a1fc4390879700ca2034085843519f905c60c1817f02e205e42ba8d610fba3eea44ec033182630946148b0f22060cda44dca431003148484e41a98bce06a2191c64710020c8a28cc04d06fa043c07385050a3220ec28d8d16913300840fb448591d6121447648978fba2032448c18302fe05c40bc8890846b0a5411a48959a5a0df460c48938a964732448c5751852042c62d41c5838a15348928cc490eb224443a8503009a2fdc2ee8a3e912321d42818b1109aa282a43ac89110ea024428184cf1232133c281850707e62c1a448c8750122141c442488996e60fcc495488596060fcc48a45bd802a008407840a78b7a029a43fca9709a62a4243ec4df099e2a6a39dc73b226d21e65be8ad890eb2fdc43a45bb845616ea43ac3c70a06141c43a83f1176a133c5d84875878e140c439cbc7099e2efa438cce3160121be57e83f115ed21b651783f11465043e024804b021d21ae009921090cb12348614073890e0fc4039486388f6218c1f889d717e211f46b789dc90c711ec4e4847d091a272c6b789ce90c321844c3849915712186246848f1311185e0a785b4801f17a42a1869d0b12185c40290270ec2003a42fc10b18d111c6238810108e521661e788be8d8b04cc3498cb7056234543cd911a8417082c362913682cb234c0b287050d921bf42d34165a07a059241cc68718cd19be31b866e906733dc14847839ce23fcc72e45d9860208ba0b2c8330bb220e43c1822902c9176641988390bb21e0e1f988c68bb34a7441982590142006415b85d905aa21644368899220207943c1875921e2229242cc3f31065176617a91550b4d0e6e2ec901d0735014607c80fb00a1215e11482e090a325fc547462180b21882424c3b10b261ae2421c0b9004d20fe0cb914888e311c43d9863b04951e962a591c90f491c5634386b48b031b6c366866c8aff00fc8ce40518e2a0142287c5810a1e15fa41dc02b16591efe2b2923081fb1efc07e4315862a3e7241bc31524691a2e18a868a82630c540984835862a452a092c315024920c618a8cd6905f0c54920482d862a448a415c3152055208e18a90e08fd70c548b647e3862a3522208c31508211e7618a879c8fc30c543f545cb862a172a3bcc315218d1d9618a908a8ebf0c54831474d862a1d323abc31520751d3e18a900e8e7f0c548084027862a009a29bc3150a6d1cbe01885e90e5d15ce2b98da08e7b13542074713818e17a439f46ef8c6e127464c46d782ee49f233fc4a3070d19ee0c68b208c6710ec7e045ef80b6)) (q (ReplayFast.packedGroup 6 0x3f24739844b1fd91b2636986c90cd5181636d86d50c0a1042618c42d1fc52f2e7e391831da92db620883e4961f1b541f24a899fa211247e64a3394662db466d8bca920324041f98a8881cb0dcc072435d86ba2c3a1ccccdf0731043e3e1810e90bf10dc42f447f832211fa5cccdf11861280e5018b98981f0da46074bf788862fda38ec0330e39219601d8c748f8f1bc4432453380b214ca367c22b02c912ee25d83cb0a420ec4010852308410c8e0e183228cab0b543e3447f88fe1952244c2f10d9d01be244806e937f0fcc4df4b6996d2249a7aac07701793cb605e81849aef46d468a842302a20f4a673c43919cd2ec65d883f312852f3e7968bcf1aed3cb67e38fcb0892396a78acf151c6e10ac7bc4eff878e3bfa3f7c22b02ca1fba673c43f19cd3ca61e38fc69e2b109c2208e3c9e2309c46b5874e99e333c40d7826c9e1710c46338fc49957180c6559022905b35ac4164f01878a3d9a77fc3c51ef9270606c81848917122c4e04b2f8d761c5427e4a358e7e11d23f7c7790fdd1b767858c5b219e1efa19cd1730671162e06b86dc86730ce426f84e11469127e23d858b13662e4424f8a2693872cbc241849713852cbe59789b09dd318dc5fd4d359a6a12d262ccc5904a93a5652d8e9514913b8e4ba898519b6258274fc6fd0d712d9e01b8b669d37021c0468026913b0b8444e82da92fb041441a497792ee25f274ac2c913d13a1e34489a09cf31b5435c4e6f9bb20dec7d74e5d80760f444ee48d591aa0b8272cc7eb04e50c8e1c5832294db051c22d497992f22a1c53691691505367e2f1903d0e1935e601d8cce9ac337447b3810b1c8d2f161a383491789354e09884c4942328141638a109a930064949815c9a870afc5024d41a36626d40fd8b749a7f3da46df8e9b243e3dca501c2b9058a280a4edc2f10e9e009c0c280d904e927564ea84d313b528ee51d91ec9a6f2a442514c4189460e2231fc63f188134b6177818497bb3e7c7db8f5117ba394a679ccf3040233cc0fe8f2e9a571bf42f186d523c934a636886e30bc534964da81fd16e929062678a4098a71574629873496df2dbc0fe82011dc5348e2a088fe9a0b34141bd836f1efd32b6656837b19e532b60fe82011959345e78a81fd1d35343e39f803b1521306e3658c1a9a0b37041b68dcc9a0346ac77b4cff8a520d5a607c541181d33f667e8d9703fe366a67ec1fd040236b2679d0091d2533161718ff485bb051c14f82dc981f00b46074cc1805a23fa5c3c51f21c52dc61bd8d9e86c70d8c1b28da090bf00ac42f4b4d86de2d325aac58d16a92dbe73e81ff1cfd2d5603a83d7240e23225a6c04920cd2cbe2438b86934716540f949238abe2b622b5c4b50932264a155c9a305de248c155856b0e4e2cb468049238012248c0c242a3965e0bc415282a319892cee67b893b0f652cbe17881f30c9e1654660482185e2041c410905c935726ac8dc47cb8f962d341608b7093570b1416582bf16a9268e0f981f10a523ee24d0c6fd0d6909ee4d189bd134209ec4d449a3965e09e413f8b3a9153478445489a3135522a64548b6e99e3256c138498f853a0924297840c8fdf166429b44198fde10644c74ce7979e39e2670d09f20b9318e3698c62967f2cfc3274835810e20d2152c5950549318e2cc895a8d271a4c6314cd78e061882667c59701392d0e00d8b42998b0614660c26704a932fe0a385970dca004c04c42a5854a07ca1d0c3a1203532ee1f48ada88df11bc1ee818495ef0a3c57b4c9b80120d52640c3230a311abe907824a8d531aa4357441b99a6106a63cc29d20b931a6634838298d714ac8594c698712127485d44718f3611c2633c4470f7d316e3df844b1e153166687863f0a6d311e7e58f7b1eaa3f2411e8f009213243446f8279121131061a3856e98770ff45b4c3f316d130a601c8bea984b0c542c04c2187e225322bac5751663035c85946af8d5e0952454c8a904fa2cc260cc2a3028e0b72609cc13088e11247c04c139efa112c7ca4c05888a39025fbc44b08923f1a5e7c441088610f47e74bc78eca0d4a4adc6410c7a14da242c95b09092f1634584c9826213225dcc46721b1253e830894e976b164c12a4b9d8c360b824a7c3fd129d2df680c867096ef0c548ee4b518cbe199412a4b438042042259fc2a303092cd61488b2d8cc219a412a4a2f822228ba237c05908dd2c9650f82bf16a12a6e54d8b251f6e19347d74b258c9619447d84b219fe63eb42238e4e961f00bc29f8c0e8fdb28643f64b07961e2c1c6ee4b0f960e0d947d24b0786c60dec6e94af7905e19b254dcf751ee619247b7423d8c9614f411e4a91870611a41c44a8f870649cc1c44a7980f635ca518c079012928be0858e4e93bb01e46a949d983860e2c0c2874f0a31275e37d86b4939705d40b7815c936f1b4c364866c936b26d46ce837b1d8126d61b6836f1b4120660a8814903090396220810d103203943cc800b0e4620ea1ccc07b0732267a4d3ceff162506260c487e4873301ec1cc814d00ae0ffa4c4c44b169125fe0ec8519024e124a4a8ceaf07ae3ab2491c46906a1247629f8bce91ff01242ae91fa91f700bc031871b076e4a0a476c597013112de068802688b7030c060818488b31f5c3e987c10f8a116422d86c302c612da192c54f064923ae48a88df01c223c246cc7570d65) (q (ReplayFast.packedGroup 6 0x3fee24c84b497872f0c1fd8ffa9b0f03bc6fc4c91805e00cc6c34b9799220fec5cb50e795d243961fd8af099b72bd456b8cdb140d3cb66fd8d210a5622ea132c87b04ca3cb24a7c46121b1251e4a78946a1c711147234fa19caa111c7d048339066128a795c173053e09d26f6c5bd01e21d3c0688274975f0dac7954b9b9bda0dec7e84843975e0fc45cd40b5816a210a7fec05307c92f0e2f28ffd1715218e4318bc296431e0c5904373809e07a41b98371185d4386202890e8147123c051436b86f20dac1bb8deaa09f1ffc4494aff86da0dbc6f9460195fe18a4300916e9fd31d3c13a4fe78d0e445a7e1cba51452136c5cf46339fd23f0a212c4250c653f0e7e1842f1fa13f967f78fcd08663f927e5d04f0f4137c658b84d3162130c658884d115f110962128c31088a37c2618c42518623f2a7e7c4cf09be2c8a57dc4dd099e2bea7dfd04b13a518ce8b286331f9e109c7f34c87990e39427c4c0d50965316636986db0dbe3162624cc49049537c62178fbe951b37c41fd8f8894cb2a3453782bd14c9435e0e1838b02a2052443d8898932b12d44ca827f15b541ce0a688ec913305440a486e48bf741cc2d742a98b2a0aa444c85faa19f1a2c26550638dfa455435a4f99878a0eec7cc4ae7809215748314a1184063152392cae714211bc64af87250a6d194e3788652a18f00cc0178d8aa1771d5c35a50b9844a290a85ac4e10abd1d9e03f8766a16730247fa4a1994321d12604c017181142be14f826ca13f111434d80aaa133100c486450594ea1412616d0b3185941ae3538726a0af16049254f298c3a42721eec1e307ba3ca47c0d1390b013ca692583dc94eb08ac0b285c10b8630921a5c3430696128252fc2c722d126164c28a5f14e9360647783f313e526ce08289b29853065c3754c138b1248023edcad720d612d2055c0ab0fb530160ab9114936702e48984657982638dc6028e4487bb0f7425386571b023caa32bc1e313660f74114827b007208ac60d882d0cae171492149b387ba36044d984a720ad26ce1ee8d8103c600e4253822b0baa37247778f7b1f2230a4017855d00fa3e0448e493d8b1232ba472c3c51e51195e32b893d04fe26cc472508b91c2100c13d5073a0e60c8247cc2251a29203e53783f311f100f601e90b087bb08ac0f18039101e30f41149167044a34a41c1908b213200242cb81850dca02641ee83d2a13334dc1c4508b8456459c01c8c3d070600240ad908b1522351445282e0901f0e24407909909452d3e16082c7169d42661148ca91315203e62081e3045208944074c299f2237247778f7b1f0a00bc2ae83bf1239203e01c8359045605942ea83891a5245541c18a91069211841a0908b024a427c3728c29213205448b790af1d3e1f2e3e5880ea15f3dcc6df8f671dda00bc6aa509f8456059401c8d29211645547aa808b0ebe05441e987a110020eca845c1a12115426e19091e9123902ae83980aaa03b00bc01a8d989a2f407468b50758a8a30748464d8188f608a46c090751446326411d863709062b0284ccbe9007249226c0d0751b0211ec84c8c990c6e038a84cd0751445422e2cb9252a0eb11ec1c45063a15e15ea6c0cd811efe0df46e04d8186e20dcc6e64b699b0248fa494c92916d1046649a83f31721038e08c80e2a0c3162491e505f891a12d23b7d2770edd2fa61e28be88edf3dec8c18ea2850f0a1c3b7905aa0b3035412550558a9e3282824c34900b92606916923a83df07bc10f497b92f626027c0c3b5013113062608184887f10fc71b84431f0140ee81085dd0a1d3f260aa809a8daf174436b4239818e08e2795cf2b1bfa0db46f34f2b86f60dbc7e44e8f9d1e08040fe8f2a8daf02ec10f448580fa1b5a06dc48501b526ce1f989b2a06b09543b28644a0570e145d4501d83fe08047425015805e00cc6c4499fa1f624c221fc43f08823912067cff501e6033c066845b133d186603d809c8c2701f41e945138c32144c309501180f6403e10990249d1f3a3c0ff8eb2a013104410250078456243a241c483092e26627fbc69b1b953fce06c82b29f8f03541264fc58e060e02761c41107bd290627084df14811e0e7f98783087a49fa3c1cff325021e0a72dce5b1cd210b47384b2196423e6a673cce7179d2ece2188fbe9517157c5ae492987fa0fa4494448587fa1212543c5e3207a4162531d1d11d8528862a0855d1441254e54583f1080a254a431c3f1176501ce5f3807310c525e61f88994901f298c543880f12f132c68168cb09f8335142f14fbb84c20a7c0c2415386860e7c29b414b82a6052c0c24f0b829e051c0c24cb385e203545854c638db6318a592cc1709452a2e4ae83f317c1285e1f48a8a9383009c06ac0d513811efe50b8b2524091b7636e87bf08923c2a403c8df090e245a2c5c8070a5e32ca260c4c10b1534b684d85f91893036406a8d2d04912ed62c783b095131bec33644f1989213c4544458f8b1e2ed26c2c4011709273690d8d8507de27325dbc55f15b9164e2c785931659251e830894707e62eda648d22922fd244e648840507e2244a584c3e916113ee658183f116253e7613f84b49f2b1a9c3644ae785960b145734f698c3a0b92739c5950b222d426f8cafd080a244266fccdf1a2913c662484f1088e3fba127c2a7239e093a245c4970915337e8a385b098eb) (ReplayFast.packedGroup 6 0x110c5844f25803229e42568cfd232a057c5e0472fa2e21cba5eec0bf0e4a2b7c5ee828d1df333dc4e94bdd8e4a08ac1488de1219e21bc102888d0712439a397cfad1e5a1cba155c2ab05120a34401c1df1065167e67e9195235e012462d8eaa85572f5c23d827704560aac11382910e4a191c8d98bdd0bba2b8c4ce8b27141a200c58942ab83c22f5c23d8277045602fc4468fb1076a02241e8822703be088c06080c305221c943348c4305560d641bf8ce31df22ccc7dc926b1fe646d42cf8cfc855711ec66d8f25195a072480782aa9f6300ec2499203013a01e4113829108b6042424e91289f470e245cb4f15858a3192737c3fb14f92b7e7378ade8d1f023c04481b30d1e288c4e983870e7e0d2401380d908b51a3e05f81df0d1d02be1a480ae99ff08ac67f4ee79de646bc6e84cff880233fa740c69b174932b66568cfc978346ac7054bbf975e2efa542c3f715091c4e77d8ddd13363ada2b2c55d0e25027e2b2809e977f08ac2634b6b8456285a5abc03b13ba116a542c40115092d5602c810895072f045418b6b177e2abc80f8b568b3f167c2ee8ee71d8e3a047498b551d953b9e0fe91af1dcd359e13080830309039e073869299ff359c53840af8e7e26ba056c0af016233fc05643b999b240141dc4f0d894642f42534b0587e22b6c0378b0492f708ac4bd446588ca2cc25e9c22b21c9158e2ad85631e190fa61f48bd28ea33c543a84f9b8bba3b5a7a6cdd70852377a77bc38b1866266c649435f9f623e8c6ec8f4d1ede3e6c1af8ef6a0b319c45fd862697432e849128b849fe72b8c8688a0c982f305c82e4fed8cb2296a7f2c4e109be27fa7f0c53b0bba1fb45794fcf948629e42978c489f872d845148fc310113d7e7af87249efb3db47ba84331ecd3d860d7805b004d3c7e11190e29d4b3c7c0fe8ea49ebf43245014a2d935e28b277ccef91bb646ac75a4f4f9db607f47a14f41911a338a79fc54f24a93c9625c8b0710ca1aec3924edd940e292c56b90d315d927a65018a5113d243445244e959efa3e2c7204e839b4e377c6df823d1b6d36ee149807098871c948b88a731491020e04182a718863f1a6b6ca7315c5316662c84788ba703542e94a2d9ada276a512ca2d07f628926dcc3c9163134e669c8dbb06da36e269cc37b06de3d5a680cad715de292c39e8a068e4b1c9474a45d3a0b2174c2594bd7844e0b82388c5490e21183e64e81e28a7b14f43074b099c06234476e486f90de0fec58442359e7e3eb47af8ed51fc2162411a468f9bb23acc7378d008987463485381f70d1e130a54ccf411fda003c7b0460f8c92183a540ca991a89285e54083fb142d093e0c280d5049d2c0682c8d391fe51cbe7da8eb51ca21cbc7a7490583fa3c9231fc5c30c7d1ece5eb890488e31ecc23847959602248a30ac55706ad15f604d815111d90c7e18f91db0f2a1e443ff90210afa3b7c8c98e968afb15f428b855d0c2a3a0a702c3411d852ec64a68bb08967381425949d5821a27527bcc09b006e41ca1d6c3ad098935162af8a488c831b6c67b827502063512091c12302b917c632085f0935b004c00e8a3e934b26944d64dfb88623de2191c32303b1338e1bf83e09647109c708487190e2338c2688b22929b0fa41fe894c9be3448c25a4ce781e246748ab4b0199ce2be426f8b0099cf13742718b168c6718cc7f240e986862db2064c0c9086203a2599cfcf1be1231e59988c6846b07ec11a4c2188f6339a5cbd229172d1e0e23d8782849f020c1274a419842133452043958a960e52007c1ff001d11fe13f847e83df02e48ae40b3816607ba10ec591043912de0d984b691170594115888a91bb23740b2475d8eba059245bc165045622da5bbc52b16ed352629f92268833148c20c497f85de25fa47dc36f11f5319e0cd8d4895ef1c0c57b49d9835e27620c4c36f0311212603e884898b70dbc8334c21863a316a237c6df08dd290618e8c66947b290451e42a9a01e0aa212ec25d080a30826f2d1d3070d348651f83a099d734842918dfa94c72d4c53191af1bc92cce13f8b32947f0d1488b490399d6240a479ca3f09c2133c479421f83a2087a8b8ca5b09ce27a28b6c1df0dae08ba8b3d00f04a9459693784a29fe7092c7f98248a2c3295c20288f4a2af033423c492d880a23ba154c2a904a92486490892ca153092c12480d92151350e0e6822e9407280c5658d431491282e0ef8cf689b3282c5288b1315f22b7458886f709b1087610e8d38a29708641174c3195f630c28a4c037242a03c28a2d14507113fee82f8ffb132d451691c84a298b31b2c62c513b925e0ff443c513183a6040c09e51279b9e37042198dc6a24b07540f15123940a09fc4b150e38706474c0f150e181aa091a867ce6f06ee0de46ee5085868617341ef4f2d9ca2110c7da499f933e408a5e1d0cf21c22bc2570c41120352b7e7598fb11dee48646ec4abf8bca2f0a07ecacb15c22afc07e8ade886f39c47f584371fc1348669081291e59130622490e288af151c22b908488c7119423184c08543098c150825492bb0fec1fe895ca22f02d41f250cf8802100c48d4e0585de091a4e3c131219d125624a8497138d1c1e079901314690e8601380b507410c0e181870697372e6c1b6836f1c094456723810d1ba1440e3f189daa1e701fc878c055017943be47884051419)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a2b1c1db07b914c68e98ffd03b114b62b18f071fad120e53783f114e10cbe27c86ba804b0094197819b018210761718bba87730244067432f81de009218fc59503e90abe5428e6f14ed038e24180e28557259c51587cf145104f609e89ee854b08ac11fd0e707ee100457e41a38bba394a09ec40113f501a611588b2804b078413b802500d2089c0ef813d03460a4437d8e21054a08fc0a486ba847f115c0cd80c10032021c0468091017e116c66c873f047e13341ac8389083a17b2152c6fb1c420234048822b205e14846ba8660834700640608087011a1d3c40c86ba827b03040ef8227004a01a4043808d0122078413b8a6d027a0a340d18457033602fc11f835907122a441c1847b16aa035c4998c310bf908fe11590e7175e12e423484a08347056c04881a3047e0dfc151c6c9247508fe11583ab24ae21ba0d1c091225104f6115829103461d3a034c0250122066c0f08277045602fc11381df04460304034823f051a0a8c09e84570556049c09491b5054a439c1c4849d08f621c420e85fc8557066c06082a3027a115c00c8087011a024413b822b017e33647e7928d099a0a948738389070611ec25685fc854b46cc6a0875a8547438462481270d1a3f3c159413d827a091e53c8127236904f600c80c10122021c046824702e60524092812900ba21c4196837f015e04f41528e91149d091e93c819b003208ac0488087011a116c66c873f048e0024151837f054a1d6c3e58e8f07f62f9a152c22b017e2b7c5cc8be685471b841974247899a09dc1158865070e11ec3ca855f055508fe00c80c104560244043808d033609dc148874f08b620642118125025246d483e8247047e408c7e386dd0a5e29741dc8a82847f066c67b82750d961b6c11f887113a61b745db4247848e2ef47e3424799ee21c44e98a8117fa3a3a034c0c10446089c0128087011a02440cd822b113a056c034828d0546091c0d9879b01aa3f2c39f86dd16aa08cc1c184b91741091e15180c1010e02441158247054a35a48a88b351f450a8e060808d0122066c1518247177a3122151d17d1485091e16d8147012234c4157869311821b541028207845621ba034c2db01822274043808d01220a443a7852d0a62149c29a85a7250e20dc36a820516d6081c3ae85a911b900960f080bf048e00941518647044e0a3437d81df0446030406183d9076a35d4044808f09660c7c7c48457003201a47af80270086167a18fd28b13ad01a606b80691ebe280c0958a7880d3115c8d9806914c60c7a2f6c47b0bf90f6637d8b2e8547009400c824703c2089c0ef82230182030c14882a301aa0984131845b0b2e0f640478027145a12cc22b8043076a045c05f859f140604cc2f68baf071234022f6c4a30692129a2cfd1b300d22fd48ed8d9a89670f4435d43d985460a446b382610b2e09dc04e803b07b22ebc1c48a4b15ae281c162871287b3045c23d84a307b204cc51d89231a8a3504680855f07060d0465d43d988ae02fc50191b30b3e27a2155c3fb15c50a8e14880bf19ee20cc4e98adf1ebe29e494581731aca1ad2034cee71d55009612381e104ee0094113828d0df60b6434481df0446030406182a303660a7c06a8c4908b612cc03482ab0112023c8f788230e7e00241ec42ab80d211ec291852f03661bec24988cd0d662ddc24e8469099a12e45e98a8a8547030c06082d90d121bec15183930c6e0aac8f78baf0712038c76e42ab85b2124c90182ab021200ec22d8baf0712045c0998d0085470b6434486fb04ee2cb46b48693054647bc22b847b0df602fc35984cd0bda0d6424e8a670bfb298c5db45ed88f635146928edc85470b643448b2d1ad21a4c37d84fd0d65009612381e1044e077c11180c101860b641488fbb052233dc16c8689106617b42fe86cb0db629a415183d1079e2ebc1c48555004a318a2fec275130606c43f545ed85b20aac01d8baf07122ea476e42ab98720aaa2e9c07b22a10aae04e807b0bd9091e1138bd7055606cc0f08725048e077c11180c1018603542e98089011e009c347828d0d9237843cd8c4921c212cc295852f0bfa1b143738a43146a0acc08b817300ba1cbc5d783891b0e3f0a397c88d07a208141a78359045602fc56f8fb916122142347c1e105562f5c12385d30e4a1a3a389c0bf14462b7a2e9c2ab17ae091c06180c1044608ac2e9828d1bc23124870852f0d8a1986460820510dd174e14885d304c235e22e9c389177d091e5eb82ab036608ac1238089011e1c4c14686690cc2077c11180c101860aa462480d521c2174c346802713660acc0b9813d09411c4e123808f01122f5c15581b303c20a44801826104c6116c06080c30106440c801847b0e4a09dc621872f08ae46cc389472f88f60dfc6568cda8e2708ac05f859f14ae1774389424788f62f5c15581e124062f0414686690496091c259868d03be088c6b4872f17c52f0623d8bd705560784148900304c2116c06080c30106333c397c03b08ae1c948d980bf0b3e310a155c22703c22f5c15580bf0e4a077c11180c101862b7c5ee872f1df20a42397c0bf15be433c1da86470e5e115c1c48df9063e44544c8472f9bc21b2432380bf15be433c0478089045622341e8820511660e1c7dc872f1e4a2c248da8a43222204ac2978b33084239ac7da4b0999fa46545e08049087a) (ReplayFast.packedGroup 6 0x7a40fc804f1a520dcc1c5842703c2468c05f8439185635fc6728d031af60dbc11e4439871610e43358c331b060f0c917466b871615242228477181a30bc1b6823c88ef47ac1c544398716342c6088d07088a317a213cd2923460dcc36c86d10d6607a40e3804f006a1534176896b20b61d243cb80bf05de109c21c8091078a1f2a21cc9ab19fe4232213c38b169a30520f4c42703d20c3c694838b038605f40c086df006e129c251837f00ba11e4069866b202507a621c81e9084e34a40be86df006e0c3c4e984750e0e11dc06983490cd73a6c8d1443983d2288c213c3730da21b7c3358d290dc6060401b80ef084e0dfc1f291a5012221ba213c32d0122468a1b9d1b105e2349c8d6837305da0a4437180ef2496468c04890ed07110dce1c581c306e607a48d681e286e73cfc0e3847b06e63cfc0278b490872109c01b850b233a358a3adccb51eea1a6c7b8447188e2107a160cad50d2a1d6c16082c7159510ae2158ebc8c03049c3af42ad824e1804156421d87be08741f04769841e078a3afcd2d056905de0b98177167d067e37f819e86cf006415b88ab114e0d9c429472384562714632827f168d067e0cf830a8c1704c421045e18bba3a9a0c5c187031625d22b8c5dd1efd15860d987c3010a2702037c4b500de294a059c5370b9602ca28ecb430ecd116623e840b099e116486a440790d6226404d427d8a9e2eb212dcdb1080e09f4772804904b63a3405f8f3b0aba147478d8227180e3cc401787228a3b096c0f08e8c880f096c7468f3b06ea101a20ec44b1019101e6038f3084fb096c0ed8e8c84b7096c13e81df1dc9096e79d8f1b04b638ac05f8db106f605c2140c5ef1939096e6d88f1b1e760a04798803f04fa3b940d780bf198e47d490f87491e6a1c842b6805b06f600040888f3906fe0d4c64e80b104b50da63cc82838e9647d2140cf3b018603046d8836f04fa3b9405f82811c5605c40ef8f1a82e30fb408581708503331c20e40f39d3603ca13ecdb11e7602fc2a0837b235d096e077859b0b7a066c3af41718ae20002005cf651b7a05c471988ef1d32002c775855d06f6248c7a9854104b615ec3f9874b0402277a0b8c00b1dd636f44778e9902e23d9212dc5dd1ec905c61bd80490a82182c2ae91f50a3a05c43a08743021a1d8c8108b290af6096c31785e10ed1011e3d7840680173d94023822303be3d2c6de820f1e2623bc74c800b1c6609f40fd89231ea509f602381df1e9607341108a49197225ca005c8ef1d3200b4789810b07da002c3a481370f2e026c1da87e51eb20e9c46981fd019f177490040658a82277c1b4817e808f36f47b288ef1d3233b4023827d23ea1d0c81087470ee21d243908741205a00b47a98541019e38cc03287a91eb6077c8e98f4b04a2042c4b982c5050109f609b8f6511de3a646de80471ea647d43a3877100ca051453c928d1e2607ec0ef8f4b0506474c5228f5b0ac209f44b9428384a2417452982831a6a1d6c142c63915110a0e17a806f050501966de8f651c66002c08581df1e95002e4778e99006215048fa90450e92002c390837b00c9011e0ef8f4b1eca23bc74c8dbd056e15044918e3307da042c3a487470e421dc44128f5b0ada016c8e985ef04a20d544cc8281050a0d6431686f30ca2182c0008047226a0652491c15519da033a477cf651b7a301c7ac81e11e96076c1e2922f1dd51c8e031871b0e461d8c3f98735214a0944843456383c2158a46ec545078a0dbc2fd432b879a0caa469c5890b0e3cf23a6c2550e4e456c3a648cd88f649c44e948ad975e2b0244fc997096a09fc56e48718d9647da425c3c520e920de51190e89067274c25184be904722b478c47958d12329a3c9c5290a42456c46c475da42a04220e7c1cf045d1cee117872f842a078a38fc465030916460fb81f10a52164417982e48e2726dc35946e1803225f2364c22f051e4712037c9730d92295c20288f500de227a364c22912e608ac47a811514911b166db869d1b7919366a886510c9a3b7a35ac725153510ae2158441164510ae75d842b1c191a3e2ee836d0bf51a363cd918d162906a618981a8890f0dec62a445d81f6117222fc11d219508ee0e1838b035e3da209ec13d13f608ec496413d845604f4425845f0d1e1b146c089f10652456460483a08477117c4fa822b13f604f434783f113e227cc11d80b1099e402c4fc413d92c2121c09e89fa890f08ac2e28d80827b1014477822b13f604f41f8868f13e627c4058822713da121c4fe849904fe01bc2af89f7068245d435a4487845627ec1f889f3044e27b42e485cd0dc6212c4fa848f090e09dc012855f10563f92243c9ed109630944ff872522d1117e4f7813d08061a3211dc68f13e208ec1ce89f908be1b144fd86f5080a23bc92b8d3312c20cd44fb8193090e143422c840b13e9117e34783cd13e108ee10283df11de0cd40cb8403080a27bc4fd83410d8a27dc1bf89f5114a11f44ff86eb0fae1f0488c89eb12c2117c11d89fc8d8b08ac477840312c227bc1158d8107060d044fb822b1b02171411489ed11de492c4fe8115822a48da35ac9f9099e27d2347c3fb07fa27ec346c22b11dd19860fa88d48917122c5c245fd8f26459a0f6c58903d917b631b88d28b4f09e4561459f8d9a39e2173c2e701421cea2cac44707920712131c25504c6)) (q (ReplayFast.packedGroup 6 0x15641224045808a01b438440a58c5e0ba407c80c7035600cc18687770ef61dd43b5881102d21f9c19d8cbd014a15642eb8585041216fa383c3751aa9063e39c88171979057e0c7815f089210c47f146eb979e2fdc61084471fd51b8e38888828afb277422d857c876f46dc1bd83b6852b0a543aa46df86de1f42354c7970b4a1f922d6c049005e0dd447f85a517e9162e2908bac8af315e410089048af33a240ff8eaa8a7b04748a945338c9214f428b8578897719245e444438eae1ae21f5c4bb205e005400b858a800b00140dd435580f61c6212dc3bb04b50b3e27b8930859b10a48e5425b876a35c489483b51ae20f1c7ee825b21b63f7c2a185330ca239941aa81371f521a7401d81dd1d9600c410081bb0e8e1d143bf9071059e0b3417a829308863f6c1bf83eb12ba17542d68beb0b123cea335c15108ca20621f5c22b212a29941f58a9c8887096c2218a968ca3055c2804533878e3f740ad8355878e3f7412d83b50a01096e1dd83c71fba35c472e8355076a096c102822b017e436c7ef85431aae116c29986a91f5207747658201142d14ce6f985331faa19440ee8eca8ca3012c1b2860884b7436c01d8d75180e056c76580ef1cca027403d825b03fa33ba1aac3bb1ae20f1c7ee90db076a0d5445f8d7486ab00ec1da88a506a9106629784188167008c059411f8626047a0bbc17502ed117e26b845e8a9b071c7bc401f803e15321ffc1c707fd0c7e18f91108327137c0c9462985a631da04ac037012a05340e387e084cb0bc413245fb8a76426a076c0ed0e0d0c3e1878dec8bb715142fd4573833620d220cc535083115360098a3e8a930f2484f4537803242ea296c7831cb513be1ce8204874714dc1d187ee88e713bc23984b489df1c0481e847795d622cc1f990068327064c24786ea88e708ac48790f70c8e08a43ed8ad70abe0ff41f98ae915d617142f184cd0dfa296484443e987f60fa21b1c57306c62dc221cc42f1b1d10ce76784331c3210c47694433885e112470844279fd20a42212c1e5057e283a1f7c227157d0f0642183ef08022f821dbcd9306da36321b8c5dd247900a6014809486d31c047e0433d83fa3c8a156c129073a0f4c45d9269111d07d612e84df12a5063e0af84368307365473d82ad031e39d40c18e450ce2194408889bd031e07d41c442ad831e39d40fa8e6106e239ea0c7ce7b03ea39841e2847b1b2a063c71182ad03ea398473d8d95067a0edc1b4908c876f07d4730802f1b29063e024802f0a8a1f941ba855d0f1e35545fa86e916f61d8c2ed818f1a1a1cd21b9c02d0376266c3a083f519610d7e25583c1073507d66ca81f50bba39ea1aac0992486251a0fac03b0f9a39ec1aa81f51c320dec8fa8af10e860dfc8108af31cc50d5673d8355030707840ef81831c310d5673a8e7b03ea391433886510222278a0fac1f51cf636542b18e191cc20dd411283551c62345473383bf23b50d560fa8d950ac63864730802f0baa16240fe88dc83eb07d46038e1883eb08ac1aa8e3100762fac1e68e670b0e01ec80783b51b2a175491e82011caa185c61e822503ea46d4294829d1cf6306c2f181831ff2077c78881d886ab16246ca822b02ca17541aa81db1c3239ec0fe923d00ca0ed41dd8e631cce016c03e803b242a009a1aacd95180e38640c18e7a867b0db473d41eda04e07b20c1ce230aba060a141c2830fe50ab60ed8e1884df005403e89c684af23f42018a76847b100c87c40a9a06240b402583d701520cf20fdc73f18b1047e0d590368207436413740eb820609b205bd1330a4202dc6be814d038e2eec86e82e2816f03ac8598155016e08840a681e11f8a0e0436581c7006e16f433a859b0946129c05e834119cd02de0f091b1180e44cc29190b303b60f7411781fb0dae055c0aa86bb029a051409b8521038e00dc8ce823d003a002405b82570fc61b542c08629055a1e844c582c107661d6c08f423d806e46748d88c07226642cc0ed83dd045e07ec04c86d702ae055435d852102ca009c25b8b0b24f20b041aa898b136e08f21aac6bb0eb63df45678f72823f3dc47b68f671e8a047c7b541fb829a071c01b80770ce903ae8a491b12166055c0aa80eb2266147c6038037076a078433884bf216246742cd8425113e0e040ed86cb03f61f241c4835483f714b41c2835b0a7212fc623835f0fb62a644278c73080a31fa075c03701d611ec8d8914903f6022c6038165006e0dcc23d874f0e7e03345aa902a86e7022c0ab847b226614846038037233a274c51184730f920d04369823d8f420ecc1e941fb83c219c20f4d13f0b3e0b920e3c23d21d608f40f4804f1a520dcc21383b7038e10cc6a38d13047a055c21c41c7809e071c2a68d1d192e468c66a80bf173607ec77b443985de0bb450143b7847a055c0f4804f06e60e2c01b843903c2342c6c18c33215648bc1db8d5a8873325c213823d02ae07a40278d2906e60e2c17882ed006e10cc0f09199234642ac05f8d4719f6308c6a78cc9119601241f888fa884f08f40f48427038e10e40f4804f0a92055c694837305de0bb40f09199234602fc23b8c2f182a207c608443983d2013c1b9838b03c2342c6c188971865109e0f4804f06e6109c5a4836f1865109e0f481f9009e13bc0f4804f038a0ed40f4804f006a08f40ab91df0e8e1ffc8e38892847b) (ReplayFast.packedGroup 6 0x57c21b8183085e39a22bece1700663b02027c04f0af919ae027866a8963013c258451d809e14720f4c04f03d1101e02784068def013c3b346ed809e32fa372c04f0e990ee602783b88bfb013c2fe46e1809e1b82131c04f04c51b8e0278d668db3013c7dd46d1809e3312041c04f0105119602784648543013c15046c7809e2c02127c04f049d0aa602782a888c7013c23146bf809e41aa34cc04f11311a5e02788188d1f013c4764675809e40d2327c04f1f8d19360278bb481ab013c06a414b809e052a2b9c04f0ae5164e02785928c5f013c7394611809e2cc22f5c04f1e15163e027858e8bd3013c59f45df809e29b22ebc04f193516fe0278cce8b77013c5e345b3809e32022d3c04f16a116860278b2c8b2f013c43d445b809e116a0d3c04f034d002602780088b0b013c3b24577809e1c9a2bac04f0dc9156602786c68aa7013c33a4533809e193a28cc04f0b2d1456027851882cf013c0b34503809e140a256c04f0959035e02780d6866f013c19b42e5809e0b92171c04f05c509560278254830b013c0c24505809e15d2273c11d0e7912be027871e892b44e43b485eb1485121e1c38bac8877013c0ec85190186311215ccb4f16b60ae45bc441d8a5a1d440858df487d70dfc1e943e1947a135427084e717dd06a622381a887970c2c33386ba8717013c2cd80bd0ce90d762dd8b96865b169c56c42fd9326038457c42f3802e090478842f1892a2e32177c15315c108768e9904b21b1068e8a38d15043901060208e5282730f3492440418082382c6c591f50082362c70581391ca20f1c1bd85dd0a8e050472387450e8641c48108af310521df472485151c3a16ac177869b06fe09f40c1413983460bc472581411c8e04e401d924885e317740208d8b1c16050472381390b0e0eec91e81fd1c4e00ec5f541a382820f447234189887614ca020c1411c8e154c020902f1ca605047238d8b0312068c1bf8e4915e61fa4816878b079a392a0d1c1411c8e393c1e885091ca106260a081e71c8d05066c58141005e42340d18e0b1ca6076c70e87dd03110bbe72781df1c6a17745c141a39ca62d2c0d181fd1c4e394c1ba8545077e169472588911a2a284470e42cd83fa484a0d4c4450305068e2a28c830e921e5c1e286de827304e41da83bb078a0f1c7258e471ca20fac86d8d8b1c9a060c2a181a31c3a394c2ee837b0aba121c2bd82030fd234540d48e268347013c09c83c51c8e0eec72583b5078e39441f58e4d21b6060c2f38543003201f401d8b570e9e362c11581c31122076c7138e0b03fa00b452281bb14ae25cc3a385a10bba177c3ff8611059a204a0c4c1e11c6905061ba8e528273050470581391b160d640c48e47119e1e643a591f51ca5062609c81410182030c6c58e0b005a0d6405f8e530bba348c6078e1d1c920dfc0c481fd1c4e01ec448820f03be07240f891d3104243620c4c547017e238c51781df1c6905066038e471b16050472941399b16068c0c4822b017e394c1bd85dd171626ec048822705de2d9471a8c0702710bbe29d81df03c238746608e0a8347362c0d1822b14fa0dec72941899c8e02fc72985dd1b16431c0c4870707aa387449d835d1c9105060f081db1c6a48bc70e4025809e009209cc27703220bd450387db158218e41778acd05e20bf43c48737028204e4266811d15de43ec65b889103c50bc637686f715ea141457842ef823604e439887330ee61e144f082fd15e21afc112913715450a6e0b990ae838f193476c8ea283030fa48fe417d99c23d82027c181009d018e1f687470ffe192c224869b0a25013e031804f04fa0bbc17982f102fa071c0fe91b519a9071e6198d8313be1d0c810838b0aba20a20bec2f1053605f40e38c2f005a31ec1e5832d03750f2e17782f303fa46d4668432d8536018c027832d0e8a41c402783b50b661a6c1e88d7a8677495429191a0861b2d6425741c785e20a6c18681c707160124178829b23ea18243a180bf20421df42ea91a2838f071c1c58bff11861d0c81085dd0ef90c36178817d00c6013c432830d06f630aa186c30d038e263417782f306f6307c34d903f236a302a186c063009e0f3419642f1991e300c1bd8063009e071c61b8c930db21b4443286b319161a6c2248ba4853715048eb417d8076013a031d1a5053607840be8c030716323c2ae81c723b201241ac80bf0aee018a176c8c7134a273a174c3fb0456232a14dc38b0386078c0c0cc07009d05f60da81c706b20e2c0e1817d05de060417691a5017e26340f1829b113a0b0468c8c150bba348a14dc2f1234a0bb414886d905de0a6c4eb91c324750a6e027803b0db20bbc36882ed0a9e436c81786b901220b620dec3cb07d5013e02781bc83f314fc88f40a5a0de1004560404f809e0bc417681e11822262c89c9198809f06f42b191a303c2013c0fc829b19d2341c0e3913918c2360c08580a4853702fc1c5853f00920dd41e28bf4848b14fc3474209809202fc62d41bd838e06f20d5c46123e5063e10081ff1c0d05a65c289b1091e2a2a07cc0b507c1037e02480f90c92037a07cc37d1075037e8568874814b0dbc06f40458a8617a401586e3083a410c34c86970f1e1e643c8872b008901b601c8618808b1c7406f81870ec22f6408d8bcd0bd2031c0d5844b00660c3440d80a5053616243ef8045031e))) (q (q (ReplayFast.packedGroup 6 0x38450342f78c9200c4461912f0e8e145c3ff8c50800b152c2f3869f0956201440587b10e96001420a42a98456284c4b68279143d098e049808b04c50a8628385a104e70c8c0f1426b870a153c393405380a63d52131c2f3004d09867c98ea30497151c461869b143109261158165074108f612a868b0c9908c61e48cae843300b48d341b38062230c3a487290e821ec469d910d09b641320d5c72522de0b0202bc05300ad062e11e847682671b8c69640f5947221b2041c22704ee01442fc80f503560a44801826103c2030c060845b0106193c2118117026641dc29c81b3027a062c52884b514aa29244b986f309ae0bfc8a69152836702fc2bc8cfd16de16b467941ab80a217e432f86fb051a06aa07ac0510bf2423c37d865f01ea06ae12590a900420aa2041c0c30182020c22d40f5851a423a05ec6250c720a3482c405180a202f42fc8c4d2272116c134826103c502f62fc8be5189a116c02840b38bf2153c0d987790a9e49d2028c6ad0d4e01c42fc80bd05a6302412580291a8608bc2f880510a9e02cc820405180e202f460482d30bf2092c0148d43053a08bc36b809b22721ac41e9807d0e160e242fc824b189a1ac435681e307060a840d580f50e1900a62fc8071017a3024622809b05a6313435886ad0d4e0adc0d986070baa1d8c60d87770b6e171c3bc85c50a9e3fd41e9807d1b3e00a407a8051070606ac1c44051876a16ec25c847108f61f6c25a8aed13222a8c4878ad7140e08c437980e1061a0bdc6aa80511cad02f62fc807118120932038c5f90366042403882d70d5a1ac416a912d049a0924010801d01fe02f42f582170eee09ac60d922b0f260eca05ec0710bf20b54126824901fe007401086ad0d4e0b5c05e82630bd6085e10c8437229502f62fc807105aa092412680ff003a008435682d70bd60cb43bb8273042e452c81e80bc865b01c416a85f9049a008412480ff0bd60b3c90a86b10366318c2a783d2859f08440f840718bf20cb42a782cf20460934124855100e215cc2908933004203fc1d883d324290ec61d884f9227e167c13988a51a85164623d8fbe80e30b3c03885910d4a272c36a832d0aa2148445285a48b230cb4167855100e214842c8859f1d3e272c2d2c40d12a9164616785f9049a15ce27c92148aa317e4124819d0dfe0a2418544378b8a02f2167c32d0a4217e43448437059e067411082890d8d0b3e88e855100f60b3a2a8c43702120cb42a785210b2215442b94591a17244722b9c4a315c6100420283891249154608489d3094609dc30387f90f0e204437c84b5175e0e248bc8ba7080a24da167c109065a1a242a78551059e3a7c5478bc28aa310dc0848291048206cc8258297094e0d041a48027223a0cb42908a43012608944a34437a23a0cb42a885210ed2290a196c10920ed0abe060857284b308ac0b2877883a3406400b91f282a3495c39c4141980e0e22084c1410df61a9c30e861b03a205443b1832d0b4e088c28387770c6e080c12c882f028e053c89c81e30ed21cbc2cb85990bd604247f88389242a0e7c38541d18282051c0a791390d4e1bec0e885a70a0e16cc0f141d182820b5c30d861d055e05940e842af865a0234048861d205e2ebc1c482af115e21a42d288b6865b050435382d50c36187437d86670cba15dc53a81510d92066c0468087018244e40a3864f0437078c78885b282a3080c12c85ca82831bec0a0879509f244746528689227201ec0a8900f0b4e095428381e30c6a34b410d897e83a31de411741cf865a264a0a0c1410032187489c81cf02ae07440f441d78182154a0e8c14d006e44e43b181e303a2154c06086c8839f16440a081d7238a006430e87630e7608bc6a18437039e07440f4823b09f21a5c31b875c83af050430d819b0182193c11186e50446021c046819b0cba075c788859f029204fa372c6fb17f6428c89f8639029216ca0ebc0190c3a1bec32e86e505ca1a940eb8c668b2305040f142af90560d720a0c1e1051e16440a0862f081905063b186670c3a04dc384809116fe40341c482af1d1e33f42bc80e5031e0502384c65f0032186c30e86fb045e1c242e58775139516463b1828f03c2199c32f86fb1e8e006430e85bd230e2eec0a2859120da033422d916d12063a3c5f38405100d1dfe786925a8eef1ab435382548eeb1a9412a4771896e3c423b5c6fb0e251d9e3448d3c8dd7030405b44c185c21c9437584c11f411bae1708725190d06a66108bcf0dd606a473847659252013413f89bf11cd1d8e380822b02ca186c30e87790bc51d7e1bf8aa88eaf0804641433b86fe0cea3a8c0b10ae5093e5cc8a5715fa16a4593405780ae074c127474da2aa1eb239ec12705a2057239cd147045d1cae89484b8897b1b5425e901a8e3b080c38e4115822a1c74483840507e62adc9268ab08e4f121c1c241158e721c9c39c872b10c2261c39e8ab90e3a241c1fe83f3155e2ac42e288a5022a157c55d8ab309a60d0455a839d22851cf639c8ab9130e09fc3934739956e1c7420289068e572ab438e8403120d1c9e1148aaa8e3f32ac0c2471d84462a92388c711132d1c6652882c7162d1c4613c8ac48adf17740324443a27e15bc221470982ca08bc2e58954886f085c117415f886e057c73581828b9f41c43d3421f845e173c10f4439a12e060c21c8d90886f) (ReplayFast.packedGroup 6 0x3e660d8c9881a30f7c07c80d10c09084600c90bf00f605140a684b7004e29e410882e289f73a3c1e88bea89bb0e7c76144db8ce22a6c25a44d7a2c63eda261c5f900a2189a06fc37d01bd12fe63f840518f90b0e478891f1216196416144af9142296a255c7bf08022852176c2ed15d9122651180bc872f03bc2298064830703bc0c1432b966e0fec59c4261813a2d0c2df418399de34d403241418c4619640c14103872e1e7a05ec0bd1b9102ae22380aa817b3e442ee921d017a050477781db1d46040c7c2858707760c3491e8f1d040201ec1078f6f03e20a741408f831d3a1e2a081c891065618c43b740bd817a3e141958388817b161c08181411dde12fc1c48387077617740ed8ea3061a48f401d8f1d04022fac3c685b5041e3dbc1e8852f02aa474c7c78065017a09820a0c1411f0a157441487f10f2e0cac7bd92770fc90cae25f80ff02060caa0a0c1c303c60eec2ae88290fe21e5c3f28c071ef5040e7c88dc9070e0e240a081e31d46088c02d91d3018603041508f85061a3c7403d85d303e2122408144778d6212521f2ce951f1637ea1d6c035192100ce019803118690e3667a830381de0102119c359046611dc2f2423386b20d720c4c0870e9e17aa066c6690605013e0ee803b203200ec119804f029a2eec2a980cd0182153203cd0dd0aa5013e0278b7f0a4223048948149046601e44e58ce30d764704293803b082a0e340ae812500ba1e340c4438d8d76030c5f581899666453c52740798466013c5bf85211182148c0a49129007610540a3814f095605ec2578ce316fe14844608539007601e4219843915f600b401d919f0e8640840c48a4d03fa0e343c6843717d50e367a78af31e6d06261dd825b15e63f4a03cc137118201e457c8b1114a22c0c6188189071a3b246978fd88467013c20a809b0466081a0a4c04f09fa013c8288521118200ec80c841502b613ec6958d7507be21ba03ccbeb0e3a290a027c03b082a01e480c90510a42149c1d68149009e0304043845b0e7e128c2618087075e0f940128580898708ac84a886e809f01e401d84c302f6013a261c0ff00f20eb4829866b2252338c2618866875b026c01d807913ba01e401d90512406030c060852720a612bc1d68597004e01f47c643ad807640640ee843680f301e420a8b7f0a460eb407f888f220a130e8aa8946875b04a406080c3010e12bc3d08b0f075901e601d918f01360274249888d0182030c03c84c91aa617fc25744ab8bbe053c34744778b8a45542814471806208048f8446b810a130c4b84437804a078a211c1fd182510561bf912887931ad425a424da1b211ac10e4235861e0a42105c87d10fd062671681fd1c2904e67f58543046903fe01d81388167411c4f34065831238dc03280ff078e390486d824d030501961e48e091c8614ec2ee81891c6e02cc290854f030601941e683d11c7639042c3869b0b561fdc810820b0f1a38941868d888417390c29d85dd0416386a059c1891c6e2dfc0c48e371c860f341e880b31759082e105877c879306246038e3680cb06240328e3683130c7472181891c6e0f142ee81db1c36362480a8706831338dc1e2836d079102ce72085dd076a0d6429d8e3b07a610541948e3906fe38fc21b87fb0fee1ffc8108423016606240c140b38a7617743be8e1b0a1e313c28d8225016617ba211c4231b1110de6c485870bba14ec2d584238d2a1a6c0c18495038238941868e08882b177429d83d7072e1e7c3c58d88872f161c3d59071072e134c2d5420b9c860dec6c4406583ba362472185dd1c1200ec0328e3903c645ec02d82a11c76161c1dd830d247a38941008beb0ed2186471a820b23a501960328c0f03fa02fc5f58e24879338248ed8e368763088419143a1833a1cf2126ce43049a38d434e8b171a561774589424d8776493c71d40ff876a0e841e3824d01fe39040ee8e09040207f471a8e2500760d521d0c0ff03060ed4008424d876a03fc1268e3d078e39040de83bb1c7509360ee8e09225210a471f837f1c8636242b78e3881ff0f1471b4017853a103403d898f0a5e0b3c1268c4d0c9e005c07f845b0c2d0dc63c583d71c3e1e7a186c58d03fa0eec1b842ff81de060a176c2ff061a259a150c3cd007601f402d856d035e223404c82af024a030c056822313b1040e82e83570ad2040a0f2c3f305d903ae13b80eb0212079460d8a8881f703ec66e41e584ee47140758109050a41bc13681e5080a0fec488426d81d609dc084826d09ee1daa136c0eb0df6042413b8285044609b48bd86710b0226dc0f291c5074208144d682a1100223021d0d06f07f6271463283f104f22cf2136c0eb021209dc33881091099079627c80eb02121bec13b871281d709dc8e281e501d613e4049808b012205943a783a10d961b6c89f8a6900a209b42f18d4287434714049808b012213e44168f111a8601c43a64385980e158a075c277238a44ec0f28277238a066c44f88791a6a137411183b122b603ac00c83a10caa07cc89c914e81d709dc0f2805101d60e140d7820a876309dc0f283b102b629a46b585b904150ec635d801903ca0e860a4808d010e1d3c22d438584ee07940758b0b1d360fec44540eb83a603aa105c5df01fe3a6a0f2c277238a262a08dc11b03ca082a053c0a1014d0cb620f8ca90f350c36070899085ff)) (q (ReplayFast.packedGroup 6 0x9964ac88e904fe24aa12ec3fb07dd08d60f88c7923a5035e0c280d70c15085e5278f1501e908561158ae284070d3c1a8852b248907e6113898a83af13d487e41cd85de2db20d7c82f0ce504662a081188353101485040fb88be1b0c07d41398076110451882b4820301ec2fe40f1809e0e0a03cc53702b62362037c1af07120e1c193832900b615b404483cd1ec2088c06080c301ae076410e81612011001e037828f00de053401b85530202042462580c1000e4674078906d00f204e405d907904d61c2a09cc14d006e154c0608079045d0406012803702aa05342a980792162051448980bb14f245b2037c06f01a300dc8ce406f80f200dc858800702aa00640ab8145029a01bc2a985bd05221bac2c880d1027204042628b1d1fd20734132839d151904e600c913f03be3fa2068c14d006e075a037c155029a00dc2a986eb0b3616f403c90b1000e00640ab80d113a6089c09c8d5324d6429c0374139800e00dc85880790b7a03444e98155029a154c3758157028a040432a82cf13a601be747806e8203188c5998913017629e409c40d182aa053401b8553003222f4060822107160d045e140798452053401b855301e20e8c60d924b03be08d2003c14d006e0404003822b094619a492691092292022c1c540078202128c00380c1000e00dc0d440078202001c8a4815502ae14bc2c98521003212841f584dd1225001e08091490cce00dc0aa801902ae085400380ff06fe0c9c67580d11225001e10a8667016e155422b835922920ed4323803702aa00640ab814d15ee077c117919d0aa601e410180bb120609743198b6f0af2157400381f8842b1284080c21502022eea10ac037233a051422d8037029a14640aa8019042a17b425390b1100608841c5838301fe497210ac14508b615340a6851903c2055400c815708ce08541848217094e0dfc1f58341068e163c1d986f11e8e2af42aa4217851e085601b814508b642c40aa814d0012084428c81851006085c24e821508de492c117446f8dae08943854215842a1eda232c0090a35118e1b683c51aa9109e41290ad242d106607788eb0082243447a82c511e105261e8814887db0a3414241b3885e06ca07dc48101f509262e28248859b151c1664105820a4122137c02f0e0d008e011826e81d3147c07443258c761062179c2d5064909365dc824c859f01fc167426d845609b210cc035043105de01082f282d7153c32d401f82d605da00ec01d003d0e8e115850286e71b3c1d1436586ca0dca1adc14f0dd90ab627a82ac815f004c05740a986ca02a2137c01b04dd0b2601788dc81d314ac07442b988c61412109c2b914c904a60948e771cbe10b47364129a256111c8b54119a3ce0fb2033c2c90456084c1ae84cd098e04a4268806724ae04648dd88b9116213a4457411983360024894822b0ea212842134067899a142410982c9098e1344094912906ba12c436a85cd0f4244140338119082e1284472835b08dd04660cd835d016212c4232861102321b82268c12906ba12c40cd80b11266035c2688d1124ae1b342e6859f09c611943088119820e0462271c5230a6a49b446c44d188da31ac03344c7859208ac26384e507ee2892263c2c9045628248c884e11b090b261ae8abf0b8a2294164840307fa11be5c784df17090b2616484e307ee24fa164c94b09be250a109c2c90456084c1fb840110e50b2610983f70806251426789428427084c5c484cf1709084e1fe83fb09a224e41158baa83ef084c0fb868504a9044e3eb87d50e5a1ccc0898163027508b64ab82c9229a08b217eca0901de0bf20cfc6ff0702067c04d4415816e0102192cca5045601c474342a183a215ac02780bd04520a840e883871bde3222150c41504562a3411481d1227615ac05e41d183ba013c0e8906924962a320e8c46f070e19c40e8906903c6088c10e82a104090bf617e806483a30c9477481d088df11bc20a872b15d111be932867087630ec40f1444180f641020f2c1e511c110fe2e78744847708ec54443ef95c63e744ce43db887e02f21a9c05b0a3509ee28f852b0c6a41620d4c0ef0336154a0cac54f0bf2096208dc7590ee6046a08cc11907de44a40ad814f028e04640d490290012175c1a9846f0bd60f6c236846b04f62ebc0ca427b84f62554012875102121994866427b84f6109e5d784c68353056c08c8cdf06c206540d484c704f704244c041a982b606a47ca8109247506a60a782db157e0d7401280c124ae1b54300419584f60a4477f82f10179046608c822b10b203fc5d78c1b22aa01f41148195044a34540d486650ec60a346cf868d116906a61128d15045603fc5d78c1b00fa08a40ca81df02ca188c35680510882367c34982d90126109a0cac2291932288c3ed80bc823308ac42c80ff00fa209c15b81a902321b9c38286fd0e022ebc5d2893517462d840cb819507fa1e245c287d907e62e441ce8b9f09a6288c7bb4119845603fc03e882710b206a45d7903d0231110603e8a8686ab02f40da820114d636fc2a58d8906aa3704293844103890d5601d83550a12372a2a5c1b514d608046df800d80f600341dc8b668a7305640324527878a370228dc353093a0d5a28bc639105905f6654817d0635140e2e385c519f10d561e8835486eb0dd42a2873518a61aa43a942ff99de0bfa27ecfed14a1) (q (ReplayFast.packedGroup 6 0x79c89c8c850cad079e0ac8065045644e468282b716261774022cdcd1e923e5c0228f7e838f144c4c281c703ce08ac1f88b13065a434a0f3c22b07e22e020e3c2a907e2144c50e896914be28da0d9c22b090632e44bd41578e222b720a6c53f0fa240ec3c841459f9a0dec6f4411186de0db41e18e008207177423140ed80b615b428d40df811a0622065c0ef05d901d600080751d66177406f90db07a2032c0ab824f20c60f645f840df80ea3acc2848eb481973ae400080751d66366c02084db01be077c73f40759b36013c1da83d1079a3ad4065837f00ea0002065c001009e0f4475a80cb008209f475c84490d3612cc6cd837b1749032e02783d11d6a0f341da803b1b3600041bd807506760dfc3af8eb11d7212cc2178e8080eb177429d8eaf1d5a2544081878a809343ec18f89a315a5000600080ed03c6377477d804903663adc2a3802d00c201d40dd87490e42032c1e683a7009e001c7d790cf10760102065c0ed1d6e151c0008ddd005a01d40dd874520e23bec0d98fa904b641ec66183651f4a032c1bf827d0292135a065c25b01da3adc2a380011bba00b403a81bb0e8a41c47d4907b0e921c843a090311df601240308faf219e266c41d83f50082478c29b8f2e80eb06cc01d800101da05140308cf301fe2fac22090110a6e0f444e5901b122500060008359160e24ec1ea90cf251e3eac64e846700c206cc11980ed1d6e151c6ee802d03be01d40dd8741206205241e68fb324123ea203ac01919e6110403d820f0a6a07c2000c1b3028a03b4030803b000201d46794001836600ec0a280ed00c2000403ac07b03be2fac10785b501960f4411783a103e100060768eb70a8e377401681bb0e8a41c43a487210e8206cc79790311bba077c7b981c71f52096c03a91e320f602a41fa814d1f4a00041bf81111f5d071e03080fe836703b40d9414581da05140d9cf9f23660f141eb4145828a3774076806101e6175475b822503663cbc6799060836701841238440828b377411281450b0e16247d48d151e5d051603080f301da3adc2a385d5005a48f4679901100f644f4695905b24960264290874507a241c47d985ab0d360e447db40f381fe096a076cc071f3e07847b991b303b637741e2854500c23bec02486e902161052030c1451bba01841da803b04b60f1c7d9804f037a40647d58fb70a8603b402080251ee62a6c42f40ed80c20ed40a2804f1f5e00ec1e38fb32032093c0ab8871072603b44e94061828a03cc0d9806103cd06ce07981451bba013c4c98faf02221572030c359028a03cc6ee80bf079a0f447d48fb303c23dcc0ed83b91df60104030871b205a23247d2837f0a123eba079ceb7018603040d9804105c603cc67980cb07fe001c56440f38a8e05146ee802d007602fc00c81bb0e8a41c425b870f008603cc01341b39d6e151c0a28ddd005a00ec060856b19e601ec8cf87490e4215a41ac90cf160e140c4328aa9079a3ecc7db81c90366071c7d545699bba02fc00091af0ad115ae2a38ddd005a02fc0dd874520e212dc471899b0ad3042c77d81df1ee512de0a2803b06b2140c4328aa9079a3ecc7db8fa90d36330a0a2cddd1f3e0dbc1e2814507af476c75b41459f3e0dbc2a283c5017e076c0a2414d87aa0f5c49d8fa4828b315c77d40cb9d6e377401680370a8e078c10791b50526416c0a287411ea2091c3b080cb20263eaa0a2ceb70a8e01ec01b84b71bba010c0a280bf0c1246cc1dc8502828b01ec01b84b7217e05340a285970a6d084601b82108ac7111c6dc455d83c23dca2a9cb0d07e6247a184c3090971154681e835c854f0a9c299454b8456209c3098fc8899305942649105188914de85f800703c514d602d826323a50df60a68056821b0df40868ae68a57112c46181c50e8e16a4827451d844a474a289cb79168a09e44e845058bde4362126c387049a078a281c04f219d131e0338a7285db0bb402044bf8e4a049c16044af804a0a440418a0a884314742fe43dba0962cec083871e86eb10840af432d93ca123c5f94179844e269a065c0cb02f1093e1e88650832b492c0ca8c3e840716743178494838f0dfc101419f8446474a02bc21100ae078a005c00b180e19c482f84b50016089c114822101fe067c35d84af098e134487d8b32833f0f440cf824e8017002c11382290ce203bc2cd85bd07021b2c0e380370ee1071e06884bf16d1002e11381c70016140a0e3cdf90ce212d41138229038e08048b0400b86b208a433881db096a417c40e832d07b631d43258c4722c237fc0058f0f04a60dd2281c229178513f681991930d8a144a274ca0512c609e450044e58a5e17d42fc8a94813f4a4404f409980760262271c82b05c9137600c91410bea17e42f986231fd2424c14844d1a36a3a3a263cfad04023b52262c2011b39126e297839f1c09063e0c7804088ef126c23b43e587ca0192019c0331c1912c6273885a894336ec6da44818bd61a5c35d446f90561dda22fc4a10179115e07790a100c90f9e1a0839d111d0f7e1478cd68407118410143b3800e03ba183c30703410e8e50186890e49050634a814087171bec8fc4351a2be0d72078c0ef11d60192042c0f1070d01fe03f808507cd0d3e382903c85ff13f417f41af8e0606ba184c3cd07bd0bbe00390be859f134c61442b581c2044a135c27f16e5) (ReplayFast.packedGroup 6 0x97c50491db041a3a9c2f08d490d2a28ca12fd17b01be15b4047808913b204bc16c425d84562bc48ed85e083cf0304061822303c645ec00f878d0bd2174c8da85970a52079c0ec87eb06b9082610480c10186088c6828d171ffe174c8da81e70191082606082270186088c11582b71a2e174c8da81e716be0d74162809112dd079e11181e321c620846664105845601140828a570446076c0f38f6703fe226c78b41e7820a08ac52b81e7044607fc104889b1b550826104889b1dc1041608281db0bba3dfc1048ef080bb017409e424b845625e44ce4247816245d2122c089011e009a118c33d1d51086e1158862841b0384368806483f30b448008bec83eb19fc25241e7808a00d47808eed00023ffc13741bd8456131c88341b7845609720d2c55f072d05ae25180bc82d319c42c0837f24ad04e635d913f02d611e2099c06702d1038e071845e80c702fc2ee85e111a2373202bcbd504d6272201ec447046100d601a8d9b03c2015c6e880012366018c863803d006a366c0ed91b11d0503262398af0807b00d46cd803d0002015c6e890c700c700d46cd81030271015e01a8c071b3500d60d2803500c6015c09980010bba150401d8beb2022110401480ff05de0ed41e8924b026e37540208ddb0b0e092c6ef854f194203246eb406380ae04cc00081a5006a177401d807b17d6110407f82ef076a0f446ea80411396376c2c3824b0392377c031840d0a5e18bc8a0406380e207d202bc133034a00d40da80630ed208bc01d8beb088246d40ce83d1048e015c1d040639b7e06d409981a5006a078c3b488911baa0eec15083d1007611046ed824706fa018a099c1a5006a00042ee81b50032030401d80c3036e077c6d38223086e46d41d98133008229e40188173025e28844d7875f219d06de061807b007606d46df822303c6290c8da852913b239740938ddb0c320ee403140359ba200d400091ff17b5069600081b51b5a06946e891b3006a33f42ee8589078a176a0d2c0011b5a16242ee81b519fa2e4c6d68589000215040d283b5078e0eec6ed8dd5037a436c0278dd71bbe376486783130bce10a432487a51b7e06dc6378da6836f377c0008541036e094412f8db709fa291a0dbcddf000206d467e8dad0b12069c6e885dd036e0ed41e383bb009e376c6ea8dd9219e06f403e82f71e9a0104602822b162506de2c485dd0a8216bc89081b724a2374a0d3c03503070f14122406380020104018919f0e86408403185951bbe374401d800115e6374c3af85091bb104e60ed8da6826b39f47498d9704de3a22014c13900521bf4115809b188a0f4409a903d22aa16ec25c8472826b00a4115813901360f4462286fd207a22946348139005208ac04d84f3026a0f4445286fd221240f41c4822b188a3d548d4838501360f442aa8c0902ca128c0c18301060e3c34548879d035a23140c241838456026c1e88c45070a08a42aa82590456059478683dd0f3a090c16c4135a2aa26843b18135027208ac014809b07a20e2209ac139045600a445290110dfa4424622809b207a3d5425183d1070a13345488135045206840c18419030a345c08b8df107e6103c56d4135827208ac014809b094645544d083d11522229480886fd2212311481e8f5508f63024279835904ee0c1c0ef81850a3204d42728bd104a204e41158029114a404404d83d1070a08a480684cd0baa351467e8b6f18a633ca09cc0290dfa08ac27c815b044a04e40d3903d080e079c0278d3683cf00a40ad81a71a560e220d3c02909f20d4209cc76320c500a6014859f114900a63a686a70dfa00a4115809b0272069c115886b044a16142a8903d07120d6c2348356834f1bf40428550827300a4008874c821b00ac086402983ce07e445286fd207a08ac1d5859f0052170c36a8473045608a40d38c4505b21adc09c84b8834f024c0a781471552069c25c41f98dfa08941158c1b22aa22943a6838504521ae4808802903f2022c049814f028e086a0fcc8d505b205cc09c827121c5079e0fc86fd0456079c8aa88a50e9a08a40ef86b900520a4467b86410cfd079e23981f90dfa40f451184a703ce229483f8dee83cf1bf481e81e7045608320f3c22903f2129c511822503ce0e1411581a1029e0bcc26841e783f2129c37e903d044a08ac0f381751eaa19f445241f98ec6455491d41e78dfa40f425383db052106b604581a10a31062624283d282570e140f14071994a0b5403886ba820b17746e6405d845625ec0708a92808b06240f381ad227200e406080c3044e088c0ed909d1136148c624804500ba0b6446a812f13660414034405d8902021c39f40458446226c84e8c0703b605640f080c1007244e40c481e7035a0114075815b0ed620ca022c0c30a46312428f82270d2a0adc16c88d504c21a2408b8173025604bc1da805d03f21bec3b58581099a42ac02241f983f220ca022c22b0cea31b4323867106b211ec02284e920de1bd4860404580ca30b40229221049f1774287853b0fd9062611381e103b6079c89c8285018206b401c81890456301c16c829b08b61fac3a7807d049e0fbc1fd8878849f2fa417e41e7844e06b401c80c1049e030401c913903ce078411381ad05c2088c0c4889b131626dc45a41e783c2301c11381ad007203040f3824fa02e0b8444e852303122f920f3c22702b2))))) (q (q (q (ReplayFast.packedGroup 6 0x46143c487d907e20d74115805d078202441138b5f139a01a45ca87cf172101a6513804504ee13cc5c880ef093e42d202ec22b139a064c8df404791020114113827707f60174048808d010e019c545847b05e2011c4e1405d8dea089c115805d220e286c03684d500d22d8a036c06d008a089c4d48a1b12ca09dc286811301c22d82036c227237901761fd8045044e09dc099804504ee017409e8977216a29ea02ec0450112023c058827700ba091c1ce84ef0daa01a42af806d081e045c26580c3095901b64b3848f145101a6113822b099a43f425582d90195017602282770ff21e243ec82ab008a09dc3fc87890e6e0b1427389b92102347c5cf4047855e18dc1a6831a808b01bc023804500a30fdc0644045808e0ed4113822b00ba011401c806900a201b404e807d24861b545f1806f0f7e301c7cc406f87f6011a028c09f00d20d041a2917b016203a402e803900a2011c115819b010e3a6c092822313b232cc052806f07f62fe2052c047044e0ba2037c069013e0d04028816a80d30174028917b008e0ed4113822b168e1c8c05281db00de01a40b5406f810e01ba052c22b008e0ed411380510e46017401c8045013a085c03e83bb1ed5027e02383b50109017602383b5010a011c028822700ba0d0425189d3036e02f202ec047076a017402882270456319452789c501ea2d1c17d83e880bb011c1da805d010901be05782ae80d3011c1da822b0932271202ec19b0446021c046917b03c603042b6805b024a2762028c047076a0214028819b011a021c111805d03c603048e982371ec10176028819b0446021c0468047076a02148bd8227045601140ee838908f6127402e80ad013e076c28b8069068a3a6c092855901aa057494684cd097a15dc1c582c1173235b2034c3af20ca14a4232405d808e0ed402e820680a345ec02383b5044e08ac901849300a2011401c802700fa07747cc821700bb3e041024051808e0ed4028803b009e2df2028c047076a480c7fa80850446078c8e986390ada124c8bd83890a36014402e83150509017602383b524063fd41ac8227017e140417083390e4a3bfc01a8001008205c475a405183c6011c1da82270456148429782990b92402411e823b0a020e9433184c109b1011e113805100ba08ac1f783f1132a011c034809105b20174028898b008a04e48bd81e300de02941939164814b1fac8988223020a14bc1218cf080a301a4023804500ba089c02880a522f6088c871832701b202440828b9d02d1036602e822700a202940348047008a078c037847b02ae08ac83783f1056e06cc56d8a7321a6137c274826d0a250146034929900a2017413686390b72089c02382db02ee0912028c06925321fac0e58227008e0b8402883ec80d3011c0228069044e036431c81d125320534892838903c60e0c1a980df05c211bc1f640df8162037a0a6c2271326011c15b81bd091e122a06cc05d044e21e2034c2271326011c02282b700ba22a40e88f1f0456441c2638279092e0caa023c06900ba011c1138091039d01a60238091008e066c113801900ba21e41038639016216e411b8e9a808f01a40a68047044e01740b3887901b221c431e86432282310206cc0190fd609c42dc808f0112009c06c845a82cf006431c83ed0b7218740b382e509c607a463483d1040d059e84e912480d305340238227003201740348139016218e437d866d218a187492f84e280c300d41bd8060829b089c02e80a5008e089c00c805d045613a44c581cf20de0e2c37d861b07e2055c30e862109c204140d98adb058a028c539410581620732052c22b0149011e0828035008e00041bd80ca827308ac1f784010fb5011e082822700ba08ac0008167020a00041ac813907aa191c2ee80bf008e143a09cc105006a017405f8139040e00041bd819f029a01a4077804102e2076c037849d00ea33320cfc001044e08ac0b3c5dd07dd053631c8647006a00041bd80191cb249ec0f1814d03a2264c6a58d6082730414113805d045641bc1f88157038e2b6c8b4824a820b089c392405d820a301c02e406386920aba02ec05d020a00ec03188370661018e082805d0272089c0e8809110ca00ec55481f480bb04e41118105044e0d6401d80c30182067c0e88327011202441e883cd22f6078c1dc81e71e82019424e805d03d607d432e866300c6059c78884210646354c75286a707c1018e115804300c6115a0fac76b05c107ae0f1917b01aa130c122876b05ba165a0cfc0c3020a00ec09c8223033e02f44e98387068e0d241a0917b03c6076412685ef04d214640be419f8182030c01d8223017e013c1bf8089012207d41e6917b212a0ee4228873f00ca17a402e8a6b104600ac0f592228273041409c81d1033e0c9c00c8223044e0304048808907a20ee403281e708f63d0402e8d1714860c7c29481e907c206920f3c06f03c5067e082813904460304432822b04fa1dac3ad83c10ba6345c52b840114fd04e609c84a7091204e6111810503c6030c0608139017a0e1c42089d323a6345c08388210a6504e600c8227017e013c0a4837f011207d4687845b1a7e04e425f410584563414082819f14ae17848c18570833f041406082270186088c0f1900d1a0a45ec11580bf0412079c5358a610dbe31745fa87910086012c8108823033e097406f838908f6) (ReplayFast.packedGroup 6 0xfc3bf83888197052c0c28d5d09fd01de2cf822280670eb410c803280e3466c5d78a150195019e00b81df011a056c0338071060202b4437406780ce005c0668017048e0c04046815b029e21bc2e8820501760f8c15c846a80cf019c1c48017060200ec074820510dd019e11f80178052060418091551836005c380924b0aa240f408085c3116a0214634851b0329005e8aa808d02b6053c0148301000e005c033804f0076026407f80e900ee49640a2860105b5051601d80ff00d309940608b7f03d6148c1ba406780ce02340ad8029000e0e243118069078a2be47868a4080d30784046815b028a01a475f414580ce0d642ea81df011a056c003821900d23c0c5108fcc80d300a403383890c4602340ad8007078e2be478686dc80cf02340ad81e1000e11cc1ae85c5248602641db89b500d2019c0a2406986da0dbc2ca8e00802f306c0ef81e1035a05ec03b82750132005c034847316ea26d40fe822b87ee095a034c181044a06b41158077013201a20d6c30100520b6c8aa808d029e08942f586d9020e22d403d85d3013231041ae4011802206b2038c01100e109b600882ee81e70044079421180220842135c0110aa5095e008825684cf00443b2421f8022087a132c0110991098e00887b284c3004429b40198032138a12fc0190935097600888f2812f004404b409980220262127c01121e106be00c81ae849b004413240f1802203c203cc01900f1079600881e48497004420c40d78032035a123c0110bb105f600c817c848b00442204243802213ea07fc01101fd08f6008880e84670044119423b80220b0a11bc01122c108be00c8262845700447aa40538022014a0c5c0110315089e008908a84470064221421b802243ca0e6c019039902560088094816f004405b42178022410210ac019055907ee00c81fa841b00441ad420980221cea103c0191fd10816008916c83eb00442a641eb80222ec20f4c0111109079e008890083bb006469041cf802225320e5c0111241036e00880da838f004487741bd80222f0a0dbc019222d06ce00c89c68363004486b40b5803202d20d0c0111519067e0088c08833700643784191802242620a9c01902a5061e008869883030044435404d802201320b8c011188905ae008888882d300444a9416780322db20b2c0111225053600c8a34827300645e241338022269a098c019117504be0088826824b00446be411380222422088c011073104160088a3081eb004447540e980222faa073c0110ae9038600c8f0481bf006434540d98022491a06ac0190261030e00c81248183004490a40bf803220c2058c019105d02be00c882a815b004491540a5802224ba04fc019082102760088c3c81370064172409180321d3a047c0190e7d0236008809a81130044117408780220682041c011122901ce008890a80df004448f406d80222432031c011122d018600888de804f0064013405d802223da023c01112910116008891a808700444934025802223f200fc011123100660b28011802201741da9129008a0784036822b14ae011c00f806f136a056c10080608023004402e83b500e50046008809f0085004600c8045004a01741da801f0022021404680630945010e02e83b5008a009400880430946023202ec01f01220a9402e8091003d017602e8073808a0094008866701190176113805d008a0094008806997be021202ec045045631944c98af9168e11fc10d8025008701142578622803f007c022802504ee08ac0088087011a199c251809d18020d0407a89c5168e06040c387c709c20ad200fc045004a08ac05f83b5011e0784077805d044e0b8416c869501061ac406180c10446077c073806902e6007c795877723360a4404686470c361874554848719460d646b78089025e20ac6fb80430b0601cc058824f11a237f2044c045004a017411382e10d62020c16c822301ce01a40ef801f1e560a448cd81730186186c0608777194635bc115841310ba023418e89650c0e1bd404488a3108a114c2274089808a009402e822705c21ac404182d90446039c03481df003e3cac148919b02e6030c30d80c10eee328c6b7822b08261bd442e8117056e09dc40482f910aa123c41e401f808a009402e822705c2020c16c86b10446039c4b2860704ee18ac32f82910c86007c4238367165621dc25888d6803f011411380250cbe0a44321801f12b6128c2a7808c803f011402e8227004a197c17080690db618ac111801f0d4e259430382770b32223404e8089014a2cac25a40a5844e0852044c0450db601741118069003e009411382e10d4e16641cf865f0522190c25a8b05049501a61118045004a017411382e10d5a020c044808f11aa116c33081b1020201a439f85290a5e18bc322405d844e017406080c3008a00940ef80a5010e199c00c8089011e128c6008467015e276c8cd40a5808a009433380a480bb0114012808d07a202b4332805d0e4a0e8c35c40ad808a077c05640b184563e6c7668e131daa10c458940ad808a009404680a587a2022404784dc80d301a4022409f86020112046c3890119027623d836b0712011a046cbaf008d017600085dd00b9021e25c8383008f08ac0238af080df04441e3814480db0fe4023406980f617f4133845a80bb08ac8508302808f011411382770456011c4e68b5f0322)) (q (ReplayFast.packedGroup 6 0x28e29d843f0375027e04d8dc10146161c04f40a38162366404d8dc11b9a177429d80a30b561ff43a58c9f11863f841aa8dcf0ebe370a007c0050a7202c45358d991b5616240518031019e3732002c0af1b96028c01a86a1017e37140608dcf0a86001405b80cd00ca36ac224800f03fe0e6c1af8db5095224c46e340058182373c04d8dc1017e37140578dcb006a3664238820100ca00142bf8dc6819b02bc06086bb017e372c01a86a1016e01ec09289cb070a07240b440c18136370405f8dc5015e372c01a803b0182019423881c11b31030604d8dc1014602bc05f8dcd0bba14ec6e28dcb006a1a8479f80b71b3208040608dab052a12843aa40c1a022084452b801d0052098a05fc09b01fe3702057c09b1b82436c05740b18136301c6e040af8146026c6e08dcf07a2013c15081d1017a37342ee84ba8147026c6e083bb013f03fc6e2409b8146372c04f80b71b32026c01a82011b72027c05b8d99013600d4100831d015d026e04f80b7203a00346d58a6b0b12026a051c09f063a028c05f8dc5077e02dc0588d99203a373c44a87990e9606fc01a800d14d62c6205fd197013d028e0608d47013f0c7404f81db00ca37046cc80a30a4e08045358035013e083c8da829d1b6a14ac2ca8dcf0162372a051cd991b82019405185631b95028e6cc8dc1017e028c6e740bf9b820f14058c09f1b8202fc6e080b1018303046e340b19a8e027c6e0854500ca34146af87990e96076c6cc8757006a1ac405880ae818310d42858064817f076c6e685dd162600a46cc8b190163125453540af9b8202bc6e680cd1b9602c405f8065076a0efc21a80c11b8a332c6e340cd888e10b403280d11b8d02fe6e08d05230502c606c919700f648840d340af9b82373c893844b088a01946a38dca81470f1464a409f9b4a37346e081e3016e4054081409b8306373204bc2a107b9010e02180970086100c5ae4097987600dc0e5406d83222b5c03683f3080a2b6c01b8ae280ff188c07c85d5019200a455e827d175d01de01b8a4e80e7004c33840198df600640de903d0315006624e847b002a0adc00986fb00320b5c11482d302f206840e3883900e601fc03b407381ea018c039801f067e1a0420591130d8101de0e382b7080a06544ce8b1b023a11748c04019803204cc03b807f80261bec26686b30e9a1a1c12e40778032005416c801307da006424e847b002a0adc3448077114a16846b681a5080a044a03bc01307da021c00a86fb0db616042108029040a059200cc49d08f6004c37d876701d60fb400c83ab0ed6077c9258071815a059200cc4cd09ee01c200ac0130df6005413b828f051a1c544eb86bb10e21a24266839308f6006405f8071976e157c07e4019802635d445281bc802b0e2c009cf29002a0064145801300ee0402009c015051e005400c80a300261a1c3b1861b0c3a1bec7748673035e334c0c283a510dd004e00a801905163ca437d80711552004c03b90a3076101de147801480e3005414781571e5200cc00c900d002a028c17a80f10c8e3ba407190f5216e10741434019802a028c30d861d0cba01c435f809b029605bc00c834b02cd01c63b1861d0c36027a00cc76302c900563b181651e52028c30e86fb015e005433386bf0aee1a2400c807100ee01fc107910a80e30ef40f14019802a3ca43b186670cba0064104821e802b02bc794861b0c3a042437d80710b4e141c7748015071222b4071401584aa02c42d3827b0a0e033400a853103c5005600a80bb039a025a066caa90632004c2cc876904e501c605787630df61b4c34490a300e200540668204802b0054010901903ba2aa2038d0a30d121a9c0ab8f2902120a3403886a7014603c41ac80bf1fce2c843c1842b0a5a23941008bcb23062eca051c61b0c3a028c12c809f813e0592051c0a309e605ec11481a081471a940bd86fb021208a412a86370aee03c487a80a302fa06542058063080a2c6a0cac01f080a2c7a0bec0ef1cd206a407a417b82121ac412586a50df6095431b85770b4e141c078817b014602f20bdc405114a41ba0abc10901dd03c60be86fb032a05ec2d385070212055c0788405114a2c4a0cac61d0c36027c12c8fb8830b18dc64680b082fb020c36a840524962c4a0bdc22902f1006630e801882ef001c7fa416185ae1bfc7a341538ce20f220a5c6fb0795037e06f837282370afc08d4005885e00120a2c20d011904f6321817c826707a401b8132822f1b2c81e410183c608846f240d380ea3aaa066c1f703e1012668a804880b703d40a0403f870600fc1c4851d020e417401b847b0452021c02d8385044a039c08b82a705ba345c13181e7047a3b8c116813c807f00dc1ee838907062a4423d894f07ba08a41128053070a08941ee9155007e06c40888d7707ca07aa01fc1b10bd61e8468b823d0416157a01bc03f0712171400e803f070e0d0c01b8225070a078c2989155183600ec06682a1064e0924010817702c213ac0a987ee819b0ed49218098806f077c01f834f0712493460d85c5114a00dc00e8291248600ec04c80ff042e009c10383d12036090455089ca807f49348b2837f01fe450a01bc0370b8a007481e803f0d9608941c281e3019a0e1c8e992430ee1033601b903d0d9649342e2916506fe06dc069925a807f40f438286cb249a171414881df061e) (ReplayFast.packedGroup 6 0x293c1ab84c51522051401a402b844a34546f18d9d0002001403d8383071200a41f580d90066028c262803518e20b82013c1fd0b12293c1da8b92804b06ac01a40058316171492580010baa03241bd802922aa08949218027004a0f341e8803b042e496405a817502de02e401580050b16290a002c2db0ace089c1488004805700d40ae8211035500960c580270baa03242e28025248600041bd836d0052455411289b5005646cc26281ab1a2a0f4c6f180d90066028a015c0010baa03241b689b506ee0dec6f3900d076a08940978033076e00ac6d781fd01660b32015cd15148646d414e83d31bc6160c14982811a7211dc1888da90aca2e6a013c5d501921714012924300020dec1b682250456026426289b5236607f400b8b75025608d43074025a48612e41848098801b02941f98994800300f40958025008e089401b80270b861704015850521b200042308d59064e0e22000c02b008e00f401b812b21b21bbc028822523a6141413480270b820e140068da104520d642ea821d06fe3b04000878d1d250006017858910961a54000402b804e00940238385001a368401e8ea70452455401b835907063b1c193825900ae415c00985f70bf23b4474b802b201e22d4032402b809601ac2de8e17071e00ac08f871a80af079433f8297082e305a013c03d025600340128047070a3a9c1148037249607940ea81d300ae0e0c33f8329064e0a5c82e8c17020e0374301819b004e037c04386f680af003401e8047070a3a9c114803724960794452812b044a141413480510003014c0d880870e4a032c0004051808e00dc01e812b21b200941128505001a0e14753822903ca075402883891dae08741948327119a356409e83a9027101460068025008e0e1476d803d1d4e08a401b81e5025608942828269038636841da85d506fe0fac4a78ec111f201f40078ed1005e3a4c04a842d0b12385c08a816b00ae093404d80a6808f00342ea80c9008e171492583851b420de42538ed6808f00f4095893b0baa0324006838506c50036006803d004a0ed42ea85470b0e00c40008b9303fa011c09b808b012605540a3814f025608942cb8027018a017c0288f2080bf165c049808b0f1a46d429481d913b208bc08b805280a336cc717810b2089011e01283b50baa003401880010052215a018c587016d003600680010402151c0dc874520e20142006c025001a00c402383cf0a95011e1e68024806300941e688f9004a0f3c0da8025076a175401881fd1e9e38bc2ca8f328063151c01882cd0ffa1d2c641804680633d0c71788871e6500362a3803d1f0e00c40fe8f3b0452089401491b5001a30645218293053a39942948f5d0a4a1d043b0823904a2094c784843b029e1452018c0311cca08a4014896a806300941da85d500622e4c211858300fd00f6012803d012e0f3401d915504ca017c0558fdc80bf00f4012809700be078476d9155079a02ba02fc0250452077c0f09155183608940148097076a17542c380b11c0248f41008f4f0002098452191b51ad2017c73b829301023d8c7f780c700ed02de1008b92816300f40129155079a025c057c03b04ca02ae0148b32813f10f44ea4097807a0f440124051804a0ed42ea921320f616bc288858300a20f3c03fd0b91e75014685c8f42807b025c0288385201a00a401283b50baa0ecc01e918319062c641ac874520e241ec04f84f1157a01fa04fc3cf15fd00f61d9809700a20e1401285d51c2e15f401e8edb079e3b2c2c382c91b4100f61c28025076a1754223803d127a160c85c8e92812f01441c2900d005200941da85d5012e077c11482251b4200bc04f83b31c2e2a8464282e11db604dc0728ed70156290c09a85890a922af476f40ab8baa160c2e086910102152476f409f80a20e1404b8da1005e089401485d5000233cc5218583136a212c34e82031dbd026e35080aa812f08040fe80010766026c7178225012d026e100800100a20e140148225012e08a464285951e9d025e15d807b076601440148025076a290c8128081038a13c41148c8480a30e140148ec100a208040fe80011e660894808826d057646d46f58a431cbe0a4c14e8f57018e01dc0408fd080a30e14760900d00a21ff43a58c9f0766397a028c385201a00941da85d5242641ec79988f91f79011e64f8e5e80871674521402580a2011c0338385004a00ec0748cf2804b011c0338001070a00941008ec0804b0e14806808d008e001c0338033004a0894114803706b200041c285d519e616c4521825b0b06010c19082c7183902062d3859c80ef050c1ca405f9a120cdc86f405180ee009602381e10baa03240408097132600942488af8804b37f476b805f004a080402840978102175406480f3175d02062ea8233019101460338000808f020402385d500a1020604080f3008d020604683dd006e011c1c48081129e089486c80531522073c0fa86970251011e114809706b20a841ae85c51a0a492c4c9804304fe100c023409788e600dc04b82a100520e241148085199a03b4133803e8103175404280c90102096c07f83608103175404280c9009e12e2032c1ab0001003e040824e800b026c6e0800500760192002c005001a003a032c005001e02c46cc809b1b82373405780650062027c34a8ff71b9e0aec08790111b8a028c1aa85770c45))) (q (q (ReplayFast.packedGroup 6 0xd41e984f509e601bc11d911b1a8e016a01ac031005a00bc1ce81ef210a1234323831d06520c9c06a8215026206cc2768033099a102403787c70cb21f5c3dd844c80570b5c3b684f9065e1a0c003914107a5007601e81410019001e00e82d70dfe0584003832f10e201f43264007803a058416b91c5033a010c3d1859f005603fc04980070312048c0ee402b85ae058437f8848803b00b401385d1003a00d402480ff004e02ec240855502da076c01c802b0dae15846524035806a012607f802724720e2400984a2806b009c2e88035068601e437d80ff2289011e1f18026808b0184202801080870f3c35586b100863d1c04640438026456c4604001800201c2020c001162500fe0008a56807b0004850403b800208da01bc001071900d60008150806700040e34031800206f2017c001034100b6000816480570004056402980022f9a013c001011100960008a0c80470004563402180022b4200dc001154d005e0008044802300044ce400f80022c6a006c001164d00260008afc800b000458f400380260a8a000c229070a00140048029001a000400182251a2a077c1c4838522aa290c130801b0a5e080c1e8841b02be04ca001c001001a0e140028009070e0e2400180370052455411280ff0076003c0b8808d033e04141b4835707a205dc1708b8704ca005c17f400f8002003413b838500da001400483870712000c01b802922aa089407f803b000e003c1e88d1b004245bc008820b10a2157a010c225070a00140048387006e003400083890076003c045824f0bd6016404883690521005e159801189a2063c04f914e801f45540c08a4f002e0da406182b301b61342000c00d03be0e1400280090712000c01b8c1b00021754007847502e605b40088a4f0042023400b803b000e05741218b6f031e14ec0864021870a0014008800900360e22008c0091836003c1c2800507120ca40a6807b0012003c60d8385000a0e24194814d064e00340ef863f000600a4000808b0e4a0b8403a802d01fe0f4401183e1229e028c7d3400fa2aa0e140028009071200340ef863f002200941128037070e11b4007832703360d2419480c300420ca419380ff01160c943f74021843617ac6b982b10042309c0f9402580220e140028009070e11b41a48385000a00dc004838900764554112901901fe061c0fa8068802302340438385000a00241c3846d06920e2401b822506520044127832501ad00361c2800500120e1c1c480370052306c1128c9903c6087428290d908da41540068025001e0b840a94025817a306c64c83850002293c02686490462006e03d8098801f180c007400d870a306c0048c99000a00dc006400f9262257c0704009801e0e140028037005204ac00d8383199a03b4004401b844a0e140028037001e04ac029800300360d64014915518360dfc07f803b0292013c13283b5004e022c01580251d8a3a2c10581ff00ea02742f5814f011e024433f813f249500ae0958495236a290c94281270a5214bc251805f182e053c3578a78804b00042ea8025041607f479a830d00623c9c0ac809d029e38a44ec85570231009e8aa80ff007605241328385000a0dfc001801b0052000412283e11d8a00967e9830d1e6d006e0078385000a00dc1ac802922aa089400085d5066a04ac02980030706021407f803b029209940128541003500961da814901fe00042ad8385004e00ac3f4902d0f163b24012820b02aa044435e402b8002175429d857a804f03fc1c28001042e0914077806b004a02a41b8871b1d0a20947034025800217547508e0f0a76109a00dc283242d003e0138025070a000c0ef80050052089414883b304a2006c007880280370d6400085d50a760104629801b0c463bf200dce7f06b2230c0bf801a804f00941c28003000a0d6400085d50c8e199c28787f30e960ecc0138041026647d475c844b01a5009e9259011070a00141d983590baa0004323850f0fe61d2c333828d000600a48aa8c85116a1e6c09991f5086500960149155044a0adc012924b1ad206aa012c385000a009c014806d0582009415b800306b2455411280010baa0a4425f81ab04a20ac4629871900560dfc5928149009100ae0ef8f0d07662d4a013c0290c45009629d800080370d6473f8ef513120dfc779400fa2aa00dc16d829f190a005c17080930116053c0128291003619fc00786d8804b023c14880e706920e0c59280ff04c9006e00b8c8507d619fa004c00d007d000e0048003000a00dc01482250076006c6b48a4301d2492c2f185210a5e257c1e8861f04d604cc25a8b330c1a380a00dc009000a00dc0149155003600d467e916f04c608f410982bd07e6017200dc00301fe00248aa815b005225ac0028037044a22d416d801b064e420c4cf84390265006e0a28067168204aa004c02905c21c9401a4003800600141c18037005245549258c690036016402a900f02e217ac0124003804e00141c1803706b200a411280010baa0f140158003043600bc2fd8009006a1a740218da2805f0eb4088826080070f148068005006e0d640148225000217546cb8589001200d467e8263047a16bc2ed82bd0fea000c0f64009878a0b841c18359028e05540a780330012039c48e8a910c2900ae1e291da804f00141c18037044a17546ce80271b5e290c294802b0302) (ReplayFast.packedGroup 4 0xff40048013005a0c14110801b003200142698121221e0b9c3bd87d90f020b3c8488031003f11ec204845524c2003a00cc01711b61b4c02084df107e12d4851847b0d4619b2009c1970006005a000c2b70002004a003c0070049004e03691010f121cdc0138003005e00b401990ff000f0ccc0024001800e077c15b806d22021e243ec86f90332004c286802f005a00040eb82d51665004e0138003006200b491c8028800f0adc03691010f121f6400984b5000e0b6c7fd86f90332143401a802f005a00340eb84d30009001e0038013802600640394013856e01b400191010f121f64006801103260102001c405010600d425a8031007201bc00986fb0032000c017802d107213e437a801f006600ec03190390cde03dc02282771a9900ee23e90c30fae1f4c3e087c501f6018201cc5a3007500d62028031005e191c041848d006a007c267803d063a0ca4193803900de196402180630c5a102c22687bd0bba20543294043805a00c4017834104be1ed40fd8409008a11343dc81928073191c00380390105001e0168031005e00ac0038046807b012401e8405006200ec0038042809300f4202802f07a613e401d80438b4601ba01ec405010600d400f8039899e00cc3e3811d031a1f5439980f5027500d62028083091a00b40178647073a)) (q (ReplayFast.packedGroup 3 0x102000c003001a002425a8001005a001c0ce80410c46183418b8ae50046008414481d7061607e400586cb0d9a24c492d40078006000400340098006000400a8703051e00340088381000f009416580368003000c0168009026e005c0c68001060a0adc110801b05d60284017803100320014003811d084a1cc4399871700421f143ea82d3001a19dc00f82ce803304dc00b82b7073a0104270801905be003488d8409003a003c20f847d0d2619ec61481a302c61f5c19a9176803b01041ef80ef003900661ce8941107213cc54f812d07ce47ca009d0ff005d0026001801700020c0401291c5001a0adc16880210cf2) (q (ReplayFast.packedGroup 1 0x11640204001805e000c0088009096a000c00b8221003602840008403019200ac01280070fa61f5408d8733004218a426684f3000a14f402040078f8e) (ReplayFast.packedGroup 0 0x3007e0004013806d000600c40168013228e48e40028335001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29657 : (runProg 6 (evenMask 217) (s29657,get4 s29657 0) p29657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h70 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u54 Z1094 54),(R (R Z5102 u26 26) u90 90),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5960 u68 68),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2956 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4382 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5382 u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2246,Z6204,Z2246,Z2246⟩,⟨(R u63 Z3140 63),(R Z7185 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4792 u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1643 88),(R (R Z5558 u26 26) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6476,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3295 127),Z7357,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4949 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5751,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2673 u20 20),Z6700,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3613,Z7651,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5146,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6000 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3013 u90 90),Z7062,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4522,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1480,(R (R Z5420 u26 26) u90 90),Z1480,Z1480⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6250,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u54 Z3197 54),Z7230,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u15 Z634 15),Z4827,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R (R Z5579 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u113 Z2526 113),Z6534,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7431 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4981 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1901,(R Z5771 u106 106),Z1901,Z1901⟩,⟨(R u54 Z2767 54),(R (R Z6761 u68 68) u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3647,Z7696,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4060 u76 76) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1273,Z5186,Z1273,Z1273⟩,⟨Z2151,Z6112,Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4619,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1509,(R (R Z5511 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2340,Z6312,Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z7254 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z696 u6 6),Z4868,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1796,(R Z5625 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2545 49),Z6580,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7480 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5022 u76 76) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u54 Z1932 54),(R Z5801 u106 106),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2834 127),(R Z6819 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4262 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1370,(R Z5353 u86 86),Z1370,Z1370⟩,⟨Z2217,(R Z6158 u116 116),Z2217,Z2217⟩,⟨Z3107,Z7136,Z3107,Z3107⟩⟩,⟨⟨Z472,(R Z4738 u76 76),Z472,Z472⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5537 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 Z2361 48),Z6430,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3260 127),Z7295,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4905 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z1823 40),(R Z5710 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2607 49),Z6656,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3553,(R Z7624 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5050 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2025 u104 104),Z5836,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2876 40),(R Z6839 u68 68),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3767,Z7833,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1148,(R (R Z5106 u26 26) u90 90),Z1148,Z1148⟩,⟨Z2083,(R Z5968 u68 68),Z2083,Z2083⟩,⟨Z2966,Z7041,Z2966,Z2966⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4402 u26 26) u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1425 84),(R (R Z5390 u86 86) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,Z6216,Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z7192,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4813 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u88 Z1650 88),(R (R Z5563 u26 26) u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6484 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3317,(R Z7374 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),(R Z4964 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5756,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6736 u68 68),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5150 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2139,(R Z6012 u68 68),Z2139,Z2139⟩,⟨(R (R Z3017 u90 90) u106 106),Z7073,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4542,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1491,(R (R Z5429 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3213,Z7237,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z648 79),Z4851,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1751,(R (R Z5586 u26 26) u90 90),Z1751,Z1751⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7438,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z5777,Z1917,Z1917⟩,⟨(R u54 Z2773 54),(R Z6769 u68 68),(R u54 Z2773 54),(R u54 Z2773 54)⟩,⟨Z3663,(R Z7709 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4110 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5329 u26 26) u86 86) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6128,Z2155,Z2155⟩,⟨Z3085,Z7119,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),(R Z4653 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R (R Z5519 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2345,Z6326,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7268,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4874,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u49 Z2549 49),(R Z6592 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7575 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5029 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1941 54),Z5814,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u127 Z2846 127),(R Z6824 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3737,(R Z7760 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4274 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1381,(R Z5361 u86 86),Z1381,Z1381⟩,⟨Z2224,Z6170,Z2224,Z2224⟩,⟨Z3116,Z7158,Z3116,Z3116⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4744 u76 76) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5542 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,(R Z6438 u116 116),Z2365,Z2365⟩,⟨(R u63 Z3265 63),Z7321,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4913 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1828,Z5717,Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R Z6664 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7634,Z3572,Z3572⟩⟩,⟨⟨Z1038,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1038,Z1038⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5841 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u49 Z2921 49),(R Z6844 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3793,(R Z7841 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1158 88),(R (R Z5114 u26 26) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R Z5982 u68 68),Z2095,Z2095⟩,⟨(R Z2987 u26 26),Z7047,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4418 u26 26) u90 90),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5398 u86 86) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2257,(R Z6224 u116 116),Z2257,Z2257⟩,⟨(R u127 Z3165 127),Z7198,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z585,(R (R Z4817 u26 26) u90 90),Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z7412,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4969 u26 26) u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R Z5761 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6744 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R Z7679 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z5158 u106 106),Z1235,Z1235⟩,⟨Z2143,(R (R Z6020 u68 68) u116 116),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7081,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4562 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1496,(R Z5481 u106 106),Z1496,Z1496⟩,⟨Z2312,(R Z6284 u116 116),Z2312,Z2312⟩,⟨Z3222,Z7242,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),Z4859,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),Z5599,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2536 113),Z6556,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7445,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5012 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5789 u106 106),Z1922,Z1922⟩,⟨(R u54 Z2777 54),(R Z6785 u68 68),(R u54 Z2777 54),(R u54 Z2777 54)⟩,⟨Z3697,Z7726,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z1341,Z1341⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨Z3091,Z7124,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4666 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1529,(R (R Z5529 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u48 Z2350 48),(R Z6338 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3252 127),(R Z7280 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4881,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1813,Z5660,Z1813,Z1813⟩,⟨(R u113 Z2576 113),Z6610,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3503,(R Z7585 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z950 84),(R Z5035 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u70 Z1968 70),(R Z5818 u106 106),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z2852 127),(R Z6829 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R Z7767 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4290 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1390,(R Z5370 u86 86),Z1390,Z1390⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨(R Z3121 u116 116),Z7163,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4754 u26 26) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5548 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2373,Z6454,Z2373,Z2373⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7340 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4937 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1832,Z5724,Z1832,Z1832⟩,⟨Z2652,Z6676,Z2652,Z2652⟩,⟨Z3585,Z7639,Z3585,Z3585⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5079 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5850 u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2932 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1165 88),Z5136,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2125,(R Z5992 u68 68),Z2125,Z2125⟩,⟨(R Z2991 u26 26),Z7052,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4482,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1465,(R Z5406 u86 86),Z1465,Z1465⟩,⟨(R u48 Z2261 48),Z6242,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u54 Z3188 54),Z7226,(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4821 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5572 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6522 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7425,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨(R Z2750 u118 118),(R Z6752 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3641,Z7689,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4018,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1256 u26 26),Z5169,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2147,Z6104,Z2147,Z2147⟩,⟨(R u127 Z3051 127),Z7109,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4586,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1502,(R Z5492 u106 106),Z1502,Z1502⟩,⟨(R Z2319 u47 47),Z6302,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3227 u118 118),Z7247,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z692 u6 6),Z4863,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1783,Z5614,Z1783,Z1783⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨Z3460,Z7463,Z3460,Z3460⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5016 u76 76),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1926 40),Z5794,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2814 63),(R Z6808 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,Z7736,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1356,Z1356⟩,⟨(R Z2210 u47 47),Z6150,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3096,Z7131,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4706,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5533 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2357,Z6410,Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z7286,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,(R Z4887 u106 106),Z716,Z716⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u49 Z2595 49),(R Z6620 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,Z7596,Z3536,Z3536⟩⟩,⟨⟨Z969,(R (R Z5040 u76 76) u106 106),Z969,Z969⟩,⟨(R u40 Z1983 40),Z5823,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2865 40),(R Z6834 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3762,Z7804,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4314 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1400,(R Z5374 u86 86),Z1400,Z1400⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z7169,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4788 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5552 u26 26) u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2394,Z6464,Z2394,Z2394⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7349,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4943 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1836 40),Z5731,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2669 u20 20),Z6688,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩,⟨⟨Z1075,(R Z5083 u86 86),Z1075,Z1075⟩,⟨(R u40 Z2042 40),Z5860,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2947 113),(R Z6873 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R (R Z5103 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5962 u68 68),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2958 113),(R Z6880 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4384 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5383 u86 86) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 Z2247 48),Z6210,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3151 127),Z7187,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4796 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1645,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6478,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7358,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4950 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5753,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2700,(R Z6706 u116 116),Z2700,Z2700⟩,⟨Z3614,Z7655,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5147,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,(R Z6006 u68 68),Z2135,Z2135⟩,⟨(R (R Z3014 u90 90) u106 106),Z7067,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4526 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1481,(R (R Z5421 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6256,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3200,Z7233,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4836,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1736,(R (R Z5580 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7433,Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4982 u76 76),Z811,Z811⟩,⟨Z1905,(R Z5772 u106 106),Z1905,Z1905⟩,⟨(R u54 Z2768 54),(R Z6763 u68 68),(R u54 Z2768 54),(R u54 Z2768 54)⟩,⟨Z3649,Z7700,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4066 u26 26) u76 76) u90 90),Z88,Z88⟩,⟨Z1274,Z5192,Z1274,Z1274⟩,⟨Z2152,Z6118,Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R Z7115 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4621 u106 106),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1510,(R (R Z5512 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2342,Z6314,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z7256,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4869 u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1797,Z5630,Z1797,Z1797⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6584,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3489,(R Z7483 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z5023 u76 76),Z917,Z917⟩,⟨(R u40 Z1935 40),Z5804,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2837 127),(R Z6820 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,(R Z7756 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4266 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1371,(R Z5354 u86 86),Z1371,Z1371⟩,⟨Z2218,(R Z6160 u116 116),Z2218,Z2218⟩,⟨Z3109,Z7144,Z3109,Z3109⟩⟩,⟨⟨(R Z480 u26 26),(R Z4740 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1553,(R (R Z5539 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u48 Z2362 48),Z6432,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3261 127),Z7296,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1824 40),Z5712,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2610 49),Z6658,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R Z7627 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5054 u76 76),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2027 u104 104),Z5837,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6840 u68 68),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3769,Z7836,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5970 u68 68),Z2084,Z2084⟩,⟨Z2968,Z7042,Z2968,Z2968⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4410 u26 26) u90 90),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1427,(R Z5394 u86 86),Z1427,Z1427⟩,⟨(R u48 Z2253 48),Z6218,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3162 127),Z7193,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R Z4814 u26 26) u90 90),Z579,Z579⟩,⟨Z1655,(R (R Z5564 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6490,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨(R u49 Z2713 49),(R Z6737 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3619,Z7674,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5152,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2140,(R Z6014 u68 68),Z2140,Z2140⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4546,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1493,(R Z5457 u106 106),Z1493,Z1493⟩,⟨Z2300,Z6276,Z2300,Z2300⟩,⟨Z3215,Z7238,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R Z4852 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1759 u106 106),Z5587,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2531 113),Z6550,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z7439,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5003 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5780,Z1918,Z1918⟩,⟨(R u54 Z2774 54),(R Z6781 u68 68),(R u54 Z2774 54),(R u54 Z2774 54)⟩,⟨Z3665,(R Z7720 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4126 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z5330 u26 26) u86 86) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨Z3086,Z7120,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4654 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R (R Z5521 u26 26) u90 90),Z1520,Z1520⟩,⟨Z2347,Z6330,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7269 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z707,Z4875,Z707,Z707⟩,⟨Z1808,Z5653,Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6598,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7577,Z3496,Z3496⟩⟩,⟨⟨(R Z941 u20 20),(R Z5030 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,Z5815,Z1955,Z1955⟩,⟨(R u127 Z2847 127),(R Z6825 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,Z7762,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4278 u86 86),Z194,Z194⟩,⟨Z1382,(R Z5363 u86 86),Z1382,Z1382⟩,⟨Z2229,Z6172,Z2229,Z2229⟩,⟨(R Z3118 u116 116),Z7159,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4745 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5543 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,(R Z6440 u116 116),Z2366,Z2366⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7331,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4916 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1829 40),(R Z5718 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2635 113),Z6670,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7635,Z3575,Z3575⟩⟩,⟨⟨Z1046,(R Z5075 u86 86),Z1046,Z1046⟩,⟨(R u40 Z2033 40),(R Z5844 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u49 Z2927 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3794,Z7845,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1159 88),Z5124,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,(R Z5984 u68 68),Z2107,Z2107⟩,⟨(R Z2988 u26 26),Z7048,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u70 Z291 70),Z4470,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1447,(R (R Z5400 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2258,Z6230,Z2258,Z2258⟩,⟨(R u127 Z3166 127),(R Z7199 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z588,(R (R Z4818 u26 26) u90 90),Z588,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z6510,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7422,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z4970 u26 26) u76 76) u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1887,Z5762,Z1887,Z1887⟩,⟨(R u113 Z2743 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,Z7681,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1247,Z5162,Z1247,Z1247⟩,⟨Z2144,(R Z6026 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4566,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,(R Z5488 u106 106),Z1497,Z1497⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨(R Z3224 u118 118),Z7243,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4860,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),Z5600,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2537 113),(R Z6558 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7450 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5013 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5790,Z1923,Z1923⟩,⟨(R u54 Z2778 54),(R (R Z6790 u68 68) u116 116),(R u54 Z2778 54),(R u54 Z2778 54)⟩,⟨Z3701,(R Z7727 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R (R (R Z5334 u26 26) u86 86) u90 90),Z1343,Z1343⟩,⟨Z2191,Z6140,Z2191,Z2191⟩,⟨Z3092,(R Z7125 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4682,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1530,(R (R Z5530 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u48 Z2351 48),(R Z6340 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),Z7282,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,Z4882,Z713,Z713⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u113 Z2577 113),Z6612,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z5036 u76 76) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5820 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2855,(R Z6830 u68 68),Z2855,Z2855⟩,⟨Z3758,Z7772,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4294 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1392,(R Z5371 u86 86),Z1392,Z1392⟩,⟨Z2237,Z6186,Z2237,Z2237⟩,⟨(R Z3122 u116 116),(R Z7164 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4763,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5549 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,⟨(R u63 Z3271 63),Z7343,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,(R Z5725 u106 106),Z1833,Z1833⟩,⟨Z2655,(R Z6678 u116 116),Z2655,Z2655⟩,⟨Z3589,(R Z7640 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5080 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5851 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2940 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5138,Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R Z5994 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z7056,Z2992,Z2992⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4494,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1471,(R Z5411 u86 86),Z1471,Z1471⟩,⟨Z2262,Z6244,Z2262,Z2262⟩,⟨(R u54 Z3194 54),Z7227,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4823 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5574 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2520 49),(R Z6524 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,Z5767,Z1896,Z1896⟩,⟨(R u54 Z2756 54),(R Z6753 u68 68),(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3642,Z7692,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4038,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1257 u26 26),(R Z5173 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2148,Z6106,Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z7110,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4590,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,(R Z5493 u106 106),Z1503,Z1503⟩,⟨Z2326,Z6304,Z2326,Z2326⟩,⟨(R Z3228 u118 118),Z7251,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z693 u6 6),Z4865,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1785,Z5615,Z1785,Z1785⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6570,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3462,(R Z7465 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z887 u20 20),(R Z5018 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u54 (R u40 Z1927 40) 54),Z5795,(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u63 Z2815 63),(R (R Z6815 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,(R Z7738 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4182,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1364,Z1364⟩,⟨(R Z2211 u47 47),Z6152,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3097,Z7132,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),Z4721,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5534 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2358,Z6414,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7287 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4892,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u40 Z1819 40),Z5686,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2597 49),Z6626,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3538,Z7604,Z3538,Z3538⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z5041 u76 76) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2015,Z5829,Z2015,Z2015⟩,⟨(R u54 Z2870 54),(R Z6835 u68 68),(R u54 Z2870 54),(R u54 Z2870 54)⟩,⟨Z3763,(R Z7809 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4315 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1401,(R (R Z5375 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨(R u63 Z3137 63),(R Z7171 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4789 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1629,(R (R Z5554 u26 26) u90 90),Z1629,Z1629⟩,⟨(R (R Z2395 u106 106) u112 112),Z6470,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z7350 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4944 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1837 40),(R Z5733 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2670 u20 20),(R Z6690 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,Z7647,Z3595,Z3595⟩⟩,⟨⟨Z1081,(R Z5085 u86 86),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5868,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2952 113),(R Z6874 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R (R Z5104 u26 26) u90 90),Z1141,Z1141⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5964 u68 68),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2961,(R (R Z6882 u68 68) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4386 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5387 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u48 Z2248 48),Z6212,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3152 127),Z7190,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4798 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1647 88),(R (R Z5560 u26 26) u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6480,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7361,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4951 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5754 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6708 u116 116),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,⟨Z3615,Z7662,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5148,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2137,(R Z6008 u68 68),Z2137,Z2137⟩,⟨(R (R Z3015 u90 90) u106 106),Z7070,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4530,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1482,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1482,Z1482⟩,⟨(R (R Z2293 u76 76) u112 112),Z6260,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3209,Z7234,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),Z4849,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1737,(R (R Z5584 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6540,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z7434,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z5773 u106 106),Z1911,Z1911⟩,⟨(R u54 Z2769 54),(R Z6767 u68 68),(R u54 Z2769 54),(R u54 Z2769 54)⟩,⟨Z3651,(R Z7702 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4078 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1277,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1277,Z1277⟩,⟨Z2153,Z6120,Z2153,Z2153⟩,⟨Z3068,Z7117,Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4622 u106 106),Z406,Z406⟩,⟨Z1514,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1514,Z1514⟩,⟨Z2343,Z6316,Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z7261,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4871,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1798,Z5631,Z1798,Z1798⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6588,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3491,Z7567,Z3491,Z3491⟩⟩,⟨⟨Z934,(R Z5026 u76 76),Z934,Z934⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5805,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u127 Z2840 127),(R Z6821 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4270 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1375,(R Z5355 u86 86),Z1375,Z1375⟩,⟨Z2219,Z6166,Z2219,Z2219⟩,⟨Z3110,(R Z7149 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z481,(R Z4741 u76 76),Z481,Z481⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5540 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2363 48),Z6434,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3263 127),Z7299,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4910 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1825 40),Z5714,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2632 113),Z6660,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R Z7631 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z1025,(R Z5055 u76 76),Z1025,Z1025⟩,⟨(R Z2028 u104 104),(R Z5838 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z6842 u68 68),Z2912,Z2912⟩,⟨Z3773,(R Z7837 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1154 u24 24),(R (R Z5112 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,(R Z5978 u68 68),Z2086,Z2086⟩,⟨Z2977,Z7043,Z2977,Z2977⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4414 u26 26) u90 90),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u84 Z1429 84),(R Z5396 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2254 48),Z6220,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3163 127),Z7194,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R (R Z4815 u26 26) u90 90),Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5565 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6492,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3320,(R Z7389 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R Z6738 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7677,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3911 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1228 88),Z5154,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2141,(R Z6016 u68 68),Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7078,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4550,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,(R Z5466 u106 106),Z1494,Z1494⟩,⟨Z2301,Z6280,Z2301,Z2301⟩,⟨Z3216,Z7239,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4856,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1760 u106 106),Z5597,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2533 113),Z6552,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,Z7440,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨(R u54 Z2775 54),(R Z6782 u68 68),(R u54 Z2775 54),(R u54 Z2775 54)⟩,⟨Z3690,Z7723,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4127 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5331 u26 26) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2157,Z6132,Z2157,Z2157⟩,⟨Z3087,Z7122,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),(R Z4662 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1525 u26 26),(R (R Z5522 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2348,Z6334,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7278,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4876 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,Z5654,Z1809,Z1809⟩,⟨(R u49 Z2551 49),Z6600,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,Z7583,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z948 84),(R Z5033 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u70 Z1957 70),Z5816,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z2849 127),(R (R Z6826 u68 68) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R Z7763 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4282 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R Z5364 u86 86),Z1388,Z1388⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R Z3119 u116 116),(R Z7160 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4749 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5544 u26 26) u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,Z6446,Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7332,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4918 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1830 40),Z5722,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7637,Z3578,Z3578⟩⟩,⟨⟨Z1048,(R Z5077 u86 86),Z1048,Z1048⟩,⟨(R u40 Z2034 40),(R Z5845 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2929 49),(R Z6847 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3795,(R Z7847 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),Z5128,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,(R Z5986 u68 68),Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z7049,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4474,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1452,(R (R Z5401 u86 86) u106 106),Z1452,Z1452⟩,⟨(R u48 Z2259 48),Z6232,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3177,Z7216,Z3177,Z3177⟩⟩,⟨⟨Z590,(R (R (R Z4819 u26 26) u90 90) u106 106),Z590,Z590⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z6514,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z7423,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1891,Z5763,Z1891,Z1891⟩,⟨(R u113 Z2744 113),(R Z6747 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z7684,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1248,Z5164,Z1248,Z1248⟩,⟨Z2145,(R Z6028 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4568,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R Z5489 u106 106),Z1499,Z1499⟩,⟨(R Z2316 u47 47),Z6292,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3225 u118 118),Z7244,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z669,(R Z4861 u106 106),Z669,Z669⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u113 Z2538 113),(R Z6560 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z7453,Z3454,Z3454⟩⟩,⟨⟨Z864,(R (R Z5014 u76 76) u106 106),Z864,Z864⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨(R u54 Z2779 54),(R Z6806 u68 68),(R u54 Z2779 54),(R u54 Z2779 54)⟩,⟨Z3703,Z7729,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4162 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1349,Z1349⟩,⟨Z2193,Z6146,Z2193,Z2193⟩,⟨Z3094,Z7127,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4698,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1536,(R (R Z5531 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u48 Z2352 48),Z6346,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),Z7283,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4884 u106 106),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R (R Z2593 u116 116) u118 118),Z6616,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3517,Z7592,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5037 u76 76) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5821 u106 106),Z1977,Z1977⟩,⟨Z2859,(R Z6831 u68 68),Z2859,Z2859⟩,⟨Z3759,(R Z7773 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4302 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1393,(R Z5372 u86 86),Z1393,Z1393⟩,⟨Z2238,Z6190,Z2238,Z2238⟩,⟨(R Z3123 u116 116),Z7166,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4785 u26 26) u86 86) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R (R Z5550 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2383,Z6460,Z2383,Z2383⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7344,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4941 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z5729,Z1834,Z1834⟩,⟨Z2664,(R Z6680 u116 116),Z2664,Z2664⟩,⟨Z3591,Z7642,Z3591,Z3591⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5081 u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2040 40),(R Z5852 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2943 113),(R Z6869 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z5140,Z1171,Z1171⟩,⟨(R Z2131 u106 106),(R Z5996 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,Z7057,Z3002,Z3002⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4502,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1478,(R Z5416 u86 86),Z1478,Z1478⟩,⟨Z2276,Z6246,Z2276,Z2276⟩,⟨(R u54 Z3195 54),Z7228,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4824 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,(R (R Z5575 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6530,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,(R Z5768 u106 106),Z1899,Z1899⟩,⟨(R u54 Z2761 54),(R Z6754 u68 68),(R u54 Z2761 54),(R u54 Z2761 54)⟩,⟨Z3644,Z7693,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1259 u26 26),(R Z5177 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2149,Z6108,Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z7112,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4610,Z349,Z349⟩,⟨Z1504,(R (R Z5509 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2329,Z6306,Z2329,Z2329⟩,⟨(R Z3229 u118 118),Z7252,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z694,Z4866,Z694,Z694⟩,⟨Z1788,Z5617,Z1788,Z1788⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z7467,Z3465,Z3465⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5019 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1929,(R Z5797 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R Z6817 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3713,(R Z7745 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4186,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1366,(R Z5340 u86 86),Z1366,Z1366⟩,⟨(R Z2212 u47 47),Z6154,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3100,Z7133,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z4726,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1550 u86 86),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2359 48),Z6416,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3258 127),Z7289,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z720,Z4902,Z720,Z720⟩,⟨Z1821,Z5708,Z1821,Z1821⟩,⟨(R u49 Z2598 49),Z6628,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R Z7609 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u84 Z998 84),(R Z5044 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2016,Z5831,Z2016,Z2016⟩,⟨(R u54 (R u40 Z2871 40) 54),(R (R Z6836 u68 68) u116 116),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,⟨Z3764,(R Z7812 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4370 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1404,(R Z5379 u86 86),Z1404,Z1404⟩,⟨(R u48 Z2243 48),Z6200,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3138 63),Z7173,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4790 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R (R Z5556 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6472,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),Z7352,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1838,Z5746,Z1838,Z1838⟩,⟨(R Z2671 u20 20),(R Z6692 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,Z7648,Z3596,Z3596⟩⟩,⟨⟨(R u54 Z1083 54),(R Z5086 u86 86),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5942 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2953 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1142,(R (R Z5105 u26 26) u90 90),Z1142,Z1142⟩,⟨(R u40 Z2053 40),(R Z5966 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2965,Z7038,Z2965,Z2965⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4401 u26 26) u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5389 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u48 Z2249 48),Z6214,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3153 127),Z7191,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4806 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1649 88),(R (R Z5561 u26 26) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6482 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u112 112),Z7365,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4959 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5755,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6731 u68 68),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3616,(R Z7664 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5149,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2138,(R Z6010 u68 68),Z2138,Z2138⟩,⟨(R (R Z3016 u90 90) u106 106),Z7071,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4534,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1490,(R (R Z5428 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6264,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3210,(R Z7235 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),Z4850,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1750,(R (R Z5585 u26 26) u90 90),Z1750,Z1750⟩,⟨(R u113 Z2529 113),Z6546,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7435,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5776,Z1913,Z1913⟩,⟨(R u54 Z2771 54),(R Z6768 u68 68),(R u54 Z2771 54),(R u54 Z2771 54)⟩,⟨Z3661,Z7708,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4094 u76 76) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨Z3071,Z7118,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1515,(R (R Z5518 u26 26) u90 90),Z1515,Z1515⟩,⟨Z2344,Z6318,Z2344,Z2344⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7262 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u70 Z705 70),Z4873,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1799,Z5650,Z1799,Z1799⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z6590 u116 116),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3493,Z7573,Z3493,Z3493⟩⟩,⟨⟨Z935,(R Z5027 u76 76),Z935,Z935⟩,⟨(R u54 (R u40 Z1938 40) 54),Z5808,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u127 Z2841 127),(R Z6823 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,Z7759,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4271 u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1377,(R Z5360 u86 86),Z1377,Z1377⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3113,Z7151,Z3113,Z3113⟩⟩,⟨⟨(R Z483 u26 26),(R Z4742 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5541 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2364 48),Z6436,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R Z7304 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R Z4911 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R Z6662 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7633,Z3561,Z3561⟩⟩,⟨⟨Z1037,(R Z5073 u86 86),Z1037,Z1037⟩,⟨Z2029,(R Z5840 u106 106),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6843 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3774,Z7839,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1156 88),(R (R Z5113 u26 26) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2089,(R Z5980 u68 68),Z2089,Z2089⟩,⟨Z2986,Z7045,Z2986,Z2986⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4416 u26 26) u90 90),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u84 Z1438 84),(R (R Z5397 u86 86) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2255 48),(R Z6222 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3164 127),Z7197,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R (R Z4816 u26 26) u90 90),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z7391,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,Z5760,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6742 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z7678,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5157,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2142,(R (R Z6018 u68 68) u116 116),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7079 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4554,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,(R Z5474 u106 106),Z1495,Z1495⟩,⟨Z2302,(R Z6282 u116 116),Z2302,Z2302⟩,⟨Z3219,Z7240,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z658 79),Z4857,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2534 113),Z6554,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z7441 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z5787,Z1920,Z1920⟩,⟨(R u54 Z2776 54),(R Z6783 u68 68),(R u54 Z2776 54),(R u54 Z2776 54)⟩,⟨Z3691,(R Z7724 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4134 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1287,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1287,Z1287⟩,⟨Z2162,Z6136,Z2162,Z2162⟩,⟨Z3089,Z7123,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z437 65),(R Z4665 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1526 u26 26),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u48 Z2349 48),Z6336,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3251 127),Z7279,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4880,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1812,Z5655,Z1812,Z1812⟩,⟨(R u113 Z2575 113),Z6606,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z949 84),(R Z5034 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u70 Z1959 70),(R Z5817 u106 106),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z2850 127),(R Z6828 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3745,Z7765,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4286 u86 86) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1389,(R Z5365 u86 86),Z1389,Z1389⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3120,Z7162,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4752 u86 86),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5546 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2368,Z6452,Z2368,Z2368⟩,⟨(R u63 Z3269 63),Z7338,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4920 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1831 40),Z5723,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2645 u116 116),Z6674,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3582,Z7638,Z3582,Z3582⟩⟩,⟨⟨Z1065,(R Z5078 u86 86),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5846 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2930 49),(R Z6851 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3797,(R Z7850 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z5135,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,(R Z5990 u68 68),Z2121,Z2121⟩,⟨(R Z2990 u26 26),(R Z7050 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u70 Z295 70),Z4478,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1464,(R (R Z5402 u86 86) u106 106),Z1464,Z1464⟩,⟨(R u48 Z2260 48),Z6234,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u54 Z3182 54),(R Z7224 u116 116),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨Z618,(R (R Z4820 u26 26) u90 90),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),Z6520,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7424,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1892,Z5765,Z1892,Z1892⟩,⟨(R u113 Z2745 113),(R Z6749 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7686 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4006,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1254,(R Z5165 u106 106),Z1254,Z1254⟩,⟨Z2146,Z6102,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7108,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4578,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,(R Z5491 u106 106),Z1500,Z1500⟩,⟨(R Z2318 u47 47),Z6298,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3226,(R Z7245 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z671,Z4862,Z671,Z671⟩,⟨Z1782,Z5608,Z1782,Z1782⟩,⟨(R u113 Z2540 113),Z6566,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7457,Z3456,Z3456⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5015 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 Z1925 40),Z5793,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2806,(R Z6807 u68 68),Z2806,Z2806⟩,⟨Z3706,(R Z7731 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4170,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1355,Z1355⟩,⟨Z2203,Z6148,Z2203,Z2203⟩,⟨Z3095,Z7128,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),Z4702,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1542,(R (R Z5532 u26 26) u90 90),Z1542,Z1542⟩,⟨Z2355,Z6348,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7284 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4886 u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1817,(R Z5673 u106 106),Z1817,Z1817⟩,⟨Z2594,(R Z6618 u116 116),Z2594,Z2594⟩,⟨Z3521,(R Z7594 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z5039 u76 76) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 Z1978 40),(R Z5822 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u54 Z2860 54),(R Z6833 u68 68),(R u54 Z2860 54),(R u54 Z2860 54)⟩,⟨Z3760,(R Z7788 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4306 u86 86),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1394,(R Z5373 u86 86),Z1394,Z1394⟩,⟨Z2240,Z6194,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z7167 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4787 u86 86),Z512,Z512⟩,⟨(R Z1627 u24 24),(R (R Z5551 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2384,Z6462,Z2384,Z2384⟩,⟨(R u63 Z3273 63),Z7348,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4942 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1835 40),Z5730,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,Z6686,Z2668,Z2668⟩,⟨Z3593,Z7644,Z3593,Z3593⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5082 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5854,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2946 113),(R Z6870 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨(R Z2133 u106 106),(R Z5998 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z7058,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4518,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1479,(R (R Z5419 u26 26) u90 90),Z1479,Z1479⟩,⟨(R (R Z2289 u106 106) u112 112),Z6248,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,Z7229,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4825 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1733,(R (R Z5578 u26 26) u90 90),Z1733,Z1733⟩,⟨(R u113 Z2525 113),Z6532,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,Z7430,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,(R Z5769 u106 106),Z1900,Z1900⟩,⟨(R u54 Z2766 54),(R Z6755 u68 68),(R u54 Z2766 54),(R u54 Z2766 54)⟩,⟨Z3645,(R Z7694 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4058 u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1260 u26 26),Z5184,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2150,Z6110,Z2150,Z2150⟩,⟨(R u127 Z3061 127),Z7113,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4611,Z353,Z353⟩,⟨Z1508,(R (R Z5510 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2338,Z6310,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z7253,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4867,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨(R u49 Z2544 49),Z6578,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7479,Z3467,Z3467⟩⟩,⟨⟨(R Z889 u26 26),(R Z5021 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u54 Z1930 54),(R Z5799 u106 106),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2829,(R Z6818 u68 68),Z2829,Z2829⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4258 u26 26) u86 86) u90 90),Z159,Z159⟩,⟨Z1369,(R Z5351 u86 86),Z1369,Z1369⟩,⟨(R Z2214 u47 47),Z6156,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3101,(R Z7134 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z459,(R (R (R Z4737 u26 26) u76 76) u90 90),Z459,Z459⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5536 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 Z2360 48),Z6426,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3259 127),(R Z7291 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4903,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5709,Z1822,Z1822⟩,⟨(R u49 Z2606 49),Z6654,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3542,Z7623,Z3542,Z3542⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5045 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2024 u104 104),Z5835,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z6838 u68 68),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩,⟨Z3765,(R Z7816 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4374 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R Z5381 u86 86),Z1413,Z1413⟩,⟨Z2245,Z6202,Z2245,Z2245⟩,⟨(R u63 Z3139 63),Z7177,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4791 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R (R Z5557 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6474,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7356,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4946 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1846,Z5750,Z1846,Z1846⟩,⟨(R Z2672 u20 20),Z6698,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3602,(R Z7649 u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u54 Z1085 54),(R Z5087 u86 86),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u40 Z2046 40),(R Z5958 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2955 113),(R Z6877 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29657 ok29657)
