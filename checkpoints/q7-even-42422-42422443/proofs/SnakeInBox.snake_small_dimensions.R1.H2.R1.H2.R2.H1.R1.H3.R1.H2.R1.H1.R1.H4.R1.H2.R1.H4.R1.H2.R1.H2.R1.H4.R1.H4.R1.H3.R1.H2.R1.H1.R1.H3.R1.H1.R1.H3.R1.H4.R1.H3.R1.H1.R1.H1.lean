import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 134153707094086) (lf 57349)) (node (lf 56628540153895) (lf 1117010368419266646) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495245659191197764) (lf 136354072559706) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 136905372803303) (lf 1044956066809110620) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368171745412) (lf 3391821) (lf 936852081955340348) (lf 92368171745412)) (node (lf 102816082649227) (lf 756690504137375772) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 9127583752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 8560181037701221892104) (lf 1990771) (lf 1990771))) (node (node (lf 1243039678521843716) (lf 3375485) (lf 9003056054142271029322) (lf 1243039678521843716)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 12819152934) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 9003001981259928535060) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12684861595) (lf 589859) (lf 12684861595) (lf 12684861595)) (node (lf 680003) (lf 1080958476085690412) (lf 680003) (lf 680003)) (node (lf 17248821409) (lf 891813887665029176) (lf 17248821409) (lf 17248821409)) (node (lf 974959) (lf 7674737338654227218470) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3309867) (lf 14764834908) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1008892084880637968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 1116994970222919738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 6125057697579801018376) (lf 7315742763) (lf 7315742763))) (node (node (lf 10470113412) (lf 3424599) (lf 936857579513495620) (lf 10470113412)) (node (lf 11611234469) (lf 117658213859356) (lf 11611234469) (lf 11611234469)) (node (lf 12544200348022960848916) (lf 1044940126038065160) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 107214597963792) (lf 1098999263142969436) (lf 14429642899)) (node (lf 32439015923739) (lf 963862685005971496) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 945860936517435434) (lf 6241869853) (lf 6241869853)) (node (lf 17249018041) (lf 114360215797796) (lf 17249018041) (lf 17249018041))) (node (node (lf 188431) (lf 16644595832) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 136351119769646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 103361341546556) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 990885382684442666) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 990889781804892210) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 1008900880973791248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6510223433) (lf 1080987063388209224) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3514795) (lf 1044950569250865220) (lf 13892706439)) (node (lf 1071961176664227982) (lf 9298113862040845713436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 891794096455729172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 6936804515414115024916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458889) (lf 927848736091652124) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150619963546) (lf 9298140890235679752232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 13556768842) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 90167201792036) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830173) (lf 981891933633462330) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 138550679928886) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 909835982755938374) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281824) (lf 12348588088) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1098979471933341752) (lf 11208351879)) (node (lf 1044936279962452104) (lf 16912449552) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16107962577) (lf 9150666041026793046100) (lf 16107962577) (lf 16107962577)) (node (lf 1974385) (lf 7305739390291907379208) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3457393) (lf 990900776921169990) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8043555127638289121320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843413) (lf 105014366863396) (lf 1843413) (lf 1843413)) (node (lf 16712130803) (lf 8560181044298291658772) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 107213927022636) (lf 14698111123) (lf 14698111123)) (node (lf 103916332482716) (lf 116559775957036) (lf 103916332482716) (lf 103916332482716)) (node (lf 778319) (lf 860290894866645042) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 97867675353126) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773096719422698307588) (lf 981897981551394894) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173398212802) (lf 16912449608) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 111057922941002) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 12617351228) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548869) (lf 3260709) (lf 13556875338) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1117012567442522202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 138553498501216) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388457) (lf 127556167499880) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 3457359) (lf 103361341325372) (lf 1171595)) (node (lf 8633859947400709554314) (lf 8855193845887406506012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 860290892048072712) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 8117504215927661133832) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312389) (lf 3506557) (lf 8560280156475442823248) (lf 10537312389)) (node (lf 8120639543) (lf 6863008542915004121128) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 945847187588923430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 6789149506826970382372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12684894365) (lf 14228676692) (lf 12684894365) (lf 12684894365)) (node (lf 5704851525) (lf 9150512896649229615148) (lf 5704851525) (lf 5704851525)) (node (lf 942183) (lf 1044936275599810616) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 101166478721066) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3457325) (lf 16375513196) (lf 1597579)) (node (lf 1384489) (lf 837761893560287248) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1008919572671742024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 738665110243147784) (lf 16846250187) (lf 16846250187))) (node (node (lf 11544002692) (lf 3473755) (lf 1098987168514752580) (lf 11544002692)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 1098983321566609416) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867123) (lf 93468420816916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659209) (lf 113260637044752) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648939) (lf 1116985074618269736) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 105014769844266) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 11006738468) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319055) (lf 878304194132918326) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 927837185985019950) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990819) (lf 111057050353732) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 909820590465564714) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7674692312553558081592) (lf 11074183301)) (node (lf 101716168335497) (lf 11677319184) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223377) (lf 1135039055815114824) (lf 6510223377) (lf 6510223377)) (node (lf 7449927727) (lf 111059801817096) (lf 7449927727) (lf 7449927727))) (node (node (lf 1224996691971784712) (lf 3309923) (lf 120953527566404) (lf 1224996691971784712)) (node (lf 63225878470707) (lf 9150593952646429409308) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134423) (lf 945860935041040404) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982863588) (lf 9002839851673342902292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 828750302433935496) (lf 1116999920441557020) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094124061) (lf 9150666016837537234984) (lf 4094124061) (lf 4094124061)) (node (lf 123709890928797) (lf 14094426194) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889558125) (lf 891802893421166628) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319069) (lf 1116999922454822970) (lf 1319069) (lf 1319069)) (node (lf 12101424440460528091144) (lf 117660227125306) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 134155989721252) (lf 990900776048754758) (lf 134155989721252) (lf 134155989721252)) (node (lf 3285391) (lf 115461069619256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8117477220718175928376) (lf 13356032135)) (node (lf 58827831877675) (lf 123151745351696) (lf 58827831877675) (lf 58827831877675)) (node (lf 63228026216531) (lf 9298276025712291807322) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992464) (lf 7305757404690416893960) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 3178869) (lf 1098987168515063878) (lf 12013723795)) (node (lf 65424633258023) (lf 9297933724652820332584) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 909832139095752740) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 8560199058696801173524) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 107214061240366) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 131952938975276) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 909832140035276850) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 108862791794726) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 1080977173353726030) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 990906273606893648) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 13959299140) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1117015865977405536) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 7822257256844736544822) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579048063144) (lf 81372987424776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3227987) (lf 9002902924058358759484) (lf 11476787339)) (node (lf 33538124898341) (lf 9150359765465805717532) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 945830695786921992) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 3473791) (lf 1098992666073202768) (lf 1237015)) (node (lf 12416639145) (lf 8264961092519480180776) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 12819185706) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283625) (lf 7674611236765148987428) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 14631329882) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 103360468910140) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 111062083518506) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3506479) (lf 97863783186482) (lf 1089541)) (node (lf 31338833174537) (lf 1008898681950502928) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 1008922871206674504) (lf 7583965263) (lf 7583965263)) (node (lf 7584194667) (lf 738665112927502344) (lf 7584194667) (lf 7584194667))) (node (node (lf 3154255887) (lf 3293533) (lf 1044946171204288580) (lf 3154255887)) (node (lf 1360147563759845390) (lf 1008892084880998428) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16443482325) (lf 860280997248581652) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681444) (lf 9932668948) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237129) (lf 123156241842192) (lf 1237129) (lf 1237129)) (node (lf 138001394393259) (lf 8855364989270316662824) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 12819300408) (lf 8389369941) (lf 8389369941)) (node (lf 16980599027) (lf 8560118002699601379364) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 1008906383028650038) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 1135002771931070510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 115455096930372) (lf 7852597349) (lf 7852597349)) (node (lf 1056881) (lf 11945934898) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 9002857885863061717048) (lf 2617319431)) (node (lf 128105521160357) (lf 589840) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843385361) (lf 9298113889528636407886) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 127552476479496) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728584) (lf 3260777) (lf 134148204101700) (lf 10035389081661512728584)) (node (lf 102816619585683) (lf 6420241649148895789096) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 1044940126843371540) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982748884) (lf 936830091722784788) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959644179) (lf 11274838056) (lf 3959644179) (lf 3959644179)) (node (lf 4094009373) (lf 783720897994670124) (lf 4094009373) (lf 4094009373)) (node (lf 1008927827197329564) (lf 14967079004) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68726792364093) (lf 909817291930681380) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 303139) (lf 116559171977288) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 138550948364346) (lf 6107553867) (lf 6107553867)) (node (lf 7047274535) (lf 108858899685446) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 936849884811231288) (lf 22541129293829)) (node (lf 90068884478223274941366282) (lf 954876376337989648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 134153237332063) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 936823494653018120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 3252619) (lf 8117513259410799607882) (lf 14161436819)) (node (lf 135802102669491) (lf 9150368779262130241576) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 945846088077295652) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 8560226080294565445652) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 981891932828155950) (lf 51131384569877) (lf 51131384569877)) (node (lf 175930450870328) (lf 7600878308063751618604) (lf 175930450870328) (lf 175930450870328)) (node (lf 12987084341976450695200) (lf 990896933328093234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606779068) (lf 127554489745446) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1026915284316102818) (lf 981901280086278228) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6241738821) (lf 123159530176596) (lf 6241738821) (lf 6241738821)) (node (lf 66527500738633) (lf 990907379560972370) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326229) (lf 884804) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 127557442535506) (lf 1335429)) (node (lf 100617059360903) (lf 756690501989793808) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858267791) (lf 9150539923744552026166) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621449384) (lf 7674512142180183867400) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3391829) (lf 8117504244514963456060) (lf 13624500363)) (node (lf 1351112876580225060) (lf 102265050841116) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 51132995510293) (lf 945860934235734024) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 1044909887589253128) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 1335363) (lf 1044950569519480914) (lf 1237127)) (node (lf 136351858475176) (lf 8264979106917989695528) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869909) (lf 105014769516586) (lf 6241869909) (lf 6241869909)) (node (lf 136905641238713) (lf 103365099356196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270359) (lf 16107724912) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 9298276000423524368428) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 936852082962071612) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 127554758180906) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 909824988512075826) (lf 2483200005)) (node (lf 57728185999397) (lf 819749693805658128) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523123217) (lf 1008923970718318664) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194605) (lf 8560036922513145774088) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301985295) (lf 3408225) (lf 1044949469739221060) (lf 5301985295)) (node (lf 131403384938639) (lf 9298086840443081441308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 801722103908155412) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250566740) (lf 120956211920916) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1319061) (lf 10940022812) (lf 1319061) (lf 1319061)) (node (lf 138001260044443) (lf 8855392010868080934952) (lf 138001260044443) (lf 138001260044443)) (node (lf 105181121531399715726983196) (lf 1826884) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846315739) (lf 909817289648930852) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 107214866546746) (lf 1564815) (lf 1564815)) (node (lf 57729796874311) (lf 116560447045686) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 12818677828) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 127555295051826) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 945857082321043512) (lf 9597689991)) (node (lf 1044936279962468516) (lf 14630469648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15034097870) (lf 8265123246295321624660) (lf 15034097870) (lf 15034097870)) (node (lf 16040911055) (lf 8117369107938839773192) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3285391) (lf 8117513257211776352326) (lf 3422724115)) (node (lf 837769598262853778) (lf 774711499716657192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950551) (lf 1098983322371915796) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 1098959680724041748) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 11544059948) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 100067101294636) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135030266232471708) (lf 884831) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852565098911132447113276) (lf 990882085223497764) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 136352529055816) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 14630469704) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 114361826410556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152083120300038) (lf 3195211) (lf 1044936275868319800) (lf 9740205152083120300038)) (node (lf 129204361732267) (lf 1080987063388209168) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 738665112055087112) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124957392) (lf 74774039003144) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 8560280153176907939914) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1044925280483532836) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 8560235087493820203028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10478164998020239958036) (lf 12215148598) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1597507) (lf 927836086473392172) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 105015306715186) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 8560118003799113007142) (lf 1056887) (lf 1056887))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 7315529797) (lf 123159664394326) (lf 7315529797) (lf 7315529797)) (node (lf 66527500509225) (lf 115461539594322) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 115462009143366) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 114362765934666) (lf 90117)) (node (lf 30239724199943) (lf 1135024766928781398) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495254456089575498) (lf 138553095848026) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 132506789404841) (lf 120959097733212) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3490125) (lf 945859281344299068) (lf 1138699)) (node (lf 129205167055019) (lf 7822176177757792567324) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 860285394489851912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 891787500258377736) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312403) (lf 3391869) (lf 1098989367538319434) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 91265841004582) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710125199416) (lf 1044916484659019796) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14832345243) (lf 1335368) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 1116987273641525292) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 909832140437930040) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14093889000144529899614) (lf 8117504232420335550502) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1597575) (lf 3326251) (lf 134155183489116) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1134992876326060048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 9150539925943575281722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 90169080578056) (lf 7181262891) (lf 7181262891))) (node (node (lf 11543855236) (lf 3473751) (lf 990900775847247940) (lf 11543855236)) (node (lf 12684992683) (lf 119857237147676) (lf 12684992683) (lf 12684992683)) (node (lf 12544308438262509764628) (lf 1044909887320743944) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16309182643) (lf 747678906567671828) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 107214866432016) (lf 1099005860212736104) (lf 12282159239)) (node (lf 67623924949035) (lf 981877083783888936) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 945849386612178986) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 115459727441956) (lf 16712016057) (lf 16712016057))) (node (node (lf 10551960966120767406094) (lf 16912769148) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217821735768159698950) (lf 138550143057966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 1098983325056270396) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 93465736675370) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074084997) (lf 3309881) (lf 846777889579302968) (lf 11074084997)) (node (lf 101716168335525) (lf 1080958476085461008) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 1117015860944044104) (lf 7583965257) (lf 7583965257)) (node (lf 7584211023) (lf 103363220307976) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3539297) (lf 115455969345604) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 8265123215508996046876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 909832138022010900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205973) (lf 828743699860488212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319049) (lf 963877533110681628) (lf 1319049) (lf 1319049)) (node (lf 9224227823600260169882) (lf 8855446054063609479208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 13960208464) (lf 121510733455517) (lf 121510733455517)) (node (lf 9298289549712696230074) (lf 1098968476817063972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270353) (lf 1008908582051905594) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 12482838586) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 936857580520210502) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 108863999754296) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 1400875) (lf 954865381221548048) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 9298239993616737894484) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 7674674271766769500168) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3482023) (lf 9003002008747719229510) (lf 10403094675)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 2040021) (lf 90166329376804) (lf 2040021) (lf 2040021)) (node (lf 16712130791) (lf 891794097328144404) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 11678277678) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198956) (lf 117659287601196) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843423) (lf 105015306387506) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 101166210285606) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 1008919577168183374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 116562057658446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 122609103372362) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 134153036005436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 134153975529546) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100948774286038799349235726) (lf 136355548954736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835899561) (lf 127550597431391) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269899) (lf 3490127) (lf 7674737350748855124028) (lf 1269899)) (node (lf 8633913990596238000266) (lf 9150341751067296202780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 105012487815176) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896947) (lf 8560226073697495678984) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295474325) (lf 3359103) (lf 990906274479308880) (lf 14295474325)) (node (lf 66524279136297) (lf 819747495990444072) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 990883183862710310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130793) (lf 7674593222366639472676) (lf 16712130793) (lf 16712130793))) (node (node (lf 14832378013) (lf 14362632278) (lf 14832378013) (lf 14832378013)) (node (lf 4899512325) (lf 8265096202707324796972) (lf 4899512325) (lf 4899512325)) (node (lf 942187) (lf 105015709368376) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 103365502009386) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3359023) (lf 6936804531906789441586) (lf 1335443)) (node (lf 31338833174565) (lf 92363808899088) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 1117005965339246664) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 7305649318299359805448) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3490139) (lf 936859778536783940) (lf 1171471)) (node (lf 61026049810471) (lf 138548935098396) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 860277698713649172) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306159701) (lf 97866467393556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416376981) (lf 116561319460880) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648923) (lf 1134999473396187176) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402717) (lf 93465736896554) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 134151425392676) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564833) (lf 927848737836482614) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 954858784151896110) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8929278100447367282850) (lf 122609103093828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 990885383758381098) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3178813) (lf 8117414170323392626744) (lf 1105927)) (node (lf 128105521160359) (lf 95662343831568) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965201) (lf 1135043453861691464) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 114358336749576) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728584) (lf 3342691) (lf 1098999263142838340) (lf 10035389081661512728584)) (node (lf 11289668611578869858322) (lf 9298167905236374257692) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577650887) (lf 945837291984273428) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863572) (lf 7674692292762348781588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 9298239969427482083368) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218653) (lf 14093639762) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 7674755351953225105444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813469) (lf 1135014320964337722) (lf 15100813469) (lf 15100813469)) (node (lf 12101532530700077023240) (lf 123157785346106) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1892455) (lf 1044943978019749958) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 120958627840056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 909828287046959160) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 131948912115728) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 9298276029010826690656) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242064) (lf 7674692286165279014920) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 3277173) (lf 7748569370736682729546) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 95668786282536) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398278219) (lf 909817291058266148) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 9002920916466635718676) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 136350985551916) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 936853737799548978) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 114360350015526) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125905692598437) (lf 1117005970372755534) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436432453) (lf 136353267253326) (lf 5436432453) (lf 5436432453)) (node (lf 9076870068535266164902) (lf 1044949475577888848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 14093533252) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 13959528528) (lf 1106053)) (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 1008906378532159542) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080992019110461608) (lf 666607516205088776) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 3277139) (lf 8117477222917199183932) (lf 13624270987)) (node (lf 59926403964965) (lf 95667980976156) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 909832137216704520) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 8560280116893024223240) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3506559) (lf 8560280157574954451026) (lf 5838659591)) (node (lf 136901614297257) (lf 9297978760649094119464) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321755) (lf 860285396771553322) (lf 6510321755) (lf 6510321755)) (node (lf 17249018101) (lf 8117333094534983532580) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832607389) (lf 15033720928) (lf 14832607389) (lf 14832607389)) (node (lf 47834058006599) (lf 9150593961442522431532) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 891817742196850748) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 114360618450986) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 8117459203021131530290) (lf 1409359877)) (node (lf 57728185999399) (lf 1116985074618007568) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465169) (lf 1080980466318344264) (lf 5436465169) (lf 5436465169)) (node (lf 8389501035) (lf 91268592222216) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301739535) (lf 3342685) (lf 1098989367538040900) (lf 5301739535)) (node (lf 96218744414351) (lf 1080949679992668188) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 12819005460) (lf 14832803989) (lf 14832803989)) (node (lf 13724936103172250681428) (lf 111060607123476) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1515671) (lf 123158389325840) (lf 1515671) (lf 1515671)) (node (lf 102816351084699) (lf 9150512894450206359592) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 12819333180) (lf 6241820701) (lf 6241820701)) (node (lf 16980599019) (lf 7674692301558441803812) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 1008913531129298998) (lf 1826971) (lf 1826971)) (node (lf 44535120453701) (lf 9298113871936450363438) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 120952655151172) (lf 7047258181) (lf 7047258181)) (node (lf 1056865) (lf 114361155321906) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 891813885987291192) (lf 4764803079)) (node (lf 128104447385737) (lf 13825064976) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 8043744299713359953998) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 9127690248) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023081257508872) (lf 3309929) (lf 8560199086184591867974) (lf 1225023081257508872)) (node (lf 133603213631667) (lf 94569274638376) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 945837291111743508) (lf 2023543) (lf 2023543))) (node (node (lf 6107127819) (lf 13087604776) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 7822203208151649861676) (lf 8389107757) (lf 8389107757)) (node (lf 9298167940976811344028) (lf 15570821224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 8117504231320823922724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 117660831105096) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 13825065032) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 1098987173548294214) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 12617023548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 9002956965054864048184) (lf 40133315338245)) (node (lf 90068884532266470469812234) (lf 1008919572671741968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 860268901815189512) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419314385) (lf 945830694041976840) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 8560235117180634153034) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 990896932388569124) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 936830093601931284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478020867438799962132) (lf 1008913530592428078) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1441222253529727008) (lf 7822239236948668891180) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 106390194929471084095471648) (lf 990889780932476978) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139548161054572732) (lf 11140956198) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315480645) (lf 131955623329876) (lf 7315480645) (lf 7315480645)) (node (lf 66528037642313) (lf 990907373118521426) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 16375513156) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 14093746258) (lf 1597573)) (node (lf 127005875364007) (lf 10469212176) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967695) (lf 9150593966940080570422) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 8117233999950018412552) (lf 1925227) (lf 1925227))) (node (node (lf 11611119755) (lf 3424597) (lf 8560280145480326545468) (lf 11611119755)) (node (lf 1351139265865949226) (lf 10469572636) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 64327672045589) (lf 945830694914506760) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 9003056017858387312648) (lf 16577880275) (lf 16577880275))) (node (node (lf 1499287) (lf 107214597963811) (lf 9003056058540317540434) (lf 1499287)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 93464864260138) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114361) (lf 11006410788) (lf 16712114361) (lf 16712114361))) (node (node (lf 270351) (lf 16643981347) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 102266258800686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 945860937725395004) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 11409391658) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 936846586276347954) (lf 4630683653)) (node (lf 57727112224777) (lf 94562832187408) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192783) (lf 1008926169741606984) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 93467615510536) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745222795) (lf 3440993) (lf 114356457701444) (lf 11745222795)) (node (lf 855780147877691534) (lf 8043735265026314502172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 860288693830090772) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 127553281785876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416360585) (lf 13087506460) (lf 12416360585) (lf 12416360585)) (node (lf 7010609527555859234970) (lf 9150539916047970631720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 13289119814) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846315707) (lf 936838887815807012) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 7248535620) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 11946262578) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 990893079265837112) (lf 10134560903)) (node (lf 1044928033423917192) (lf 15033171984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16107839694) (lf 8855419056655101018196) (lf 16107839694) (lf 16107839694)) (node (lf 16040911023) (lf 801715507710803976) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3375473) (lf 8560235114981610897478) (lf 5570207763)) (node (lf 1089973376620322978) (lf 7600833269868454576168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843415) (lf 860280998322323492) (lf 1843415) (lf 1843415)) (node (lf 8121147447) (lf 7453376399873705295892) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 13087637548) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 102266124582956) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 16376127604) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 1044925280752042020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 138551552344136) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 15033172040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 1044946177043005514) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 115461338054716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083120300036) (lf 3244363) (lf 1098979471933669432) (lf 9740205152083120300036)) (node (lf 102815948431499) (lf 1135030259721961488) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 747672311309844488) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541456) (lf 1098953083654275080) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1243039678521843730) (lf 3539321) (lf 990902975944425546) (lf 1243039678521843730)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 105014367191076) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 9002956945263654748180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361557) (lf 13087719478) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 954857684640268332) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 1098983324385181746) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056879) (lf 945847186716393510) (lf 1056879) (lf 1056879))) (node (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628113) (lf 136353804124246) (lf 7315628113) (lf 7315628113)) (node (lf 108807751488355205487820840) (lf 115455969452114) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 120959567364166) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 115462277578826) (lf 155653)) (node (lf 56628540203047) (lf 1008926176385433690) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254456089575492) (lf 131956428636256) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 136904835915945) (lf 120953527591004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033385995) (lf 3359055) (lf 990895278289092668) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 8043537106642709839900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 860288693024784392) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 9002902895471056437256) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408787) (lf 3416479) (lf 8117513262709334491216) (lf 14295408787)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 909818390569893926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 9003056024455457079316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805813397) (lf 1597512) (lf 10805813397) (lf 10805813397)) (node (lf 1663171) (lf 1135001672419442732) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 936849883938816056) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 9002956955159259398182) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3375405) (lf 15570141288) (lf 1204363)) (node (lf 8486322021408760414342) (lf 774711497837576208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 9298113878533520130106) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819))) (node (node (lf 11544002698) (lf 3359067) (lf 1044943972181000260) (lf 11544002698)) (node (lf 12684992677) (lf 123155772080156) (lf 12684992677) (lf 12684992677)) (node (lf 14832804051) (lf 105012488142856) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 7748380189865518874644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 10939334672) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281242) (lf 1008898681950765096) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510321749) (lf 990896932791222314) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360888) (lf 120957285662756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319067) (lf 16912449603) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 7822239238048180518958) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925283) (lf 108864469516356) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 8117459198623085019178) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1220741) (lf 3326265) (lf 7305757431078695960632) (lf 1220741)) (node (lf 92919941079177) (lf 1116987273641295888) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 1135030259721961544) (lf 5436416017) (lf 5436416017)) (node (lf 7584210991) (lf 9127362568) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190347636870) (lf 3162467) (lf 1098993765584617540) (lf 927837190347636870)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 909808494965243924) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461525) (lf 7748461254658811691028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515681) (lf 981891931620196380) (lf 1515681) (lf 1515681)) (node (lf 1548349) (lf 9150593959243499175976) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 13959422032) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8117459195324550135844) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 1008913531397734458) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874249) (lf 113262180548666) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 945864786217418822) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 111063023042616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 32438747504683) (lf 113254932742160) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 8265123247394833252438) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 8560117987306438590472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3506545) (lf 1044943972449714246) (lf 12013707411)) (node (lf 31339772796967) (lf 8855211866882985787432) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040033) (lf 891817740586237988) (lf 2040033) (lf 2040033)) (node (lf 16712130775) (lf 7748542319452104507412) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 13087653934) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 119858310889516) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 97862910771250) (lf 1827035) (lf 1827035)) (node (lf 141304224719037) (lf 103365233573926) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348921001831055364) (lf 1008919579315667022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 117661569302606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 1098989372571549770) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 13288128580) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 115462680232016) (lf 155655)) (node (lf 100617059377319) (lf 1080987066810892384) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 138554572243056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803241) (lf 1099005865245966440) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1400971) (lf 3162451) (lf 8117459208518689669180) (lf 1400971)) (node (lf 8633913991695749628042) (lf 9297915703657241051164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 74773166587912) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 936823496532164616) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295408773) (lf 3383707) (lf 9003002014245277368400) (lf 14295408773)) (node (lf 8120639529) (lf 7822239234749645635624) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 1044926379995160614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 8560036937906308562980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12684861589) (lf 14362894422) (lf 12684861589) (lf 12684861589)) (node (lf 6778691653) (lf 8855392013067104190508) (lf 6778691653) (lf 6778691653)) (node (lf 106994141370981130044981282) (lf 101162318291000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 11409063978) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3408175) (lf 945853783786160178) (lf 1597587)) (node (lf 22542605918217) (lf 927833887449874448) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 963886874261880904) (lf 5436465225) (lf 5436465225)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3539291) (lf 945866977925742660) (lf 1140973579)) (node (lf 1360112928808026126) (lf 7822257242551085383708) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 121510330785941) (lf 738671709124853780) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867109) (lf 101165002326036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237141) (lf 117660831105040) (lf 1237141) (lf 1237141)) (node (lf 138001394393267) (lf 7822347321140702724136) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321693) (lf 1098983323848310826) (lf 6510321693) (lf 6510321693)) (node (lf 8255266907) (lf 6936804524210208047140) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269911) (lf 963877534855512118) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1008901980485648430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 114355585286212) (lf 1876069) (lf 1876069)) (node (lf 1056889) (lf 101167015591986) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 8560136028093227171896) (lf 1006706695)) (node (lf 128104447402121) (lf 12214255632) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 8265096221399022469198) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 115457848393736) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 127550597431364) (lf 1225023080250851336)) (node (lf 11289920813158002606098) (lf 9150666010240467468316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 990896931314827284) (lf 14430036119) (lf 14430036119)) (node (lf 1117027414004498644) (lf 891794094777991188) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 11274616867) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 9298275998224501112872) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 14765514844) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366077) (lf 8117477209723059650596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1843361) (lf 113260637044808) (lf 1843361) (lf 1843361)) (node (lf 12101532530700077006856) (lf 131953878499386) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449944167) (lf 1044943972181205062) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 127555697705016) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3211591) (lf 8117504242315940200504) (lf 1122313)) (node (lf 58827831894059) (lf 136347495497744) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 105013293342740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 8560136001704948105224) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 3309941) (lf 8560226109981379395658) (lf 12013756563)) (node (lf 101717107957927) (lf 783718698971414568) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 936838888822538276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 7748569341049868779540) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025429) (lf 954870335063883822) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 138550008840236) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695248) (lf 936846585403932722) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153060609606975676) (lf 115459861659686) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125905424130181) (lf 1135020368882270286) (lf 125905424130181) (lf 125905424130181)) (node (lf 6241787979) (lf 138552290541646) (lf 6241787979) (lf 6241787979)) (node (lf 1908841) (lf 1044949469739343952) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 14764703812) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 134154378182736) (lf 1138821)) (node (lf 127005875314855) (lf 1117024662070427760) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300559) (lf 1116992771199664182) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117020816129425576) (lf 7305577260705321746440) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3293523) (lf 8560199080687033729084) (lf 11476885643)) (node (lf 59927477723179) (lf 783712101901647900) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 909801897895477256) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 990866692060708872) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3539327) (lf 990907373990936658) (lf 5838921751)) (node (lf 16711622839) (lf 837761894499958824) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 860288695306485802) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 97867541135396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687899719) (lf 9150666019036560490540) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876163) (lf 891816086688284732) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 115460130095146) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 891810590002561074) (lf 2483101701)) (node (lf 57727112241161) (lf 1134999473395925008) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 1117009263874179144) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389533805) (lf 6789149491433807593480) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 3318163) (lf 945870276460675140) (lf 3154239499)) (node (lf 131403384971431) (lf 1116978477548503068) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 9932890132) (lf 16443416725) (lf 16443416725)) (node (lf 13724918087124272316500) (lf 114359142055956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805747849) (lf 131952334995472) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109995) (lf 9298086847040151207976) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 1564740) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 8560136017098110894116) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 102266795671606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 127556167467076) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 115460666966066) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 909828284765208632) (lf 2617434119)) (node (lf 128105521160329) (lf 14227767312) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353743) (lf 8265105228598277226574) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 134149546344456) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3342697) (lf 8560226107782356140102) (lf 1204243)) (node (lf 133602945163411) (lf 6715389554328785485864) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101255893) (lf 105013293449236) (lf 15101255893) (lf 15101255893)) (node (lf 8121147507) (lf 990873288056537108) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107389979) (lf 954870334661230632) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 9150368781461153497132) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232520860) (lf 15570108511) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 8560226089090658467876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 352291) (lf 119859854393416) (lf 352291) (lf 352291)) (node (lf 7181393995) (lf 14227767368) (lf 7181393995) (lf 7181393995)) (node (lf 7986798631) (lf 936859779543466058) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 108864268189756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 990893080339775544) (lf 40134926016521)) (node (lf 102816082665643) (lf 1008922871206674448) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 666607518017028104) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731804368) (lf 990866690986770440) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 3408249) (lf 945866979670638666) (lf 1220629)) (node (lf 135802102669479) (lf 102265856147496) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 990882084351082532) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 9002947938064399990804) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958042) (lf 1116999921649516590) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 175930450870304) (lf 8264961094718503436332) (lf 175930450870304) (lf 175930450870304)) (node (lf 12987084341976450596896) (lf 1044940128856637490) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609204125884) (lf 134151559610406) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026913085091496068) (lf 1080980471888609364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628107) (lf 136353669906516) (lf 7315628107) (lf 7315628107)) (node (lf 66528037642281) (lf 1044950575089516626) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 111063962566726) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 134154512400466) (lf 1138823)) (node (lf 127005338427527) (lf 85766739034128) (lf 127005338427527) (lf 127005338427527)) (node (lf 113813078204559) (lf 954865381221662778) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976939) (lf 8559955857719852957704) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119749) (lf 3359063) (lf 990895279363031100) (lf 11611119749)) (node (lf 1351139265865949220) (lf 113260167282716) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 64327135043605) (lf 990896930509520904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1098953083654602760) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761431) (lf 1335312) (lf 1044956067077619804) (lf 1761431)) (node (lf 33539064487979) (lf 927833887450136616) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 891817740988891178) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 108862657576996) (lf 17249018089) (lf 17249018089))) (node (node (lf 221207) (lf 16644333688) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 11677532206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 990895278490615868) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 134151828045866) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 8117513246216660074546) (lf 4630814725)) (node (lf 57728185999369) (lf 927836086473162768) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 1080983764853276744) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389500973) (lf 8117333079141820743688) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706443) (lf 3473761) (lf 1098992666072973380) (lf 13892706443)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 105013293121556) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 9932996628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220745) (lf 878301993364799516) (lf 1220745) (lf 1220745)) (node (lf 9224227824150620029098) (lf 9298113868637915480104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 13288333382) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 990882084149559332) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830097) (lf 927848738104918074) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 131953610063926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 14966161476) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 134152364916786) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1044936275599589432) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 16107044880) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131956429430990) (lf 9298140914424935563348) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422740499) (lf 3408241) (lf 945864780647383110) (lf 3422740499)) (node (lf 1089971177395601554) (lf 7822194198753371848744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040023) (lf 12819136548) (lf 2040023) (lf 2040023)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698127515) (lf 837764099630121004) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 11543314476) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 16375513183) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 1098968476817391652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 16107044936) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 1044946171204460618) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 120958896275516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11342520455) (lf 3293515) (lf 891816085010546748) (lf 11342520455)) (node (lf 129205167038635) (lf 92369446043676) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 860280996443275272) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731804368) (lf 7674737322161552801800) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 9003002010946742485066) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 90167202013220) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 8560280123490093989908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 12483584058) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 981879282807144492) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 860290895269298232) (lf 17248821457) (lf 17248821457)) (node (lf 1007735) (lf 990883183661187110) (lf 1007735) (lf 1007735))) (node (node (lf 56628003282983) (lf 1008923977362178134) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315628101) (lf 138552827412566) (lf 7315628101) (lf 7315628101)) (node (lf 108807456308923179341512744) (lf 1098993770618060882) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 120959835799626) (lf 286725)) (node (lf 88859811120685952419553314) (lf 1080983770423492698) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 1098999268176199772) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033517067) (lf 3440975) (lf 1044938474622844988) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 8264898035527627112476) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 828737104602660872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 7674755336560062316552) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 3441021) (lf 9002956978249003581520) (lf 117108525670547)) (node (lf 3825655849) (lf 138549740404776) (lf 3825655849) (lf 3825655849)) (node (lf 8191345281055680184474) (lf 936839988334166054) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130805) (lf 91270471270436) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506840682645) (lf 13826023502) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 8265069181109560524844) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 990893079467360312) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 990883184735125542) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3391789) (lf 134155988795496) (lf 1335435)) (node (lf 8486322024707295297670) (lf 11274616848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 954876376337989704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 6936714436824497684488) (lf 16040943787) (lf 16040943787))) (node (node (lf 94568470102148) (lf 3391835) (lf 108858899480644) (lf 94568470102148)) (node (lf 103365704237220) (lf 131951865233436) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443416787) (lf 74774039224328) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 9002758786880050085908) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 13086818320) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446215706) (lf 1080956277062434856) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725987057749) (lf 1044940128319766570) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 7822257252446690033710) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990851) (lf 108858027065412) (lf 1990851) (lf 1990851)) (node (lf 1056893) (lf 8560199070791429079082) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1351813) (lf 3359035) (lf 7453331383668640809016) (lf 1351813)) (node (lf 128104447402149) (lf 1135001672419213328) (lf 128104447402149) (lf 128104447402149)) (node (lf 7584096337) (lf 1117024657037197384) (lf 7584096337) (lf 7584096337)) (node (lf 7449927759) (lf 108860778528776) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898505) (lf 3195235) (lf 1044956066809086020) (lf 44531361898505)) (node (lf 32439284424723) (lf 9298140883638609985564) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 936830092729516052) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 8117396136133673811988) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515657) (lf 1008913529384468508) (lf 1515657) (lf 1515657)) (node (lf 4094124077) (lf 9298167911833444024360) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218709) (lf 14966980688) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732084845) (lf 8560181053094384680996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 794657) (lf 1080966176089964602) (lf 794657) (lf 794657)) (node (lf 12101532530700077023300) (lf 116560715481146) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16443547813) (lf 945864779774967878) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 114361557975096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 7674755362948341383224) (lf 13355901063)) (node (lf 32438613270539) (lf 116553870278672) (lf 32438613270539) (lf 32438613270539)) (node (lf 63228026200147) (lf 9298167939321234718810) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323242088) (lf 846751501300236296) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3539313) (lf 9003056051943247773766) (lf 14161191059)) (node (lf 30239992635415) (lf 9150359772062875484200) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983060) (lf 891802892548751396) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130743) (lf 8117477200926966628372) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 14698373275) (lf 14698373275)) (node (lf 138551150084252) (lf 123156845821996) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827031) (lf 891817741525762098) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 11140628518) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348923200854310916) (lf 1080977171206242382) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 123159127523406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 945870277333106768) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 13556596804) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 120960238452816) (lf 155659)) (node (lf 96218610196615) (lf 1080987068958376032) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 138555109113976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621465828) (lf 134153237332076) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1663115) (lf 3195219) (lf 8560181066288524214332) (lf 1663115)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 891817738707189768) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332403) (lf 8117513223126915891208) (lf 8255332403) (lf 8255332403))) (node (node (lf 954848892909928580) (lf 3408255) (lf 9003056057440805912656) (lf 954848892909928580)) (node (lf 1405189058262908968) (lf 7896026211044618059816) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810525) (lf 91266713640998) (lf 1810525) (lf 1810525)) (node (lf 16712130745) (lf 93469494558756) (lf 16712130745) (lf 16712130745))) (node (node (lf 14832345237) (lf 14631067738) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 9150539918246993887276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 105015977476156) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 990889780730953778) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 954855485616750608) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223439) (lf 981901273039798344) (lf 6510223439) (lf 6510223439)) (node (lf 1126030764498567338) (lf 8560027915313891016712) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140973575) (lf 3178845) (lf 990902974870536260) (lf 1140973575)) (node (lf 1360147563759878158) (lf 954848888547246108) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 134704470319253) (lf 747678908379611156) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 103364025614356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376969) (lf 119859854393360) (lf 12416376969) (lf 12416376969)) (node (lf 103916399583387) (lf 8265069178910537269288) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 12819251250) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 7674674287159932289060) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 981891933365026870) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 1116988373153153070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 122609505796164) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 103366038880306) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 846777892263657528) (lf 1543577607)) (node (lf 101716168319113) (lf 12482723856) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750363153) (lf 8855392031758801862734) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 120955406614536) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225023081257508878) (lf 3211625) (lf 1099005860212703300) (lf 1225023081257508878)) (node (lf 11289920815357025861650) (lf 9298275991627431346204) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650839) (lf 990873288258060308) (lf 16577650839) (lf 16577650839)) (node (lf 1135041812513980628) (lf 909808493555908628) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 11275624488) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 14764728412) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329235005) (lf 8560199067492894195748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1335331) (lf 113262784528456) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 108864469827654) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 12348915768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3227975) (lf 8560226100085774745656) (lf 40133315338247)) (node (lf 90068884532267570048622626) (lf 138546787188752) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102157552558725185994768402) (lf 1564767) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991568) (lf 891787497708224520) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161240211) (lf 3342709) (lf 9002947967751213940810) (lf 14161240211)) (node (lf 101717107957911) (lf 8264925063722461151272) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 945860936114782244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 8117504222524730900500) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477269) (lf 963877534318641198) (lf 33537319477269) (lf 33537319477269)) (node (lf 175925887434784) (lf 819749695013699628) (lf 175925887434784) (lf 175925887434784)) (node (lf 12986944728738600452128) (lf 945860937054306354) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345000124) (lf 120957419880486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 774711505958748292) (lf 963886881576763476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315529803) (lf 119860995244116) (lf 7315529803) (lf 7315529803)) (node (lf 66527500755017) (lf 114356457824336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293461) (lf 15570108484) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 120960372670546) (lf 1204357)) (node (lf 127004935774343) (lf 1135043458626453624) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405666967751) (lf 8265069186607118663734) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621465768) (lf 7453151213295266594824) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 3342675) (lf 909830486070214716) (lf 13624369291)) (node (lf 59927477723173) (lf 100066027552796) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045637) (lf 936823495659749384) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 9003001974662858768392) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237139) (lf 1597475) (lf 9003002015344788996178) (lf 1237139)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 860290894329774122) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114409) (lf 101166076067876) (lf 16712114409) (lf 16712114409))) (node (node (lf 270363) (lf 16107462768) (lf 270363) (lf 270363)) (node (lf 47833655336967) (lf 9298239971626505338924) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876131) (lf 909830485197799484) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 120957688315946) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 8560199075189475590194) (lf 4630585349)) (node (lf 31338833158153) (lf 11543085072) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434569) (lf 1135023662652096584) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 7674593206973476683784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154239495) (lf 3375457) (lf 990906273405468740) (lf 3154239495)) (node (lf 131403384971407) (lf 1134992876326420508) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 860285395295158292) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 115458653700116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416458901) (lf 136352529055760) (lf 12416458901) (lf 12416458901)) (node (lf 138001260109979) (lf 8265096200508301541416) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 778308) (lf 8389369885) (lf 8389369885)) (node (lf 16980598971) (lf 891802890871013412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564823) (lf 1135014320695902262) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 12214403126) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 127550328922180) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 120958225186866) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 936849882932084792) (lf 4765048839)) (node (lf 828755251310133384) (lf 14362001424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429430990) (lf 8265105231896812109908) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 801715505026449416) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3244397) (lf 9002947965552190685254) (lf 1812111379)) (node (lf 133603213598867) (lf 6862963506918730334248) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761493) (lf 81371108990996) (lf 1761493) (lf 1761493)) (node (lf 8121147495) (lf 1044916484390289428) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 1116999921246863400) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227884572) (lf 9297942734051098345516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1135028616763703452) (lf 1564780) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 936838889694953508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 417827) (lf 123158389325896) (lf 417827) (lf 417827)) (node (lf 6107521035) (lf 14362001480) (lf 6107521035) (lf 6107521035)) (node (lf 6912794663) (lf 945866978798223434) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 111063291478076) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 9003002001051137835064) (lf 9740205152082650513412)) (node (lf 96218878664843) (lf 1135023662652096528) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410819158163) (lf 860277697908342792) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541480) (lf 1044909887320522760) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243008891726479364) (lf 3424633) (lf 9002956974950468698186) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 11274879016) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 1044940127917113380) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 8117513229723985657876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606868) (lf 1135014320159031342) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175930450837536) (lf 7822257251347178405932) (lf 175930450837536) (lf 175930450837536)) (node (lf 15101305041) (lf 1044932977064927282) (lf 15101305041) (lf 15101305041)) (node (lf 1056891) (lf 7674674288259443916838) (lf 1056891) (lf 1056891))) (node (node (lf 1026915284114751620) (lf 1117009268907638868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241787973) (lf 138552693194836) (lf 6241787973) (lf 6241787973)) (node (lf 62129453998121) (lf 1044950569250971730) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 114362497499206) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 127558113624156) (lf 1204359)) (node (lf 6715398561535624495238) (lf 954848888546885648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717199) (lf 1008908577555415098) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742795) (lf 666607518889443336) (lf 7315742795) (lf 7315742795))) (node (node (lf 94568470102148) (lf 3408215) (lf 909835981346619460) (lf 94568470102148)) (node (lf 103915460059301) (lf 116558702215196) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308438262509879364) (lf 990866691188293640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315731) (lf 90169885884436) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 1597456) (lf 9003056064037875679324) (lf 12282159251)) (node (lf 33539064422427) (lf 954855485617012776) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369947) (lf 909832139498405930) (lf 8389369947) (lf 8389369947)) (node (lf 141303956185273) (lf 111061680865316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 16643981379) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 116559910174766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1044940129527726140) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 7305739408983605051434) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122437) (lf 3211577) (lf 945853785531105330) (lf 1122437)) (node (lf 10920940896786378440740) (lf 954857684640038928) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 62127843434513) (lf 1117012562409111624) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630630956) (lf 97865662087176) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222791) (lf 3490145) (lf 990907372917112900) (lf 11745222791)) (node (lf 1071961176664260750) (lf 9150539909450900865052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672326) (lf 81370236354580) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028069) (lf 134150351650836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1515669) (lf 107212853280796) (lf 1515669) (lf 1515669)) (node (lf 9224227824150620029082) (lf 8265123222106065813544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 13557555274) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 1044925280483311652) (lf 16846250171) (lf 16846250171))) (node (node (lf 270365) (lf 963877535123947578) (lf 270365) (lf 270365)) (node (lf 57729796874309) (lf 136351656640566) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 134153237332036) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 103366441533496) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 101162318069816) (lf 13355786375)) (node (lf 1044936279962468488) (lf 16643981328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131956429430990) (lf 9298167936022699835476) (lf 131956429430990) (lf 131956429430990)) (node (lf 8855513644349823500462) (lf 828737102790721544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3441009) (lf 8560280150977884684358) (lf 5570453523)) (node (lf 1089973376418857106) (lf 7895981175048344272936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950549) (lf 828752497765449764) (lf 16711950549) (lf 16711950549)) (node (lf 7986667575) (lf 8117459186528457113620) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 94568939323436) (lf 12550627475) (lf 12550627475)) (node (lf 139100905906333) (lf 113261241024556) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 860288695843356722) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 93469628776486) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 963883583041880142) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 16643981384) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257831) (lf 111063493083210) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 127555966140476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11342520453) (lf 3342667) (lf 909830483788464188) (lf 11342520453)) (node (lf 129204227498123) (lf 6715371533333206204444) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929206034056162730178) (lf 12818907144) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663492304) (lf 8117459179931387346952) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 1044946171472969802) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 119858042454056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1098983323445657636) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 990873289130475540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230805) (lf 13087752250) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 1008900880974020652) (lf 614467) (lf 614467)) (node (lf 15101206689) (lf 101161445654584) (lf 15101206689) (lf 15101206689)) (node (lf 1007727) (lf 1098969576328691750) (lf 1007727) (lf 1007727))) (node (node (lf 30239321546759) (lf 1080981571400237142) (lf 30239321546759) (lf 30239321546759)) (node (lf 12249124504285802479684) (lf 123159932829786) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 108807751456828358694338600) (lf 1044956072647655516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 13288439878) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p36905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c17d52398ab61eac2b886f9246f22ec47bc8f911ed48d62ef8610a22f3c048658493222d48ce3c3878f0ed53e161bd803b01fa479c1c744838d46120a7bfc7b70ed93a9e7538f8509263dfa918cff31d7e124c80e448381e2120a917c55b0f6615c48ce8374a45b0e1431685aa867f0da419f522b834a06b40a44823909e208a914cc23244f07240d68194a44b039c24252238aca159c23f52218bce178c3ce521f84ea0cf2166c1d70599308e0e48148957f2afc1a48c22a43b0e1c0738482a4371cdc19f51978f6e465a90cc3870905485e2e780530bfe485603b88d30fb322d43ec521382360c02908c3830bba0eb2204d0a92166102485e520f83b6177c110520d81620ac2345c5d50d160ba42c6820b0f9e232a1a0c3690681482e1b487370681482631680990515481e2a5846085830db416041f783b2171c0fb52058b6617fa901c2bd2403196c32b85aaa3b7302c60091db181d47fe1e185b3071d47f60ec824305fe089a8fdcf67046a3fba8fcc3690d2a1a6419e51f783aa021c13951f583b20a948f64867916a219a8f9c0db007212548ae91f18fda03f23f7c8b50fdd47be02381eea3db011c0fb51eb8ed247a625886caa3cf21a43f8c84f0fe13a3e7478e97092239d28f2c5990b361d0a8f1c5910b261d0a8a0c5e92281478622981c523bf02c43e851dd8c8a02c415751db8f461ca431a851f0eae19ac481890511b9476632286370cd5475e3d38372a3ab156c3d784530ae5474e04d82bb00c200ba8e8c5b7006a46128e7c2a51fa5473641987e6a39746bc3da879c8e1b1c3438f879ca393021c138483391fa20ca8e3c1d9009207d27a1cf430b7e16ec8684f439e8216dc7a151c59e3608b47b351c38faa21828e0c5c5015146fe1769140a37b00bc8a482d505fd46ee2e282a12373011c05451b7811e0f8a8dac15d02b20f8a415c90d105546ce74f822d1d4146c645c87f5920a1fd28d7c7330e6216aa0f9cf211ed608b472540a983b207ca052c0a5002a02a2111c1db044546b604783e4a283076c8a051aba0260fcc8014e8d8c520f941f080270e7216aa743ce711d1a0fcc74351a98e6a15143b851a78c8a19b28d2c64503f60ac2212c569018610928d1c08f07cd46862a2835f0ee5467e2ad81c7233615cc8cec859117f230445f519b838e0dda8ccc3690e7e465e326879ca32b15941b487410f39464e35180f105b9464634985ab0dc61b328c7c49d01b203fa8c6c5b503c9462e2eb80570741462640287d591fe1f528c3c6530cf546160e89183852e079a8c0c05300ed45fe0e8880303c945f639b879ca2f7064c05351798f6e1daa8bbc7c510bd45d63a5849b0d6d45ce04f817b030a06ea8b8c32f0375235e47888d6a2df062404f516d8e9a1ada8b5c6f1024e0bfa8b4c135025206ea8b2c49501b603fa8aec5bf03cd454e1c0868501b611ca89dc0ff0fdb2024388c8d90fd91c1638287110f3944ae328867a9e27194c16041f18b8a07c269cc08d013d2cd6307886d8e161c743ce481d870a207233fc5df04960bcc03282248cf319e43c4867e903b18b404c83e481c31cfc19e40c781c603840dd4007800e00dc7f84071906623f447440078162031c0398071016602ac003915c884b1974212481186da0afa3e3c5690cba10a23bac2951e250aee0bd8185013606ec07082ba8ee71dcc3c287748577076c050802f02f60614895400983be44ea003c2bb006e00cc75881d9006e00c48b2828f054234d469c8f8d22a620743e3881110da001c0048f67166a3f940bd818501360e0c03481bb01c200ba8b2c037006202a4051818f011e456e7f683f51fcd45662b48424902b451c0dd47cf8f9e2052438c8b510e10aee01b80330576456475842bb806e0a848ad81f90575456601b80310152028c0c7808f22aa17148ac887787ea431a435c8fd10ed1f163e2886a800f001c00085d10411206e47e881a90f3457c43c5153800e000c3108270966b00dc0198031000e000c7f48eb11ece454c14782a505423fc47c6862104e2206c40e87c50f8e23a443680091fca2cd48b28ff3014200c4012808f021e3f9c25b916787ea3fb28b2cff10b5e0a947e981d90e9a028401281f50486043c7e084890dee1ae259ac5e900d23f4c7f88d3503b207ac2e382231fe60afc3a687890f22105c3b68b34912704740dd48458f9e21123e4c7c911250026004800122c7173c1cf51618bfe233e3e388cea2b700dc8ad81d900623fbc7b3824703e9457e3e3886ca2bb00dc01a8f1a8f9b1f3441042bb9a6a0aec5ce487d86da0aea3e6c7cd10f9456e2e28fee901f23f440751598b8a42c28abc835103f23c440f515583b207da8a9c0310151454607384a9021d453e069914d917a1f8647187e0a2970484092802ea293048c08f802ea28f046408b802ea28b1cd40ae8508a28702c406844038c7a100a8a0c069044944fe22387af0aba02c40e285730fa322f43e887e1019d1b4607282dc8d971b442c986caa27b076c1598284a277039434c82dca27305640ae83e68f171e343c5817f030e06ea0f1c1d103c544de0ed859b05a6089a89ac78d0f0a056c19f51339fc219947ef5131a26229cc620844914d529ce2208445085a29ca898c443088e10c4614512f8f1a1e2c896c061225701940dd5129808a043a893c295052e3c3a892c1c706e5) (ReplayFast.packedGroup 6 0xa744148856a56f103c95ac39309b62fea959c7b306e94a3e554928f180e14b4554928f180e07041a28bdf08824ac63d98375233a15ca957c8b90fea05d2956c0b308194aae2e18614a553238433652a7811e029a952c175236215ca947caa9251e4a76270929ca51f073494c8b05068a297c0de87f70b062f7c270842b00ea2fd494787df0fea22041c481750802052c0a783cf18024a8e39a850aa52f190c1c9840e8fef06f429e8c01029e05d43fb87e1252d4a860cf8174a53f216c473529d8a662fd294dc04324bd49562709254a5330d145828a5f181e1e9c0e1837510b21f8c94bcbdf00ea111406943cb87260f2a94ac38907a23f9a949c19f064d4a4692d8080a51f10ac069528d917e2392945c8850fb94a263298810a50f197440852858bba1852941ce451caa12747085281854a47ba90fc0d1243e19b23e4c7c910c949fe39484eca4fb23ac45c527ba29a034293cc2351e4d49de4758756a4eb216445f8f7aa4e7219c3ff482390462002938c04924bf17140fa514f838a11248a78572a4b7016402d81baa4ab14c45fa525180221ffa0d1c1a31191490e067866b243f1f9447352178b7a496a909c6510cf9480e02181eea3ff1e942978570a3fb124475851f38ca60af28ecc0f10d460b7a8e9c04523a547262de917ea37b0db49285173808a45ca8cbd1fd0445463e1b591bca27f144c89f42bf83b60afa0ccc6d9033146361b592128d17074c345517586da480a8b7c3bd242d458e0ed9254a2bb1e8c8ec4e8d8b6e45d248ac5bf22d9244e1b4925e92231574921490f806e47fa486c733232d24161b6921e920707448f948ff8c46472247ec37d22c523e601c915c91e307448c648e3807e45ba460c3851d1922d601d918e915700fc04042cb83ae0b2a0f0c1d103c109be0ea826e84e70754139427183aa09c21edc37f07b521760e191428ae7156c2b9439b86fa0e6a1d0c37d0741082e0e9820a840f074c103420983a608220f2c1d103c9079e0e881e6859f075c1674471870211c21cec37d07390e7e1be839e87470df41d1446d870211b223ac38108e911be1c0846e89df1574277440d8ac210323fdc85d0ff5216e42e885a8fcb21743f241a39182068a3fcc8c10ff1220e460888291172304445484f918222aa3f1c8c10fc52036427880c8fb7213c3ed4839909e20e2008c8b5002122c645a88b0912b22d444a48e191c62382444c8e3111120be471882e9053238c414489b91f2226a450c8f9114121d647c887491d7241448148a7920a229a44cc905113122064828880909324144244827920a209a463c90d118d1f2e48687ca914b2434452489d921a2272442c90d1109211e486884691b32364475484d91b22132420c8d9108121ee478887a907f23fc41f48c591fa23123e1c8fd0f85223647e888c8f0724443c1490b922a1e0a465c90f0f0523264898782918f242c3c1458d918e1632462c8c50b192006465858c8fff23242c641a38ffe068a3fec7fd03451fee40081a28f971fec0d140118f9600423e1c7c30021460e0e885b7230513b62ae84ec897f157c25f44c18abe1302261c55f0985102e2b0840a881f15842074473870211ca2b8c55b0ae115b62ad856c8adf156c2b74f7b838e3dea920c369248148b60ee922ca4370da490d5225870e48928dfc5e9237d47b60ec91eca3df07648f751d5838a47528cdc7b3233547de31191f6a36b0e148da51b7870a46da8d1c385234507c60ec81f0a35b0e148d6518b86fa462a789c36d1e2503861b480e0a28b15148a242bd86da0af2161c36d058507d60ec81f483df07640f744298ad210a2142c1dd05090a260ee8288850f077414345058aca14121f4c38507d10f8e1c283e287c30e141f046d183be1b42211c569084510862b48420884f15a421342fd86d60bf2180c36b06010c0e1b5830288ff0e1c23f434386d20d0a19ec36906790cee1b4833a844b076c112422183b60882113c1db044d0a2e0ee828aa27b024489e42d983be0b6216ec1df05b9121e1c3848689030e1c240421f83b6087a1d7c383075d134e2b384d285f70dac17d42ff86d60bfa170c1df05c10b6e0ef82da85bf077c16f428d83ba0a321d6c38307590ea61c183a887570e0c1d543e5870a0f921f3c38507cd12161c384848a1b159428645098aca1422283c5650a0d142e2b2850aa2730e1489c45838ac6160a1d8c3830761493618a924ca4470e1c911520983ba48228e3c5c7238d464e0ef9192a2d70dac8b5467f83b619fa937c5c30d9149b606c82cd239a03fa15fc21f044a178c15f526b80760e3a934c0ff24cf479c1c752658b361b2240bc8f9102d20ee47c883aa4c701840dd52618ca619da92fc2750675497610f82210026163c0fa525b8d6a49661c7886711d93a9e06c8f849d473a8c75352578fde23b292ac061249e088a929c5e70bbe1c92928c79d057206ea1d8c0690bd20ec2927c0bf017600ba1c7c37b071d49361b586e702360bfa7bdc55b0f6615c2752c7350a8a1dba241c38709053a8e7518ea5093a3dea751c49509223a8a925c3510a5248ba924c58f0151491e24a90bea48b127424a90c083331eac2af924308ca2294453890d120a22dc44f857103321302917c1c7245d490e0aa872f08ca13b2920c737067915d62ad8574a47f177c30a523d8c9e19342d5523b86d6)) (q (ReplayFast.packedGroup 6 0x4ba45d0835116d609d497181af24154c660a6834902e94bee1aa87a706e94a2e97d93171742001c0de835106920d545b58bcf181e09d490581af25c6190432e8beb01664b8494580cea5f71ec40de92e9033e4bea98bc0070f6206f432292ef26260d441a483550fba1f843f18b6b179e303c415885711ca1cdc3dc91dd241a0ddc33687710eda098c119854723f20a9c58281eb0d994abe1a792aea62b2aa4603852d14be06f423087b30ae622f43f093131742194c0de87b30ae622f43f0931317424ac40678351069202ac5b592e3179d4c4e05880cea61301240a452f38a5e1e942b952ed84ea1e143c48341035e4b8a96dc27525c649de3c88340a4ab1efc2c14893838e1ecc2ba48838ace224a003ca5f25b6001a14ec7a72599001e52f800724ee0d1414e87bf0396070c441858325ba143c29f81910a9247ac6078c0117ea1e9c394925516d618f4966c3750eae23ac42952558e521e9c0e19277068a0d645e781551d6a0dd480a849510b2213c27648838386001c93b845517d602cc44192550ef61e9c60780cf0fba221420692bb879e0f44600873525a949561a2800708aa2fac4cfc0b31337070c9744883800e11545f58bdf038649dc1a2850f0a9614fc2a48c0f18022fd43d3837507120f4442c888308010a7614e8c068cdf0424081802e853b0d1495d400798164a4c0038a5e815f22842614007981649dc3378229068a267c4cd925506ba0d7c5e78b6b0f62070c31c92bf26124ba442c885110a6215c5d080ab033e02bc05680b30fc6211c41388e117d6034c14d829d0cd619a432e800704c623c43bf82c310060c9410687c3058e2efa92ad2cd18160d1460787a30c6a070c95f885310ae23ac470866b0efe49543ab52cd981649dc1a28c070f5e4bb4979835d06be2dac0e392bf2562215c28788e10c72144c3358c010c82190c322873502ba4b3428552f3981e301c60583450a56071c9798a5ea5c31cdc970531190fa0b0432b828aa4ef49dc05252e1881a0f3c1e88c010a7a4b82987c19f25d14c360f2930b901a21a2984c0b104ca033c8ee92c390561f7293bd27714bd4a760da8148a4ef49dc96187b725ae4a72983c4e10d994a9639783d109dd4a7696192770f6e4a94603930715520d6c5e7814d037e0d1406787df0fea4a72983c0b301622fac5d08455230d4a96224927706b62f3c554852d25494c1613c862ea54b1ecc9528aa8a6074524180530190b21fe40ba52ff8172103a952c14d037e0d1495252c398162aa493b835b179e05341a292c325f62aa297ec1cd0b054bee96488590ff206fc94ed29d02e94b0e6058aa914be301c22992c2a4ef49dc1b352f98e821432976c44d17bd49de9768c0b1552303c93b8c070a5e1e940e0834514be0d94224857325de22e445e88c317421fd43f0885b0ca605d40bc91d725c6067c07a8305035206d4065806d02914bde1c992f58dbe045426152af829a14bc0e092aea5db2aa4607927725da301a979c45325614bc608d82fea5db14bc3d281c1068a111c31a8573117222f447588e10eae1dfc33552ad8c864ab296cc0b3081e0ef4336527786ce49dc3df8aa9181e4b64337834506ca1e9c0df8a5f25da4bbe05892e8a5db2e8432992e30352194c97180bb036a09d432982bd24c2092c126814925d7011405052e986ea4b9e94c80cea5cb1cec0af82d706854b8e13a8810a4ef302c60786350f462aa429b92d9068a4b2497188530efe49da971d2c9253e19aa970c1670a154b6e2228bdea5b34a4c96c8c0a97f7055439783268cdf2fec3378c07068a4ae63d981c7258d4a3e0aa84ee97f719bc60388dd8892297a3fbc05d044519be46e8b05068a1efc94792db0cde2fec52f92dd155207342c1850f0fed2fee3df856308aa297c5ef8beb00ea070c05980d10fba1f84415888510ae0dbc1ba830704561dec5df920d081a103c1b58ba107a20e4c3298c0117f61cd4378879c8cdf23743df8c0f257219bc0e581930b0519be60787a725b60d1455481bf06ea21643f18bdf037e2c143378a5ea5bf177c11152b9a5b62374582834508aa297c5ef8beb00ea02cc3d381c325714b760e5854b0b054b6e46e92d98f7e4b5e2158bdf085a44ac5f552d582ba142a969c07501a14b462f483aea59f1ca427752cda4122fac5d080c310214a4e2218bdea2bb190c5f548db8e564574322826511b620ac4239293055d469e0b387410a1523766058b05068a2f7c22185f711ba469c554835f16d618e433488e710b64afc0e18a5ea34f2c146058bdf0bee110c1a287b12592214442b884711c219a48d3866d0c722e843bf86410c862dac5f5835b01862f3c0a68327257b098c408466f80ea034a334c66f0ef619a246ecb0518162f7c2fb8443181e1e8c31a866f11ca22fc46e8c0723b714ac2b648dd97be2c1460584430bee303c31a87a30cde237447588e710b64b34554834524aa1d5c3bf92bd23b54b36605834525914b2e0e08572a59306fc95f52c7a5664b1642c88bf0ae94b0e1a292c1838214b495852bf8f620dd295ec53f20414ae61ba80d125331f8c42c528f868a4a649478b0506be2dac95c8c0725772f7c0e387b306ea216445f84410ae94ae62a581cb0b0610ac95c8c0b08aa2f7c52f8beb00ea070c05980d30fba1f84442885706ea1dec95b52b98c721ec452f81c306ea) (q (ReplayFast.packedGroup 6 0x982175c6db05d54de62f98b4ca6ef049c26953758db21bf2075c0ef01d606ea9b9c52b0a5a144c56353718a5614b42928ac0a59b1e9c394851f25994dbe1b4815b03754db629f8582a6d7056c1a053698f0a19ea945d13725152fd6144865517e94d9e32e80c3084d2fee1a3826517f520a6193882906e94ace13283470e5e055495983271053212442948258c8a0d1c132829b104a20a44158857055e066c95f5365811a0a225efc35d17bd4d8e0e392b2a51f1cbc9475361885e11242208a64a6bf056c90d52db8d321b3230cc72f25b5185e30b858f0c314bce0de84490fa24bca95dc15b25751fd63d781c50fe94d7605f821905814d6e082810d005d487e90f80cea6b300fc04f5347a68e058416c535780a2082a9aac10b03294d4e22d93298cba4ca29a8c8dd08b54d3e43e81b506054d1e8c9934705b54d36315828aa69711847ec53498e521d5a564c52b0a6e2b229a3c6a10a114d1608f82faa687222445e534185f61bac16f533f81ca0b6293ec57124fa1d5299ec48709714cee92782c0a6730e1c1c28506a653030c16052db84ca477496d8326a62f056c0ca4887884a482446e40af815e221a974c7850f12142c0d79158a5c31e1c3c49286a5b7212441652d7808a027a958c2771021302e10682bd10fa1e546055287841a0b04605c1b50601301e13a88dd81864a1a003cbeb1816237460387bf25ae001a46ec8dd000d4a4e3c98770a487072c92a50bb8e7e09f41a04c0f86d24ca2600c04124b600ba5fac62d22b12fae9498006979f071c9584ba1a3563fa25b5c5910b421b32554c1ef237200542c8828894bf09ec97449a19de6444424e90ba933b229c45c4913909e13ba3efd30106e910163fc8858857702cc06740078576001c2028b6b1fb20d441a983471552303c5e7815b241602343ef8289266a0aec2028b6b181618e48094815a6160e3a3fac6430166490a3efc59123da152680982971e41101652f87f50576001c4d0899d1fb2027440a8c0703964b74607834b179e10145d0891325b614fc0618c0117d646dc98b440585764b7460787a70396001c7ec81c326261f7c44092e118161efc2c1850f031e152475a8bf50d9640543a6849d08094b8631a92e0902b026c04e81c30576205499bd013201e0ff47f452dd8f724b7299ac7b7230d1fd655482bb000e3f641aa8349181e2f3c3fa8ba104ea482c0d7816702c6204460086570cba0fa45f5931787a2400a3faca5f1552001c15d8fd906aa303c0e193130fc222f499a8c070f724c5c605867b0ca21fd299ac7b30a5a15ca98ec79125c54c1e08e84d2a5d30b4401752bd8b8a185295dc27524154ad60ab8159005d4a2e17b82dca43f1f843fe515d8bee01d490f4bdf82b6482a5dfc157020e0652201c7870f1e1dc217cc10303290aee52f81c325160be415d8b6b177e11545ef8beb0166033c3ee87df110a22042018d51181e4aec95a840a9aa31e9c1a9899a8807143c29f854b1802303c1e88402977f0aec5b5800705f24a2c0e5856314be070c4d0899d18164c743d8836d22ba18e46a88bbf181e4af41a38bcf02b6482c0ca81bb011a01148a352bd83860dd497488530166209c5f5829b0cba4af295bc7b9266d45766058b6b000e152c6078639177f0d4c7f042bb800e0be494581cb14be070c4d0899d05761efc22a8bdf17d602cc04e80cf0fba22145df915d1742194c4898bcf252a303c33b87710ee6170c98352958f4e0d2c974491382b6244c96d819501ca493a8aec64b256d2efe5f58bdf0a7e152460091b7252a2fd215dc2f92516072c2b18a5f0386302c98e915d181e1ee42a58a5f22ba303c0e180070ee246a43c887331802468c15d80ab0186033c5f587dd0c860f44582c88508190aee04d809d06da001c4d0899d05820aec0ca8157005e083c10c8069160a2efc18c8429060e2fac1e88fc4a2bb1ec40e180070c6a354496d8bcf06963f826a8c0ab0186457492142f9a516001c60384611aa22dac17c9335181e1edc99c85132352300299cc7b7000e3f741a38bcf266f1cdc3b853358a560d4c7ee42f994be2dac00387b30386143c0c18573256222f41a383530fc22f3c60780cf26260da439b921b0f6e482c05580b3174202347898beb0ca6028c2b4879d002e0be434e82dc9aa3301c003928b08c21ecc52f81c31342027404d8815266a35346a88573233e22f418287e1019e034c98980ab00da2e8478982bb24514cd6003852b0a26303c60087b7235120563d989a1133a143c0c1818b0ae622f43f080cf262602ac0598ba117d60db42b48814a667091c91f5331848e471a997c6e90f394cb61e8932b8c961032994c73b067e4c9e34e879ca64b192c157532380924552990c8cf10094c7e89c8428a5b7056c96d531d94be2e840588c0b0f624c745b580cf25c24bbc3ee82951056477298ecc0b000e2e8423087b12516191452f80b1019e4b843ee87e10fc620ac42b88e523ba48341bb866d04c608cc1538b0503d618d460787b90a961dcc3b893078e624c1a98dc62b05194c6639f8340a62b1cd429e8770a5c302c43229242a5174c545548a5f2516302c22a87f597d6297c0598007155206f406787dd0fbe1f8444287f510ae4b845e7834926320dd43bd840d07ea3f82970c1bd000e02cc06787e110ae4bec60787dd110a4b843bd86410c96) (ReplayFast.packedGroup 6 0x338465083b700a600dc1b5836d0152163c6ef8220815350346e58ce119420edc02980370152377e11480769b8b338405482431b8a45526e7c1b70356063c0a44dc5836e06ac98440a986d60db410f80130151349e6da8dc51a4e50346e58ce119420edc1528d9f286e32646ba4dc5a846376c1f98e0899ff0da41b5836d050e501c1424cf799ee36d42dc8e0899ef16bc2d98db899c309149d9439f873e33dc2da85b319c133de6da85c119ed0e7e1cf8d0099f715dc22e4c19860e3062679c4f108fd33be06c80fc9953127475343d3807a0f4c0f24c8599521bdc6424cab8dee001a652c039046e4e5264cc369063a2f0a649c5a10d911aae34b80e7095e48621cfc39f1a6918c699085fa873f3264355942f19fe18c467d803d073e32949d982490452362c0f286f707a7201446793d0873f00f41da85cf0d0e075c1bd80530476509ca1687c5118a0e3c1cf84970922101c1e98e031bf2377c27894088c6333fc66e868706d20dac1b68631045208ec10f82212766324c00e85990c420a3463e46ab993250346558dcb19ee38246ba803d27ea1aac6fa82290d0a12440f2880b1012219c46c838f122a0edc1fe83f31b3e32846ff8ddb007e023c672c193014132ae1bd940d195633946b38dcf03a200f49fa86ab1b8a08a4342849103ca200c405880910ce236448786b719e618cc4624cab876a34bc9fa86ab045232ac67d8df9007a124466dc81503c932ae355822927ea0ed42e7837b06d20dac1b6863119de1a1424891c9044e16642cd82e1004a03941468cab19b600ec0ea862124e60e3a8e4c3b506f60da41b5836d0096007400f805d05c231dc2d0890f051a217c66d81d528351aae1b4836b06da087c110801f282918c601e81d1076a173c1bd81e52392202c4028867119e0e3c9e885fd0d5618c44624c99993234bca1bc36906d60db4a1ac2db05b2166c00f82269b7f0da41b58dbf27ca358aa19c28d054d326664c942999fe36d26f5c08d0519374e0c982a699ff38243cd878d0cee0ff41fc8dff1bd633a62bb8460993333a466e8d35281a0dac1b6803d193232947078dcf276601741da8229044e163c2cd88f11016201443388cf071e4f442448c9d8dea1b3264cc3f31a7e508c64c86211a2132661f98d3f19261a04348836b06da33fc114821f04424ecc00e859919320f9c27883fd193933fea11803d281a0dac1b68cff191e31f464c83b50526078c4058867071e0ff42449433193933fe1b5836d00ba089c2cc8d4907fa4ffc6a64c9387e600f41bd8cf303ae1634400915f101a324c11488f0992750341b5836d043e08849d9804b003a16646478c9307ca0ed420388fc99e750341b5836d0b96173c113805d191d33a60eb940d06d20dac1b68dd3045208ec10f822119c2339467f8cfb009600742cc859b0b960dec1e1828d19b618841f98ce907ca101c47e915f19e616326e9d40d1ba650a4a17d40d1a7550a6a148ce119f60fcc67485cf06fa075ca118cdb0c4250bc3ff868119e71a44677836b06da0ff467984ab286713c4047848507ce007ca18c599044d50be01b83bd283f014ca0f542d806a0ef4a15c053284950a601a83bd00a650444785427806a0ef402987d300ed508e1b4836d27bd374e1b4836d1b7e374c67f8e0f007a0f0ca118d2d07e637949efc08f27bd509643487db00ed508e0298293284350440f1541f8fb201daa0dc5cf06fa506aa0ed3c31d19506e3e288c511fa188c310840707ca377aa0cc7ef01fd45fe3e1917ea82f16641f254158b360b82a09c0db0d0a11c2a08d18900ed503e44a880a802300444054a73a6c229cc614843314d150361b5836d281717a40348226a7ab00e49ea540986d60db41f083e3280f166400e8226a80b0074050540388222072a00c5cf07354ffe27891a2a7fb13149fdc05f075d4fe68f881e6a7ef1a5c36353f586d20dac9f9c0f10d460b829f8c8d70c7d4fbe001800504e6455c16753c186d20db49eb430b8d0e03649e0830b27db03f49f5d2570d694fa60c9876aa7cf06dc0d58148a7cb1a6416d53e395560d245e853e1811e02829efc62d05194f762e186cca7b7063c89453d995320d2c55553d7811a0a125f5c5f317d54f5607e87ed11e14f4e1de85cf0743014c1d053c781b64f1a9e2c03927894f461da85cf24094f3e262921ca79b13149e5c5dd075d4f2634880df08e14f1e01c85bf278b47c40f253c391b220229e0c2cd106e1fbc07e53bf86d20dac16d82d90b264ef600b81f4a7770c1c57d53b98d2e48929dbc043276b171c0fa53b386d60db402e821ea763191433553af8e56231a9d6c34b17854eae3d8899a9217216c485530ba616078a9d4c59b075a11ea9d3c1dd03b60af223dc47b09a54e963dd860d0ced4c9e3509326a74715dc22c52b1805e493c95853a1807207829cfc1bd02e94e7635e86c524014e6e40882c104f208442d553998db21be2995c0b92655228e3c387950ced227605988a3113a222445b840f0ef64e229cbc035046e16fc9cac077231207929c9c1670e82142293ec7a524f94a6694c8376a72305343958324a4170d6c905538f8dde0c0a9c6c7b3271144be3c4912f05814e2e0e2843d05754e260e2844f0ae94e1e2978174a70b3ff41db8feea70708dc79353818b820e3a9bfce411f9a08ec78b537d8a46147462f537b808e)))) (q (q (ReplayFast.packedGroup 6 0x122c6688cd9174a33225b9c1ff04ce09a46598493093a2dcc7038dff1be22e962e186970e2e1b325b9c49d1ad6356a134c0a9045e17441348b53199a2dcc6b58cd896e7170401e837b0152074c343849103ca332440188c50c36188c9ff8cc296a70ff466a426989321274134426b837e1f7a134cd5b1ad63532133c2011962126424e8d251ad634b20ffc1ff1a22080615193c083ff34bc13581ff1b26356a0ffc0d90b8200f41bd80a903a60da41b68687059223e40f2828f16e607fc10081fb174e099c1349250859303648f8426b8b8200f41bd82c9174a09aa163c5c1007a02a4117930d182109ae5b980a906d20db45bb8b53058e09ac1014c118b820dec4878cf718e52e961498cd48407170401e837b03a607ec101917e96e70da41b5836d18222e941328b729b27364c6ab42c9851e0b226afc0df1abd37962e0803d03cd364e14985c1007a0dec6b58d750593079c16488029aeb0ff46b84d6b86d2064c3b483649abf1a442394c83990634ca164c0a903a60da41b5836d17722f1c5cf82c91b25320e66e86b1190634d2694c2e5061d348600782ce9a2b079c147829127823442641c3691906345465b8bc7063a383268ac5c1007a0da45e383470692079c40587ef0201320e2e0803d01520dac6908cb70926127424c8d6f1af61a5c6948d5f1a2a1c6c14883190d9a079c0a382290b86202c6418d750fb201441e180769a5332dc24e8d7b093235c42e0803d015208ac0f28807100a235c4678d29052235ac3a28d699af2188431f83f91ad1360e02880769ad702a436586f50e2e35d46bc85d10bf619946b4c66119d235aa694cd13284635e41f98d689a43170401e80a906d20dac7048e0d01b2124c24e84991a2a0b941158bb503ca0d2468ec80b0fde03da68acd1507e6383c6c58df91a521a5c38d91c91a39345668a94231a3a37946c185910b42347e38d86cc9a2b34b46908d151a4a347c34b93ff0e3647262c886cca2db1c6c3654e0d9962508c66183f319a9382618e836907122f0a6fec85b11f537161678801907220026cfc7ad06ed366e3f880fc9afb16442d086c69a930da41b58bb506922a5a69dc1c325291f3e3e788689a2f17749fe4c898b120b32358cd3b0d6233724d2c03b01fd1ac68b68d5b06d20dac16d859323ea37148b68d5706d60da416d85a106da0b64012828d191232cc34080d51b364fd43c9878d0eda1ac468c8d211bfa345a358c6210d621d3469946b18152074c1b5836d17462f044d282050612231447486b099133714659836906d60b6416d85930b420db4012828d0d0203549df8d5722da366c9fa8d3523ea352424e837b0152074c3c9878d0eda37f46be8d17049e09443108c891b3e243c2e892729bfb127401d83690e9a37d45e888ed069250626efc2a1278136fe1e18f849b37366c2de85b71b71366e1b4836b1bbe16e49f28e0e9a770b1469d85c10b7e36fa69dcdc51a6a32cc69d86f51c1a4fd424e803d0152074c6cd828f1c1223e26cdc0a51a9205ac34293eb22c934ee9fa8d3b092612748b68dfc9a7700f46cd8d3b03ca202c3f791c902d60402924c01d014547261b4836b19420b6269dcd3b0151366e706836906d6366c34082daa38708b40f24d9b86d60c6401e93f506d208a40f291c31012236435b87451bf224547468d9b1be2064c1b251c39c0607928b6c36906d64f92706c36906d64f946ad4e099a92380e24a80db23e137d624a868522d9377e1628dbe9b8b0da41b5933e9b27081413688c49acf079469dc22b1a6134761b4836d1bd5340637b86b499ef00f4054822f11e2202446c86b50dee051c65d4ce182d6328600b802501413266208845a991f0ef48c04c8b85263442642c31d27dd31f62e785fc98ef1a5c90c40a99a020dac1b680a9241e091c1268d3518fa00f401b8c7698fb0dac1b6920f048e33742e0836b06da177c113804b241e08a4126940d03ca202c3ec8d3b18fe0edc03b48718e2e183a1cfd18123860e3a054cd01073e02a465082431a61208e253921883db21c43ff41ab8c46208c8fb40a983b60dac1b6925d281a33840548c8b191e07b4a1b81ab19060a941508c7d193232220d5c1ed286e503467080a91916323c0d58d67054a0a8468e8c991b2506aea1b8d2f191600dc67b940d19c202a4647822903da07ac64282a5054206ac6e24dcf8d9a1bd49024dc5a2de1bdc6d18c991a5906ae01b940d191e08a46e2838f091206ac6e5c6f522dd06ae18281b70f261e340d5836b06da1b3436581490b361dc4113818f2809371601b942a9b6b1bdc8b74da5a83e234a645c1ed01523384a068da519160ef4a1b8d63054a0a846c78c991a3132860ed836b06da4972642c36b06da004c0f4821e83db02a467b8d35281a338464781ed1942090c642803704520dac1b680770096089c2c791ec99430dac1b6821f00263282642cc851a4f171c8f64c8599c21e343cb8725190a001a650c36b06da49241104c8f876a0f0c64741ed99c207b401b8c7e83db1f6c434838f1b8a122467081b703560dac1b6858f0b8e0884113824303da007c0a4810f036e06ac0a4818f19420ff46a64ca19c1e125c70140a999ee3384a06836b06da36d46e58ca1006e0edc69380a90fb63714434858f0b8e0e3c1108e0d092e1274248824303da37fc6688df51b9e4542054d40d1b96) (q (ReplayFast.packedGroup 6 0x145ca1553098b6a4c229e7c03903c94ee62d994149a2b0da468a537d8a2e4df2897c0bf225d4cb605c932ca54b0554952531383864c4a94bc437252d4e46126944c9cfb048c73e4c11846a3042689c11b1a2511ee374847a869f0d3c9c8536d89524f3a95dc35b25754bee0e5936ca38306fc97d490f86f6243a47fc1d511fd23e60e888f8a24b1ecc892514580864702257c4af277115962b29144a8af077c0ee945586c60d9c0ad8342a8371254a0d5453807e028aa28c4f107cd513e0248191021d031e063810ea89b170c38b923ea89717642ed879c9a5308ac694544984ae171412f54478a7e490aa22c08d288702244085441804a005c0c580a0a383094c8e053a982ba14229c1c7950f221a9491e510f8b3a165430750d580ce0eaa85cc01f02424ea2850c5e107593a0603181ba94f31104222844314f139f610983009cef08f49c14c17982e10e46094e71892e127477e4e6f9cde39c486a83bd1d0139c67378e7d1ce20ee473b4e6f9cde43548508e809cdf39f473750a1a1aa0f148504e819d0242e286ac3c121a9435e86b83b50766443a86bd0e7077e435aa1fc0d9227543561e183b721a93a061e283bb214939f67408e8b076a39f2740c3bf07663a0294dc253253550f60d981b128774c9c16f507fa0fe0ff41f99092a0ff42141fa907ea87318b404c854507cd4b6632180b310b2215c3f1888b11c24b6406854378caa16aa8eac0b108a61f448ea519f8f66467aa17c09709f20f9a9a4c08d0515244e3c487910ed5242628f872926924b344848197122550ae0a7942aa85b24444ce856ea85707040ba54278f564dd2a0dc03922f9506634382cca82b0ed49355409831a023415192d6a80f1a64364513b807244ec0f253f981b64f12696cd2d15794fd62e3824303e94fbe02e824501014eee9dd8bb8a7d710c459753d18b2607d29e1c04703e9347e2e38d1ea77f00cc8c053b386ba1dba9cac0e5021d329611d85b527aa003465253778ac615a422c53259a3a079a987c03f011a028235ac4950d692cc65a1843516614c3612293b6a61308ec0f252d1a7860792954c7d50fd14a5601c80fca51b09841124cdb807a336a93ac18d225149763ed8872a4af01449ca525185da0b6a911c18d06cd31a62898c689ac7129c6b151f18b6a078a235c1c70f6649d41bb439988d60e643e151eb8b660f0c11d85fea39b1a648e4c0e505bd45fe0219154a2fb1a146c991649c1f48dc3804df982d637e2706c2a51a4d38260c9876c9c0f166c16e4e038b42121a6ffc69905bd37e63a285549be3007404f4db991ee1c026d1c32906c1366e07e8d93a4ae1ada6c7c0b9264935ee02481f69af315942b491b69aeb0d7c3b84d718f62190c0e1843f1adf359c1bb4d6ba51a19b26b4c7b106e1359e95488569ac71a5c9114d6181ce12026a4c05f07551f7e29b844b037a1e8c1aa930f0fbd34b65608515157534963a081670681346603492d09a2b1edc8be4d1386220c0267bc0d90d0e03f48e682ce904703ac411420980ae0822677c6130c2a19443864cd98bbe31c266ac895106d33463ca8674999b1cd42824cc98512330e2cc8222997b18b41f34cbb828a04cc0dd4cb78a9e05742ac4cb18a9e1564645c15d0a19320e17182dc98e7003403b4c7185da0892636c7370ed930462e8935696a7173c1de85fe8e930bb416e47478c6a30ca2eacd9b112d174e3789376858f16442c78411075a09a600e83e4840709ec0b1833a8403037c167826903cd07fe01280a6816b337435881ff18e6080405a8d330406170401e84891a2a202c3f78cef1965080e2e0803d196e358468a880b0fde1d1c0b88748816b170401e80b51ac2345440587ef1ac232dc24480fd020232dc06d8d6f02e232f205ac5c1007a1224054836906da0b1c66c8da318e2036468a880b0fde219c07f838f02d605c40b7816d1a92381c173834917360d541018bd1016a151c3fd8bcb118611042b742c7996634cc06c86870b8200f468a88031016202441987ef11b20b3c45a834f0d6d080663981ff19ba1ac416385d3068a00f424483690402175440587ef16a6143c0c9836106ca0a3c3a28547182231b41648cd498db02a41fc8c6d05ca0b2465d4c6d86d62f3c5dd4c118b82175440388d71ad2344a5a9c79306d21e345a9876b06ca05ac66180fe8ba7174c6b58b528ba717542e98d7907fa1d262588d708e8f122407f80db094e35ba2eac5c1007a359c05445d381b200f460842c799ba31cc0ff86b104020c142e0803d06f6122405481d31906322c65b8c6d1962335466c82930c421a1c0f382c71006202446288d90baa174c35b86b50e8e1d24479c8c711e61c02645cc83040212246648d570402170401e82c91916079a664c03d0152074c6898d791af60a4c47c8e031ade0ff465ec4a51ae1320e6b585c1007a32f440587ef16a6320c661c0d91aea35e25a9cb53199932f61b4836b03ce0794147822906c61b0418c4c83891203f2639c1ff091233743588d63197a00e406c8c73040234646418db905264fe2639ccbd0072363c6398d15190716ec6dc4c739ac632f406c8039182312248f841ff83fe34d25d3c02501452dce2df868703ca0b34134c833100507fe6418cdd0d6207fa133c71b23d507fe0ff8267196e126424e8d711ad635ea133c1ff04ce09a45b98499092e) (ReplayFast.packedGroup 6 0xdda3ccc79b0f32559e0758480904b18e441255658be619b277bcef709223b52ab1c7b106ed558606c8b728cd71ec433551fda3fa3ada962c3b9077e3f928cdd2c523354b1e3d992c6aabf46749b146678f62199caaed29f257d53ae92094eb2435556e36c84be8d4b039c352551d82c25472aacc1e900fe0982aabc42b0cf155561af91a8a46f1eac91b9426aaa7189420983e0aaa31e6c3cc8627051a548c04881baaa9f15043b5554d8d5e149c93e46ff9bfa1bfa02bc0570415552e29f92d4a08f410c82783f3208d552601f80a0aa8f14dc290853318b9232e28c88caa6eb37f49ba5545a17a15dc8655543a22215dc89054c3838a530aaa0c69909621b32a9fc7910f120a943b6553d91d61d4aa55d4ab005d546e130825900fa089a931c79b0f32546c9318226a4f749ec2b94e0f8f56383aa9dc0f1090954e629e876aaa6f001c1848a4caa6b541c2694db98db60c246dc54a980ae52a2a99c1c50db61eac227946caa6329841aa8a1aaa5f0e94035552d838e15d2a95c019004e0282a02c013280954a665082deaa2354442178441139d549e1da8c7ca9571e6c3cc80e9295535d63c887890a9635d2a92c24f048a0c02124c2ff04920c0aa91c0952a3131a66348ac918d531a65648c68aa431b343b5551daa3a1432a8fc69905b936e63d68db8aa3b142c23b8558aa370194a814ac58a5a144c56255198c4e0a32a70c5c329c1545e2f083a8a31f39f48c7551583d61722a89c6af219554464f2842d13ad419e3628912880b0fcc8334173880a05ca549ca9306aa2e8aa81c79b0f221e643c49502aa1f18941f2550da196447c1da90e2aa17437c1db90c6aa131e6c3cc94fb811602240dd4a2d889210bc516432f8f361e6415a82b7065d45c63cd879929f604548b8550780c60eb2a58c6d9072652c42615505812a06eaa81d221044d54060bd80a6a9ff0b7c18154fd835e0d0a8d8c6af153d236e29791b111b553ee3138286a623007405f9310a8e7194ca394d39808e34e2a7cc2b50685383ea6186d91c1d4d3e0ee81db03be4d3a97fc43507264bfc2ba54b78bb2184a97fd34325fd02be05c8435015d435e86b94b6a9ef17b47a654f5838a10f42ba54f3837e0d548eb8dfd29bd45fe12c917f04bd197e2cd85a10cbd232e2b092a50e5e232aa78cb5f07a22d92a77ca8f06922d6aa76c2ff05fa048c11154eb82c60a22a74c11d09cd539ea70825ea9cb076c0ef82fca9c7189c9b248cb914e232aa70c5d90c1d50de32c9436a9bf1e8435786fca9bb006c01480a6a9b7083c03554d98e5e05541a583269e8f077c1c386a30b5513b6397815509d92b967a383b71e7d1de621c80b3015d1c0e2f985f915c91bfe38187790dfd535e3b486caa9ab0c4411351db8f4a476aa69c34b0e561d563578754a89f046c978814901ca12cca2754d1818a06eaa62c6512989533e26b8afca99b0d743b6411581220a22057c115015d23d63d088f4a9971abc57d40af87261b7c05754ad894a14325c3d4ad088210b45c35063a0de418c1da9056a1af435c86783b9215152b65bf842f16f123d635794ad11ea4dd2a56c7a10d5e52b2a64c54525a9531e3288458a98b116433c54c38f5615d2a60c025003e03125bed32d16f9049e0938302a97f14342528558a97b04542604e9b9d364c428d8d1b10ae1103e3d58b48815f02bc20754bb8a5e0d5489254b9828e1c927a6c3091e9952de86b90bca96b142c2828161243152ce1c986d9098523d647588f4a96306842074f3787860ef479b432f865e06eaa57c333037552b6298875aa95703b40dd54a98bae0e8aa53c16702be1212a51d4a304b552960938300a947051c12c54a1807a07925f4ca5d08722fa2a4ec44f0f565272872ce99219a0edc872549f86ba1dc29f8d3f1100d52760e2927b0ae908262eb8208a9370b7419f54998326244aa45c0ed291552160df835523ad05e6391948482ef05dc0cb8178a92f00e40f15495875a02fc43e5493a8f201a432e90a0a9230194112548f811e028a7a8c1670685312631e8c489e733ce47a88f4107e23d62a3cc06904452cc65988b269d3702eca3c432f835e0cbc43e4e859d0a3a6c1da8e7aa91b019c26683aea9170cac16f54899dae39c47824df1802637c2a43c4e508ad1f3e3e793b8a90b1c6c2e454838c6a2e12a40c08b0302029aa3fc4d507510cbe1978095262151f6197828aa8f71eaca364db986e636e442a5479811a21f2a3ac1c728e951de1de83c3214d44967bd919d224951d63d992c5224951ce32e845ca8e3064c052546f81d6121aa36ce0f0ae951ae1068d12a8d3104c40e4f4d8db61c0279ccf4d1e7a0fd479c4f4d87e60ff47a6546780be484291bd2370ae923ce36d88f2a8cb1c8c30b4ae795ca2b9c2f98ad8a8c7514c12d546181d20b72a2fc34126d6058c053545d96da0d2c5ad545b811a028aa2cc4132359513602f83aca87b01240f7542d81b2506296cc2b5050d474e0ab80f2a2fb076c8e94dbf88a24b62484c7a71211358e24a917c84031a4410048238b6636fa1bfcd63104506ae1bf81aaa5634e9c958539ba4024e6a9b4c79126d1463e2d3918e9a0316c468053d58a2250b244ec43911394e1e11e93d487a716cc1e9528b80ca4a2a3fac43f0fe9236e0e09386869b0d3446d52ef83864bbaa15c0ed287947560e291d4a82b))) (q (ReplayFast.packedGroup 6 0xe72b0dc691059958663a685b70c7d585e02193eeac2b1aec35f9436a25b0dac373879ca1431ec48504cbd813232f2715c0691c553cde30386010b5538be3df86510b0606a42134ba7802e2e9a00cc019004e028a714d12d044d2b967148f3715c938ae2f483ac9c5338bc71483b51c554d36198934cac0f194c78996070579584e2cc85910c29584699382daac1f2f845ea960d8d5e001ab05c2a301491a6e34f869b0f395826374879d0d3e134ab03c0bb0515581690885dd2a0e01a4789560384a207c2b00c5df04494a163919284abff1a54349879cabfb1b2426f86ceabf7092c91f537583861eb49ba8376abf3171c36755f78e6e0d0aafad1a30e7e18b41a055f383860d4c1ba52d3838610e496955f183860d1c1ba46e18dc61b842d555ef8ca64e9294cc1c3253157b618a918ca5334a6406855eb88aa57a632887bf0cf945763d7915cabcf0f7c21455e58f6a1daa37cc7a908a6457445d88bd11ee238437c95e38f0219b28aec1c508a615d203dc7b70cf501e603d800100f1364e2de88b50d0e364a850c64501624572117c22f214208e41198f06ab5756ac58f55e18752545caefc5e50f395776a25860eaa4316442d09520abb735ec3b555d9876e3fcaaebcd1905821974a8b55d58212040c1b6924f0376056433755218e665482ae9d3a7005e493c02e82c0aba317cc58155cf83b60b0a5f4cbe92b9e294421b8a52ab9f114421f8bd297d32fa45ee55cd838619aaa6dc07d29b5572e0e183749b7f070c3d88dbf06e955963d49564a963190c3d485f30cda237c47288a12961572694c80cea8f3046c0a44ef1a8f23bc2ae3c0391a3a0792ae2c1c30dfd4306863848f218152c644594b0ab871a5c23f55c19fd2403c24c8eb4ab7f166c30755bd9392177430755bb96c20d1c5e34f059e0a433a4b0cb5d06a62f824afc95f12c200baadcc59b2a0d566eacd8fed2046127475c55b789323faaadac08100b2017c21355b3887e4eaa117cfcd045e3c5a3bcc6430ef156c61d7806322b156be02f8080ab5b3fb41e18e4eab572cec2f98b38ab5340647f784931d75569e7f6901709263ae2ad2c62907c1568e2a68772ab431e443c28676a6571e443c295990ced4afe6f582a6a3371eb4424c1c7233520b63038601235d20a608d8302832f0d1c13287b10c8a065c157819b033e20a20cbc82d105621244288327032e4afa6c7cd8f2656222c41855998c0618248d753f98c1a1eec33e41018b82124c9fc40fb8202001407d41e18bba184a008c01103c153261259464a05b036c06c902ca94b176443854799da20ed476e5063893a20521dcd063077241741d99064a83716fca0d4df58b6e37d2945c0e925154ace0e392b2833314440cc4f5b8b823d6a96cc62725b142e637490b8a61300d498454598e6a53229afc6f1294937162f4947888f71894a2c4121824211ea677c35d26bd0e661be839883af075c6e245698ad233ba8aec45122b9524e7e68fc1076a3f0a850cf7104563c9a60ad599061a3052620c5e3292530561838c14987b105c8504ab38bea17e46208c3d0a2e2aca117c22f1ec541561f7905487db0fdc1f68fe6ab3f27fc503846513e9567631283e0ab0b2c9c2238b24a7d7017c85052599e4220547f4511b80ba5632782d11b09263c12918c5bd0076127492c86b8a3fb56148fe923096632cc422393eaab37566c75f84971d61566e24d84991fe52c361848b0c98370c1c1868c1a8443178c110559996520c2458555979c823f3411a8f62ab2b48bc5925593a04a5646729823b1e5119ae33592be96232c441848b44a1cf3f347e083c31c813cc61e183b721cd31862fc85f718c119ae94f866a9e1b07740ec82a6902b37942e0803d10293b167618ec909223b12784c2371c6538e606d84931f0938962df90289c433c2471a8e2f1c4208cc7124e359c6a08e41158e389c6b38d47324f099e1208f411882371e193c267bc8f09046a3cc27bcc23b045a3de27adc5b90b663d6aac7c5b50b761704866558d8bc6088a7a5cf5707e63d2aac5d029093a3af271ac22f1c6941ceac5849d092641caac5d061092a4162ac1c6870d6d49e693c8e512b06388a93cd58b24f23c1aac5c23b045a3dc2ac4ce510472388aac2d5852461561e7598eb907e23ac2ac2c495093a3faaac1c23b045e38caac0c6850d6d55fe729957d9c460a4c71d49c993923fa4abe8e4493932724abe83b31c8d27264e48e4aaafb0eec1e08fe4aaf7404c1498f92aad317d437f5385a70a392c80883c31fd14e169c283bf078a39129c2ce5107823fba983d3071ca2391c1da8e44a60f4e141de83c31fc93dde98384e69e170d24ab44e379eee3c2c71b8e2c9e1708c411b8f0a9eef3ddc797822d1cc538de1158e36aaf3415c73183c320dd52ae0ef94aa9ed3014c0288f68aa771a8ca9d53c7892a4f1aabbc0391c2555d62dd81e4aae716e47a14f8180a601447c049c9876e3fda4d4c9c9138a26a4ab8c309233d55be7e08fc3076e3902a73cff11ffe0edc7295127a24e539aab6cf271f320a4c812556b87de0fe47f352c59f1a0a4c78d4f8f9e3a0a4c7c74ffdaad64b147f783b31ff955ae7f48ff7076a4042893d1271f360a4479454e79f163f841498f18a5935124a734d678f62359c9645569829a09aaa74d4e902910ee683183bf0772414a37fc7ad0dfe) (q (ReplayFast.packedGroup 6 0x3f141f98fcea2af1a448ab57078f6219b2b82c6430c8a2794b708972ae0708b471f41b383661e72b80c97b0ba62632b7fc5c1294147de37382fca2af037c18e82cf22ae47dab7ec15b067511d62af855d08e94f8e37a8d28a7b34f649f148db8f4a236ab7dc5c103c55be6b70897480af175c02b4a038f1e1db24e7c1c3274a0ddc4dbc309000d25de2f6867687730ee42b596e108b125ae1068c0b247609d416f43b9838a1ecc2248575117a1f8445d88f710ea0ee403696f727160e0c4e489ce87732174b7b83b9266a25ac05980d087735bdc1c1838712ee27b44ed865327f2285c1dc85ed1e9a0f2c4db85d314050ee632993f9142e276c1c18e6f0cfa051c3c3946b07720c244db564d870a0e1cb2656f787060e14b6d494787060e1432884550841145e4a3851712955bd629e96e6ade7169c01682dd19dd5bc62fa8006addf117c7e356ed85ea08924dcc385070e26e497c89d4add705ac2aa50df9366174c4fe49219242174c49650db8f5615b2852c383070e437c852848b21b55ba6b748a110f5e2852b74c7a90f56283a28bc517142524f649e85d31285145e28b8a0aadcf0e141c38ccc928f251c291852f1409251e4a3851512895b96014801b02d60282b71c53f26715b8632e96e0913b0e4c44e92f6adc30e0c1c280c308515b7e3b887910ced43661c390d9217e125476a50d987060e1c88983b521b2124c76f5113a226124c77e4fab87060e1432884289eb30e1c2328389217d1dd67d587751eb13eae14882971f555b762928519140957c63d9938d233a57c2b6dc65108415b663c78f76aceb262484f90a78052006c05050a388ca42fa84fd3392cea0e0c1c296d707125b644f090a309b627ec1c9909f07ea429a851c38321460e4c26d89faadb30e241c283870a3242fc857846507a2136c4ef56d7870a0e1c4e789d50a320f44878846509b6274a99cc15d26715b56298851914155b4e1c190c71cea5b461de90a28f8f030c3e356cf8b1e166c3009676ad9b1b9c17e925329d95b2e34f847ead9307249b756c7acce20429ecc35527b155361a5954cad8b29e4ac256c3808656bab60c79d09fa5afe34d8484ad7b017c45556bba9762a02378c5e50de24fea85bc531071242dab5cc52b0a4a2cf2b5bc3890791534632893eaa95f53eca68530b8b824c2a17bc2f7295d5ad628b9124ad674ca4a8796b29927164464956b3903a0af2ac7c69709093cfeac78f5b1e8216bc79f56b18d761afc2d5530b807a4c2ab57cc0508922972985d30b071d5ab6994881cad571da4afc56a9849e4edab53c3f92d4d59ae274966aad4f0fbc85856a58dce0c0ab51c4f10aa909e62d08278ad4310cc5975343811a0a9a94bc2a126c933463c38cd09a430c74690827299b7170466d515d81664a5c9a1915cad3f1edc93053b188964ec2a48c11b292159be343966ea4cf499c07d41278de2049ab4ec4f12a755a6e39f834284f309e48ba4cc387ce5a5c66144f78c5213dc1f35699882238aab4bccbd11ba0f8ab4ac093082a0f8ab49c59b0b26183ab48c4631eed5a3e112920f00c22042b46c4110759587e2788484abdb083416055e38e2e47f2997c6e72bd94a9e27186cea54b19441d284269bbf16442d086ce895f13c425748a99bbe02d2444c2a5254d159e2b3932e881b166c2c9861483370f443978155254a2674454819b111210329f6c68501b64fb2069cf891f5a0c747df40418082587a066c0cd0336034a44cc7a910aa215c47b88e12bc61c02251c5710946226445c568b8f4e053c291826aab6702ccad956898a260f444cec573133a13ba8b3c3f322cd54162c7859b0d9d0a1614280912a095a1e115822d1c813c267848f629ad719143d7915d08a635aa839c4f308fd3b168398ec4a997532c5835685aa76174a120c5f50481586e06f961a8c0b181430585aaad071e3c19f56818f1e134ab3fc5b90b6616f4891490987a22422b3ec5990b221842b3dc5990b22183aae7c1dd2b9d59e61b687bf0ca61e72b3bd23d0ced59d622a9242a8cf1044a3352ab8e2e4aaab39c11b06d61e741818337285559c618381fb1ec559be2e882e5046617fc466880f1066082c00682cca5a316fc9689580acdb036c24a966b8d0a11cab34c81b04e1599e6e280c31c5559968ae919d2ac5072e0ae81cb0a7e0652453c51b1221227e453889eacc70db432d879cacab17741d4416582ca5952b15c03f2c5559863dd87b70d8d597e2e1860e8f7b1ef43dc86caa7431084b29915885934e8401c82c8a9e70c24a79565b82ce4be4241965aacbb059cb2dc741067d59666fd84931b7537f62ee93fa8df737f437d56578b861b1a3a3c747186d59560b0802eaca706bc20e850caca310842118795036a134ab27c1af0a19593639a850ca5f3059c97c564b8e721cf42d556498ca245623e4c5bd0f91591e2ad8c308dd3176c37485aaac8b111453a56439ab20fe469b5641898a129427894510b4211fa043c5610aba021c31183daac7f13146eb563da3a23642b1dc23903c958e60b580a4ac6f127407d5635827a334a256c4ad24491f26248838f0f9258ce2ae855f0d0a11b2b18c03f27c158be022818f014158b609e8cbeac57023c0175629827a3302b13c089011e4562a00c5610abe5002b12c239279d588e3e496218aba157c06d846eac3f039c017561d80a6) (ReplayFast.packedGroup 6 0xe1487e90cb21c60f441ea838d071207b41cd494587060e1c2e987e506e61abc3d085a70b2a06ac0cc86c7131a229c4c8493f8f422404a6948a78a621cac1c2838708ca229c86290f7114a0fcc4808752924f1cac0e3954c915b143c99c96d48fcb06644d3472f8a6e14cc4fc419ba0fe425c84483f121390666014819900360e1c2b280a083335b940cd81ab033214644c441998332102e0d5898883331cbc0cd8199127e1f940cc854b033622b448884db0816274a3f2c54b0fca10ac26d840b2dae5b844b49313124d102e1b981ab070e0e2420590bf08ca277c4a3959f221e17cc863493f8e5e066c0cc838709b6250c2328577217e1e0e1c4893e8e5f1cbc0cc419b8332066c397d2dd214d066e0cd81990aee1cbc50381ab13e20dcc1c2910f13aa0e242f9887721611cbe50381ab13e20dcc88789d5071217cc866419b833206ac0cd92dd128a05344f883730a661eb41a4826a833727c4014801b0aee427c05041998332066c50281ab13e21edc2928f7b117623dc1b98a050f5606ac1c183871eee139c3ca85d30cee53dc4d7419b8332066c289872f0aba1edc1b981ab07060e1c2738f770ba61b4c3c1897a833706640cd893308b25b844b981ab0386066c21583730f5a0e0c1c384e70ba626cc1848377119321643f1931283370dcc3d696f713ca066c325933512e51e0e3d58f7b117622dc47b88c71e9a19044bb46a988ca52f20ccc37303560e0c1c2838712a6252435489f5141e281c0cc89ff08c25942354c95312925b84b74837312ae157439786a921be5c14499878308962384ab289d68d531cbc2ae96e12dd20dcc1c183850a26111c2b688bf0d522324320846108411aa636c86db12ce44fc3544957835627c45028971125e14948ea4953add206ac4a9819b13e228144978525085e15b445e87e12715232e1c183870db21b6c4fd419b9196144c217819a91970dcc0d590df119627ca4a9c77f0c86283c50381c7085e0554b44494986e606ac4ee89e513d227840cc84470a2255c44904937adb2254a48fc6cd1efd0dce49b8373123e25d21b9c373142211240d589f70a4a07148ef856e923f24dc4a48a1506e6284422481ab13ee14940e2856f1186216c45e87e12dc2247c4f54953870a0e1c2868cb70a0925261b98a11089206ac4fb8525038a15bc45e87e123aa25d4b70938b13d5247e49b80b306e628443d981ab07060e1c4ec84e71eee4b4c2e9879512ae273c4da459d893a063c772437386e6251c4f581ab13ee16744ec90a72dc628242bb840a8b3b16741b9894713d624dc219802900360e1485583d11412245eb7180a08b3b06ac48b89f686e700a400d83730b3a1a2450b4917871227622cec5a70b2a06ac3a286c713ee285431a859d06e600a400d89370142112c0c789a08b3b0dcc014801b0b3a1a2696e80a08b3b06ac2d385950d8e28540d589f7070e285c2988635222a4324248912086e706ac4fb85a70b2a2764887859d0d8e285c1b98a092dc6252429a857707060e1ca8690d9027a3a3cb6983c3076e42922ced6f506e62822205c3850a320f441c490ae877339d473f83b51d250dce4ec81ab13ee0e1c28c838909b615dc8518a0083570dcc0d584e11422276420585950b3a1ecca9688bd0fc224dc34487b70772255c30a807524c221744ba468986e624dc2708a1113b2102c3d9952d117a1f840e384d7140228548ae89ab019d0ee61b989370356138450889d908161ecca9688bd0fc21d141dc931312e90dce26b83731319191e44693c88a8316cc9dc85cf24e50dce1b984e113290dce4c284410c8e06ac2a0892f0f56144c2b688c310b61a240e383728e030c14a134689835600a400d86888c8f06ac014801b0c8e1a262a680a08c8f1eac4c293891186216c0e281ab06e7169c01680230052006c05080a30392042c1b9835f060a100c91381952452056c04082df061209244bd43738f5648dc3538773068a0dca226c435089a27a22bac54d097115062a096e68a2f3e2478b82931f9d06ae0d589a68817113c49b41ab8a2e169c01680070f42135c270898d132a261438089652dc2261c0e384350aea22ec45092f712f606ac182830d12d6254a0d5d6e1130e0e4c0e387a1086a15d445b888511762284a5981a108164bdc4bd94f50abe57cc46386472ab6230c42d88f7122e0a3c1c191d7246e51b4344834b0d5a17e44bf81ab12a609d41888f9e8e032614270899529ea1e841c1891f297624ecb8081470882476c45d88f70e0217b4983491f89ae26342af898509c22654af994f50f420e0c1c283052e0224ec29781c125fe15c44c388b7118e1904214891f01564bcab80c4d7131a157c4c295f307060e140e4810b2e16264422091db116e22f444288c70fc24cb432089870852247c0da814900da2172af9c385070e1cac394897f25f22642a7ac383070e1b6436d97008a2f145c1a9895a8a2f138428b970b132a24ec297922e8a2f169c2ca86c9070e53d42878517021612e2a7ad22f132946763d295f3233a53d297fc64b25fd0f2e21a83caae17150c99c56f98052006c05150df87060e1c36c86db21bd26ae49b89eb01625be2490c383070e26ac2e989de8d530e0c1c389208d131a2435486fc92cf0e0c1c389670ba625ba49ec383070e1b6436d893c93f727ec2e989aeaa7b54f445c57099f82))))) (q (q (q (ReplayFast.packedGroup 6 0x714b32444d877a414a057c64b015d10d6292919e870f1ecc4244385866a0b7a1c1c2a326990c7e73083b51cc900b61db83c320c900a636f86a88037006c2728995130a0e0c01689c90052006c042c4e508c100b601696e10052006c2718387027a02142f6871723fa27d44958d6b12d902164c2801b09ca0e0c7fe802908c100b63d980290036139426e898507061134a9688bd11c200b44ff89df0c8619b42f6845f1ff900b600d84e3130a0e0c1c3802d13ba02144e48ffd027a578a042c029290e006a016c9850052113400d84e507060e4c22b8ff68053006c27184e5070e13744c2838300525bdc4e48ffd027a1c5c8fe89f313ba27bc1c984351fed00a6215801b09c613944c2838308b25b847d580ab035e16543d9952d117a1f84014892b12da21740368075260e18344aa40298856006c27284592dc23eac05581af0b2a1ecca9688bd0fc2101c26e8029125a4c4c4b740298f6654b445e87e1116e071c963855b2df20a3c4c280290b460e0c1c2838707123f947f38feb097a11943e580851f1a0a3418d92f9005a4c4c4b84085810a188c18f82730f9a0f6a2cac01b09c613941c384dd130a0e144fe89f312660e247f58465140a4be4b2689c51a76284a2b8cff9076e3faa1e9cf2107a63fa2205d6871e11102641f8804871b557c9c643798f221dba1b9d14d10b906ae373830083331e942b8402d870a0e1c49792f91245008e260819d24fd006e0cc8385070e0de4011842b2dee006c27492f9137a10b44dc401b88160de401185a70b2a06ac20486c7071a006c21596f706e60e141c385570d121b542ce802d21ed16761c283870922167236ac38521661abc4f6842d13b51a2620481ab08160de401185a70b2a1b1c21596f706e60fac1f787e50d5e434200dc42b0052006c92180a08813008c215802900361a241c6c02306f210acb7b95108047102c0d584090daa10241c6840b03320dcc0d585a70b2a0e141c380230d8e229c2a7855925f2272c35790f7216600b6249818f1dd5008e1c6840b0356169c0168595070a0e1c36688a7004642b4859849527b63b3a011c5950b4e06ac36683790332008c480897e8047102c1c685950b4e06ac36688a70e5e0e24011472f851e0e141c3890721ee12743978ee4920f0a3c1c2849109261cbc77548a7870a0e1c85790f1092243f2011c02d004600a400d895e8e5f063ca6e4409871a102c0d585a70b2a1cbc45386cd0811229e1c28387114e15dc857849121e1229e1c28387215612448754409870a43bc2bb90fc871b00a400d8409122e10243978379128e102c1b981ab0b4e16541c686c70fca1abcaa183f32a891f9650583d113d90e360cc83790812251c1c689c107a226f2397c3790356143cb3a4409881606ac20486d58a1e5b74b7386d488131cbc3f283870aca1cd4a6e85950b4e06ac1bc828f0812247a3f2c3870e5e06ac1c189368e5f102c0cc83730356169c2ca872f114e26e43f283890d8e153ca898a0a914f0de420581990356169c2ca88a7138a275c1c489070e6e246c2a8835d123d246e4eb83830052006c1c38f5913fa174cb7980a0920f102c1b981ab0b4e1654363854f2a26284a453c3790e5e3eac0d780ab070606641b981ab0052006c1c387ab0ada22f43f08f7709ce1e3c2e996f90142229c49188cb838a033a453c5a7005a0d64a4d47e586f23eac0d783832dc206ac2d3802d0052168c1c388a711961cdc480828906861f9416e49018e6e0d6c7bf48cb870606640d5838712011cbe3978986915b1b6c18486fc8f071edc39b94cc8e5f0f444c8437986f2266236ac72f0a6222b44a54379881606640d585a70b2a0de436a87832dce270428c86cd11951b561bc840b03320dcc0d585a70b2a1b1c36a89ca8f070de4287819903560e0c1c387832dea2714223890193521f962e984e68f071e0c287840b033206ac1c1838713821f94232854b137e27142e9844713510de60d58595070a0e1c97c83791202241c3f292db19dd241e1bc8387081647f40d5802d27b524061bc8387070a4be420581ab0b4e16543638557031e47f21bcc387070a4be420581ab0b4e16541bc86c72daa232a1bcc40b0356169c2ca86cd0e6e0e1c1c292f911965b743dc83790edd232e1c39023202e12447f648a78356169c2ca86cc8fcb0e142a887e51fce40241fc857723551f963f28ff107d615dc80947e5870a55ac1f985771fd11e0e1c283871fd61d4e80283f320351b5e8109167200d1b563578635205110260cc897f06b6256a1c6c73706f21ee40d585a70b2a1b343b6437986b60d74a6e41ed861a55a20a7c14f0a420d441354199881606643f28373124e26520ccc37303325b943f2838d12765b8c2d3859503561b1c3a985310d5e1e843958383070a0e1c36c86d50dae1b6c46589ad123605540f683790aee1024b2889208ea714c435787a129a6241c47b94df061226bc26d88a713590e363f2853106e61abcb7285a70b2a06ac0cc86c7128a0e3499c878321950e361c6894507060e1c2e987e50a620dcc35787a10e565b942d385950356066436387532dc6250c2af893f118e19041c183850aee10844a0878308111d4e1c183870ba606ac273438d928a1f941b996e5127a5b8c49390de86f30e141bc92cf114a15dc48090ef07f21d4a1bcc3f307d6550a0f6c3790706) (ReplayFast.packedGroup 6 0x4ee30c89a30e56008449f834503b207747878327045608b40a88f891c76269c09d8f9d120e3aa206ec1db03be25e4093898b0abe20ac4d18919034602c42d48597039e07747af8f61241a09b419086490f96044406e89bb000e1b247ba868728321ab440040278c9624ec4c789b11271008648e89250032260c4d1893f0042009c2d2859f02961ec43d687b3132e001c4c98651126211541b0842d0c960f9a0a5c1a3016224fc1a281df03ba572c42c88510ff220ac132893906c2266c32595f70856263c0a581a5282a09ac4c9850f0f72160a132c1a3016224fc1a2835d04ca47744cb8931132611244cd4983924a268c49f835f2a55249648e894f124a11144c14925803227346b6865127f2001c3d089249adb35b42258996939b0064215891d1ada115449f8345139a264a6b6c9970e8a35b26c2c7bf0ca2115433d4d45838636e24e6c4491a8924a63d186352761186630c952a924b068c49f834525dd10b621084d9075d006600c842d086611144e6442d9252006421689249adf02c49d54d6d8346191449f8345134618d4ae64d458a562f3a00cd52b0032247449f835f1346068c49f83451a771e9c977447d8e7211f49d44d1d80ce3a02683c7af259533b60b387412726120c19f4ce5813218b41444b058f0a1e443548674923f056c48f477b8166070c4cd83d1019e1dec58287dc998f0d1c95c4c9787ce18a43b84c85860a4492600c0c1005d0ba62a182e89387027404d89c28003000400680fc94bf00f411b94112dfd285e06d8472942b167c2ef85dd00d600ba509c7350ed928460459500941f282c33b4a0d8e52145446388b70331282e3ca87890e49227e2d5890d0c1d00460e880108bc31784aef4029913e00a200dc01b2d61282600d96ce940f006c99d4279803609e2020c01b0081181600d8604940b006cb154a018036592a374c01b0dd127fe00d967682cb006c0b249fd8036574a4fdc01b265527e600d92b493ef006cacc482d803620b2370c01b0dc127d600d95d493e7006c98149f1803658524f7c01b295527b600d8a5e93d7006ca1b49e980364e0a4f3c01b2739279600d92b093c7006c9cd466f803619ba4f0c01b26b5277e00d920093bb006c60049db8036458a4ecc01b2479275e00d917493ab006c8be49d38036472a4e7c01b2321272e00d91ae938f006c8a449c58036451a4e1c01b229500be00d802e8b57006c2d549c18be64e624dfc81d2d2e5674a2149bd828e08ba4d3c5a90b2e1c6c364467d8f2219f20d9c1b10365254e0ef81db0632254c4d349bb83be076cb5248db8382236a4dcc1c306ed26d63229706936700fc67249b186aa5a2a4d7c7352a9d26b62da963a9357070c85049a9817e536a4adc5c3294925564aa8e34865f0cbc4ad49578b52255a4d3d457127d268601e96fa93331a7c839499581824a924c8c6532bd926362da96249313070cab145638ac659e24c3c4551c5d0e0e0468382930b590c663497fac8635124bdd6431b5925deb218c9692eb590c6f64973ac8637a24b8d6431a0d25beb218d6c92db590c6c2496bac8633b24b4d6431bdd259eb218dd492cb590c6f34963ac86370a4afc01b0552068c927495d838a49ea4adc62722e1255e375918e86ff1a5c1bf4955846e3de22f1c5e324c5254e3c783029297102c7838f170462388a4a1d57b1e41186649f835f003109960d1897d04ca25620aac1550c3124fe7868018926b112421a493188aa4b72488c3d11b1d1fd627280068fa31ee498a4643ac8636622b9d14d262510ee05881c508921f442b942e982ba07249aa42018d22321410042e7845a390a0d1c1a312c6244449f894908b9068e4b181a305ce10ec174843d129224d2173c91d0346071496382e703be0774191cfb3063a3e4a173c96303460b9c0ef81db03ba4e9c8f9887d0f2253f44e342e99222076c0ee91f313cd0b9e0e292c7122207640ee8345128626ec17382a712b90b9e0ec81dd0fea0a5414b8f10834724fc4b1891113c6252450686430ac2077c0ed81dd274e21f4498843b0f2a1e4405581af269e0d0c4d889c303be076c0ee87b103863ecc7c98f6b06420c8c17382e9034525260ed81dd23e510ee49f89631222252421d8930929324fc4b1891108a610fc4f1443b887624a24a3c0b30eb5251618685f50b45250e0ef81dd06760cf40d787912b9d250603a875a9223030c32e95ce913f227c488493f83ba076c4b1887d274e06a48f993292a561e2422d81d903ba160c6e98018927b113c8cd493b83be07741ac96fc926f111c960464b82ce192a3bbc65705851d6e3d692988eb31d6c3bb875886e70dcc9c64813876e00dc1728057283e204a499c4c51a310c2e01d85bd061524be3159364925b1c1c389879c9257063c493c08f25d5248e6228ab10a4630ea490cd190de2463248fc35d0329246e01d9268922f2fc42298a54920f23e401c8d1c914f403480a8eb512063c82424c6e30bd520fe01d80db24d11f965ea844f14a91f368cf8bda8e7f19443dd87230cf90fb639783ed200e0fac7f6472fa006403c1f88fe88dab1944344c7230d111aa600d873b0e7e3cda28ec51d0a6a14a463346898f7619da325c1df03ba1d041a146238a1a141c39a85588b4f2cdc54194bb1679168e3d88d6e8b3b167473383bd210d16761db83b51cd916562de838e88af)) (q (ReplayFast.packedGroup 6 0x1bca989cf4d043d4c0e60c8dac8db71b6ca7952638ec2498a67fccff035204542cc8daca5ff495c3ce52f78f1e0cb417f52d380c20892965c5590aaa129497c52c796565aec59252c18f6a3662900c1ef2372004c90052b591ba116283ed07d22414ac624c8e76a54b39dc24e9116a53b11e42a752998e7616aa948c5670dda16aa93fc69b097149ee02380a2a4ef006c5055273808e516a935c4a71a3d49a634d926781d64862931c7670f393b86770849909364182770d05b093a41da763c4971d8d38769318ed71c3a0edc7705263a4c60f0c1da8e14a4c7384c1de8ecca4b73b7c76a83b71c35495e37786eb0b55493e4e281baa4930594285523d8c521e7291bc5a10de51c5638487150f3941f624e849b219139ae71a80f29cd3111c52d4e678e1e1c843ce43bb9cd60eec73483b31ccd0eee1dd83c120f948864fb8770a08b397482183b72089439604880c49d071e343cd86769cf34394a3b8e79076a3a0a845c12d027206ea2cec59d211641f2906c6f70b6259ba900c58f0449479e2f396eca3bf15542ac8a012959188e3118550a3bb1ed43b651db844a27e44e381baa3af584c14551cb835e06a40ca51bd89961e728dac78f0f0a1c928d7c18b030606ea8d5cd15232a153a8d2c24b2469245e48b8bf2a11f13141d8508ba11e0f0c73450818392220a16bc2d70b5539ae8458e6b076e42028cdc6e113a536964e28dee98fb00f42da8da518f946666dc85aaa32313341d54141828204bc6de518f828204bc0dd51898622502a8becc19044d45d609891739b7a028a8b8c143026206ea8b4c9f90375458e072802ea2bb1d2c3a88fe2a2971ed48a4c9cb0ed5429e50090a6a28f01f40e489f9032944fe4db8b58947328e41848a44982f4d8460b450594021412896c7870f2a19ea887c1710ea22aaa7c7cf8f1ffd43de7928f9705264082877c5bf279d43ae5718ad515b22b6c56f80af15a10fa62c5861b08e613a41f450dfa7264f7a60bd537136e305a86ccd6d05b942be8c6932f0bb61852855c503214f18a41f445018a0206ca852ca010a15428e19c828c8d530da4354879c82c7058c850c15f005d3e1632894b6826b011409481351b7a3e14050817b1a41427e7fe93eb270942765d09097aad640241f58ff0a113113c1c35087a7b20d947df507f83524a72839c36b023606ea832cd252a753eae2ee948c9f3f0f7439e964f08513e4e140816324ee20427c2c0191b7a3dee022866f01413de63ce83ef18791d5629a87549eb3257c1614f4d80ca01840dd4f37835e46d489c8655084d3c4607886a30e913c3624e8ea69e130f0c11d8cda9e030a846934efb8d0a052a77bc053047a0ef401980769dd714f4ae14ea78b823a9a772c49d19b53b669af84829da716f49354ecf893a22d48f385949d273104b638dc49d1f031c740c17b037539fe25b93da9cef39dc73f8efb092e3b4a73fc48b091a3b6273bcef71e01312604a81ba8c7318e4a418b808c7318e46244e6187ca0f8c31485088d2b1b1c73086930d2a19c4339879c9cc356fc3634d1d936e2bca1f7c3ef1a3917861f785e0913f0fbc44f492d87de24b271ac3ef2c2138be1f794ae9c530fbcb604e0387de5afa6f7c3ef2d910bde1f782f690db0fbc4364cbb87de32ea142c3ef050937b61f796629bd30fbcb394de787de559a6f1c3ef2c1137561f7943a9b870fbcaee49f587de27d26dec3ef29f51a6e1f7869a9b730fbcaff4daf87de57826d6c3ef1c5136ae1f792909b330fbc89640c787de031a6c7c3ef22d135e61f7944a9a2b0fbc68a4d6d87de4c9a6a3c3ef26dd03ae1f780ea93bb0fbc4ee4c0f87de303a690c3ef24b533661f791bc99530fbc8b9490d87de243260cc3ef244127561f789d48e1b0fbc38649d387de274a382c3ef0e092ec61f79198966b0fbc59a479d87de1e720ddc3ef03751e8673b95888eab1e843aa4aa387de1a6ca3749cd87de34741d643ef87de27341fc83eb1af2378a4e6d3771a8d26eeb75913a934f017412692de9347166c2c98612919f175c46243ef9af236ac6de937707de36ba402c805119e31f2308c5930c21265e01a822d24ad264e2de8ca8931f16f47c240718d0e0b94a1680711a01262e2d98f8493071274a12859492fb0a848f749798b361b324acc7232bf51f3e3e7805692a708ec8c0493ba31224e601a8051045a01da492c24b19b1247612889198b8a4f0a367c4b10d9d241e2e291f49197004c1114515806a08dc9684021804214bc28a8aa29003177c3094201863a08023e5ce0307d11e9e01d92668e5716fcac146df8be617dc545464b861a3062324c8bd0fc2232a30cc03f014616a600e80808b4b004c9244597975a14ac5d8442d8f2a4e92193c52b233d09b64ec867a84d7277c50342658dbe52f20fdc1472925073e34385b70e9a188435b88e9103620cc6904151817a03044f0414b81b6124c238413b8b861c64a0340278a56147c5ff4021954a148c5ff401983ba076c0ec81a3004200644ac802712f207ec06ecf5f1e0e0a4c7b9402780321864010822903be076c926923b0236254a00cc28f0c32268c01081a3123a02c41148019127e0d140ed81c30f4e572c428882b004e0d944be816b01ba0b8cb3891a506321b544cb40dd908e18644d181a3123a077c0ed8979024e262c2af80dd02760aac9d786d31051) (q (ReplayFast.packedGroup 6 0x6a40da9550956f2adc6724e71a91239c424c911e853b1dfc14e54178822505ca26476f8f6a1dba97fc36b25fd5a2eb599676918323043ce473daa1e0f941f1873d0e290c2eb458fef204e3aec1858fb8ad7713d424256b189fe12e2b52c8dd24121f1ab45c2331ec23d9c750830b1ee95a262cc85910c252ade9b3881c8a5314a42938ab6ad0f056c92356799d6a126c80a5677997a59749ef56759fc63abc24e8fd28c23166c3084b1986962c62a7fcfd11d5a12747e04acd9f823ab42498fc8955b2ab41a58ac08dbf1b7c56685f9151153f64ef82c0a9df4d744f254b1a19e126c86353ed940e3c529e8d25713e5470e01a91c28d531eec35453a786a2266a9aac49529f91dee219877a9d9f046ca7f483f892620fa4fac1c913e9317e2968c5e95332a64a7741b7836e4d5267fc2b319fd281e01d8ece915b1eb4456430b893a0c2a4e0c7a9138127ee9d38a0684f3164413c4949929227ea21bc4372961364e24e8d9293c700644f149d78032275a939c04927a134e61508d38a3ff0a8493941c1838247fa554c2a115513e7e32a8f9e9f2702ec7c95381807a4e02956c43f255926a608c89a8983307e460c5075892a4fb217bc36b05ed27b60ef89eca0e3129c9fb506b9d5a3f0478b90631fa12af62128dc4880b4dc462f8abc87d703140dd42d785ae0fe420242d7a0d60fac838415f82be0b5a836d06d20e95426a848dbd0f1a19eaa0ac0192829575660a85172baa2b621b9c44f06e556feadf8fc6ace700fc05085a9802a16a2b38d13920e559be1b282a6accb30241aa8aa4acc719c433981b2aca30ff48074cd59abe3354b0d564f85fe53944e3543ba876076c17d564d8f86217c1c75035a06a18529e8d3d123914ac624792b12189592eb258fc6a0db41b41fb83fb20bd27cea7289f2a0db41c482b83fd20d9592e7e783f91f8158ee86590e3076e3a5a59dcc5f159614c455e4b0d961a2cea834c3f320d14126827904907f2410a16bc93f05ae0d0283ad07520b60fe4836562b81da06eab12c6992bf158565408355165558463dd872496373d941198fde96132c241848b1a98bf14cc29b8c5eac130b6485c82daabff1dcc509855085af09f416b833eabef085c12d49e98f3627a2af9c5a10c5652b43ce541593b25052af6c93f105a1c647bf52a58e460c62923c09505193dbe7278f6f045a3c9288bd117254a491c73b55e395360d545f054bfa97e1552af0c9f70f39577e4ec879ca5234a443ce4a098f76282279acf3516d94c862fe93211341102e2058f16abbb1edc3b842e79e320b9c7b24b7f870e2dfaaeacb6f2ce22d42ae9cf4d0445573e1968dd4ab9b13cc2a755bf9f820ecc7e1559f86ce3efaaccc1bf06ed41366dc93dc95232a441aa8b989e6b0d545474f2d8e6e3dfa736c387172539763c887709c4f39747138f35046e39b2713c239047a389a72ed04d1e5a08ec72e43718f5a0dc29b0c78f26c1522e839948b247556269f881e6ab074e4c2418f50983302a460c538fa1aa4e3aabed47516fd55e62cc85a10de62ec2ab9c5e1264d4e3e6e2938f075155c65958b250a5e2a02ab5c1650a0d55a61a98aaa950b144c2968a84aa9b14acaa64a99868e0d4454c55678682057c86c833caacb1d04aa1555f8a5e2abaaa7c52d0a4a2a0a543cb4516322a1c9bfc7ad1e151e863d0937e8d8f36e4363554d8a6e2a1a376c6ed0bd5550e285850d094a486288dc653223527be7e08fc507e23f2a4f4c9ef005e03ac4f4552d9e423dac1158fc6aa570da40dd51c5a38a3912a89c93f00361db2a88c4dd2a2d41f607b80fb071240b2545c49920f929fe545830914fd54363c6879b0ce939962888ac6877f55e41df83c5078241721dfce5f077e3992465d1b903de163c46555018b1e166c36354fd80664fb2a7dc297202553de3158286a9eb18ac3ce54f3a5722c92a6fc387164953767df8f17052e3f3aa6dc70b0f7607749e086a910da18ac9a454d3964a331c58a40af95fa2bcc5758b01015e2be2a66d2b9168d46461f791910375347668e8b4d861a001a589cb1306122d32a5ec3c31ca552de7ef8e4329670f0c7e954af9fbe390c11a8f64a58b4b147f84f8f9f1e539c96283b72af952b62ed86f2a9570edc72454a59a6a31fc1e18d52a93718248f65451a8a247f2a41ce2307823c6aa3ece231e3a0edc78d4fd79fc23f5c1f98fd2a8ef3c9c78e83b51e3551be7ec8fd307d63f5aa36d2b917b5248e9b98922a8af19ec32691ad2139512e2d985af1fe1242631e8908a88700ec74f4e258b763892a1dd25705fd50de92b92f09bdb176c2ef94371bd9504609e9410a86f0e0c8f9541f836a19fc1605419812a51f273ac49b1ce94dbe915947926dd49fe6dc927ea82b18bc2d55411827e095a9f5d36f04ad4ec604a828aa06b48fc9c750319cb640d41db9030a75f16f42e095731eb94e762e1875f1b854e6e2e18db90d914e2e0478428a707171499153778116422a053c12d014d47d6a2491f504ad4dbe2ef8dac942301145084ee3a6ca250a70fcee3076e387a94cc3690f3a2ec494c53618c5e1ba29adc78f26b50cc63158330a6b718bc92b535581d243627a8c7411ea14d3e3db8676814f36f4053533b830236f471793398026028a198c331050d4cae34d9218941f1eec507467d8f0a19f2993c3ef075d4c566dc86cd0b1e) (ReplayFast.packedGroup 6 0x135c26296dc9ff706dc85792711ff542be49d9613036e19c483f8f13215e4bcc2ed8d1512324afa979d6130c2a4aac2e28901257d42be83f8f132e564d7c8c69479215e176c0e685c512962bdcb508b0129ea54c453e8aeb160e02c4979572b9a3a5cacb9689191a3a252c585d56f16155cb668e972b09c224644a5956f2ae15cae9f3893b0ce219cc9cd85dd291a18540a485c5039a252c9c184d7098a3b142d35383a80a4f2a911cdbd25d53fee9a192ea9c2b3fb472783b71ff506de49d86730bda02940e481b702060424085938327e2252c12b9613081a04b49ee8e1524764d7c8c691c909ce1e3c6a38577022a1dac911936a9c2b34747e78f17000e2b4c5798a27052e35120dbc0a5039205ac49d86710ce648ac83f93e7184651e484081b7255e385468e8fad1f9e3ab47e0956f01b2264c2dc891b1fa2122482646b78c7a1adab94c45507515c7e7b380571fc957569b29126aa130734a3c54f59c863f4c6a1c3b71fa9305e9cd8db92e3e4f725d0c9cb0ed92ca61f781bb139a02f4017493b8032592caea8b292e4224ec5d081c90136063c085817b248619bc2738995182e27246a183ee974324eca7a964b16525c8430189c9291a04e4a8492ea927753d4b2595d5165224ec30180192e4a41fcb908047139252340a481cd27c22e82b93c7b724412e86b248c171741575649d80470b8a4552acac9c500d553d648c893a9eb74f64a7a493b84ae2ca468e893a9423495c8c6493b94220a3c4a58f5b1e2e3f047208f6312762682594d12d2319284612b80a503922ca40968a11008a028c0448dbd20e634746984b29814a308c08c907f04ae3c4cb0993652ba92c2e5948b0b16562a0436d8b1eaae35854ab89594abab095c83f8f13129644b48c695d51eb627242ee83af2556135c26291fd161926c65838a7d13622bfab92c09d01365c8e4e28c22989302446245721800e2ede1848bb6ad1f303cb47571f896248820ffc01703fd4b5e6de92d6aa1b03946ea52cd9ea2339497c4ee183864b32226c67d242654346d78e6e84d30ea41d5859904d10c7e8738ee0805b1134016831ea443006491054ab93ee45e2714c4c71c513fd6a7391671fce52ac7fa549b88aa584c2bb91ad13dd3856a4d825687670ecc70a570189625c02b8ec7bb298b531433b4ec98856097cacb8ec8ae3749dc68a5719882a06eaa9ec75f125949de00c864d0c9e49da597d71115a506663d2953d033128a651a834b14510cd619a8b2eae2f59742a752978c564a5ab8ac38715c507065838af51602070453e568b8c1a1c2c30386010f760064b8a867110da274c500968aae2b44ac7e38a2d2502102ab45cfcf1f820ff42aa8fcaaa5f3f8c7f0874b1fb953d67b282311c854e2e91e91a29d8f0494763532181124e2a82ece4b1e4240447848fe89eb73f0482e8e40964b28ac5928935222d3b867e08f631f9a3c5c7ad85d12641026604c968a9d93439ca6f4ec7818254ba761cee11d863b1c76453c1a78253d49a4505d87823f1a5c3d12b170e3f1a4f9c78f13e5397e1c38a40889b41742268e5eae27024c1f34a31888a1104518571186a62c1ab87c73706c156969b58d252b4946762c99154a0d30ff4834447788ee4ea2823cadd167a2cdc517919d16591ae6a479046840b565c3308aed16163f047208f631f9a081435c803700a2485690a85fcae1b1af436285aaae17027404d89f2ae0f36f40505117a22e3f02b82c69b08fd5c066dc9656a9df194ca7756a1a80a0eba13fc27f0141413e82183fd209d56c613e85aa84ff023c13f862ea7e3194c4fd505f969a2bda82bd5b12ca928b651696a1146141569f881e285af0b5c82f905520ad17de2fb8b949aa30fc48044b2f8c561d0a577cc192ba51346268926695b7063c05243019c560c0256ac0b31aa124465778b2f12222cfa44ecae315aa2b7c5128ad9113a2b6a654c1dd008a02349e089c519515bee2148458adf3143c8cf52af8bba4c9a0e0d2af03815bde21380c125bd5bd67908e4b046e3f1a2f2cd790b550c069af83a921aa179418056ed8cba5bb2b79ca2b08922c9299cc3af003a4ce2b76c0c305854ce699c83aead1f4c642d552a98bbe5a3a83cc79d0bc21bca837d25705f92af6a76920e8d7316cc2dc90788d671ae42c386b287632af41d84f2fa55203ea731d06f1cc608ec79756eb9e9a4b7ab73c0e905bd39a62258e689ccb12c42ac45278a3a149c7324bcb97960d2c604421b8dce277c10d550fadce0eba9d6d3ad17c1309661b8355155d2ab655683550692309233ac6752426543ab74c431089629c210dc21b13a50cae177832b03755b9e8f285e0adcb32f421256e382ca1432b70c75f1af15b768fe8afaac5732cc6ad8a071a5d4ac60c48181037549962c79264a22f4c2c78b40e981d258aa73bd1171cee126c95856d9a8ea2c025c0cad9170617d45c0421b843621221f0d23d07c15b5e1c38b00adab0e1c5ed4eb79d62122c75b56d386aa4ae2a95c0ed01d254ac16d55d1800e17e457b85f517b917e62fc95d0a96348f41f354899e324c2c7e947258f6a1c92738d4891ce252c291ec62524795b1eb63959aad9f2cdc59c8453145d2306a8788c0ad9318943148e66ad8f13c48fe56c189e212028f4c71b23d15afe7f48f21202a418c75a55518e563eb2a26c6bf13a5447e211842126ce)))) (q (q (ReplayFast.packedGroup 6 0x6148b946b98316060c717420595ea0d2453e406b840a01ac354c7bb0ceb1394a6245739e0a491477c84911dad102e7428f3121520ef4867420580d6183438b870b09c6102c30386010f764cbc00c8573040a20b43b68af706be0a8c8f986750ce2274c650912927cd19d627284dd0f7644ac057420580d6183448c857300d6102c14782050dea19d40548d350d6233744d08809108234a4697467580d61c2c00c86750ce215cc27284e308161aa40e4809d01365c9408189c5005e11640608e8e8d530064354860d038119d62b9806b0c1a1eec33d912b2a22272457b457380d6183448c894a881701ac306870b09ca1374300801903e2102c21586712672252c35494db23e614347c78a2515c62b442b9938c8a1b534c56c440b80d618340f884e509ba1eec997894b0cf644ac8c3889d145a538c4a1431f94021432102c31f04be0c7c03587bb04090c7e18f804700d6183492f431f80d61eec12b831f040b498403587bb265e19dc10286512a2200b218fc06b063e095c27284dd051e006433a81c901365c94b17817b031a102c1538b252ade4abc69a8d8b284641a233ac06b09c61ce403584e527ce5a2c03582570e2e181c30084e509ba1eec00c8ba1129655c49c1956e863f01ac18f84e51d9219e218fcd31014a072418f8109025a45ca18fc0a5039201ac3068d3109c6137430092ab24564abc18f81931296566cab78b1e863f183469884e509c6180495586070f7600649148ba10a9e2804436867129ba2e1a035c06b04be19d418f45c9ab423dfa18fc31f0b9201acacb818d031e042c12f893b0d961ae4576d4cb000d1ae683d906107fa41da2e4c5c916160c7a2e4c06b063e1ae42e487b7031e0634b6f46b980d6097c35c806b0ce91ae6035831f0b92042c084810324ea097ca1e8e21165e1ae22e4c31f039251e4576806b0b912bb6576806b21cd2bb60358aed04be47ba576ce2104ba2bda56acb7b14ce30dc56a8c2694ff040c084817f12be422a49dc7b72dbd192e3258b0c91b706bc0dc95728b93097c68e43bf80a2174490a431f80d61724035825f0cea01ac18f87b7077e19e433b847b13dd0c7e9f3907f24560294035825f077e0c7c69c82a50cf23c4cad088a308560d048c68c0f1eb62c4c53f93d9161224ec0a6859d11b62bb45884c0fa7b2413c825431f80d6097c18f8675914619d2576c4db0f7e11546d7431f80d63884052828f0cc20c7a49dd615165628ac69d8aec877f01ac1df85c9a5d602240458e8321151136044908a877f01ac1df825f1146463468e86790aee029415287a111460a3c9f3970908f6498c73296a31d8a445c9d1841100590f7ea3c8d1c877f01ac12f83bf07be113404780a1008e19e423d934f003239942aa85c91a3a4e8c8c683dd24ad0f7e035825f077e48ac1ef844d89b607343df8577089a51e460a43df87be334433ad18d1a390efe035825f2b2e24ec04783bf274610440168af6877f0efc33a87b72c2a412249dd22b05ae15dc16b83dfa74606de32895a10cee1edca5f406b9ff624ec1ef8019036e303c2bb9725020604b426d84552caa19cc2708671013605ec337806b03724cac7308ff52055410e7de900b1f3a455c80e502b8032417cb90860904ae4634150935a9ff70f7c00c81b72e4a063449d83df181e15dc9148103025a136c22a96550ce613840db86710032026c0bd866f00d606e49958e6113dd303e1ef81b71276303c08584e70032026c3378ec19d8e1162607c3df036e2c2e00c972487bf24ec33881b7181e0dac1ef923b01ca19cc6ea8019161618248c6925704fa1e3c493862e981f0f7c0db8b0b04ae07a460784e1182f32840874c0f87be305c607938309ce12cc4938ff52e41378e00383091775305e1ef8c1709ce12cc49389ee982f0f7c607c4d70e73328489446e989ae52b22b3c00706122ee21efcb0b23ea24ec0db86730ce24f9c5858c170032182430183df26be51e40e684e7231a1bac9158c0f24760b7c8ec944109710f7e2b38019127619cc33881b716161824301922b181e4f9c60b8ba104ae07a471a86e90e721a6c6f183df2e4213842bb8ec087bf0064273927f08b2155405083df23bd378e08e8de28e7324ec339867127ce2c2c60b80190c12180c5d081b72456303c2b38e350dd241fc12b81e90e725c849f3907f09b60734270857724ce3b0673b8aad29e91ce600c85ab0e7248f4b7d47398f1e09fa374d3d920563b048229043132641422b3c93b0ce619c40db8b0b0c12180c9f38c17291a05240e680190ce619c49158c0f17424f9ca4d85ab0ce619c434d80192706135c2b386e90e724e2c7fd549b8ce619c400c8ba12706135c26584c50f3a48f45008ffb8aa639dc556819a981f303cad8968e961706dc2068ffb1616526c1ad91c924763474b6e572b896a4f72b70d3292c095b766989222ad430244845549b96163fec1b283692445273620c89cca44704e409692229617246449d93e71ff60d140db867316160d6c857893b12961034a4d923b231a51e416f94412465526e2158d1d29365b62857d6e125552c2e49d894b1ff60d1421590af1616252ca3c81cd25e74ae45804b0ba5e6347458552f39a3a0d1427096d8a15f3fec49d836527ce19c4339939b129648ac20685dd291a05240e690af27960ea4273801f08224b2cab2933ca15f) (q (ReplayFast.packedGroup 6 0x31a2a3ad4e71c2a1d2c80049b7936e2ef2633d13f18cd3d669e592e520c93cd6a3a8f3497033d648c64ae78cbe4362381c3dd0b5517de5738b810e0617dab47c5a11d9d0b0e68c82c32dda545a567c74d1cf11f2e077809709fe1f2a548ca9106a60d4456741b19bde5a3c0ca81b12dcd5a3e0c0907305b531a6555852d181130168cf8c04840318841004b4b8be62262057c0af15ed2ace3c9876c9247248c6348ab316965a3c36f4a079fe240a47dd8a071d795ab67f88cdb1e515a8e0da80f318015a3e291852f167d57667ee902320423edc0e78f96979f2f3c58049c7a32a0bc4b2e43eb8032271c1f58302aad308d4813556187ee3fc272dd5790b5538fe71d8e431caa073c71f4e599cb60ff472c43d3a0220f4c7fb42498906486408f8248aa9b02940c59172aa87083499454cba33e2fc2a3ac3512ad14fb600c802f2bb2027a86cd4cb21b14dce2a78cb719621314aa1489d814a011444e4b87970e3c6c758943f1f612e1e66d8b871e55407673085069573125c245901c947b11ac5b34a2388d6296a21ecab9159610f451140b9816202e451e50a181120312751d5d7097131366268ff298d73a8c8114c67a8ea2d9a62ac2351ed931367588fb12ac23c6a5c3ccdb27da3a7a323c4bb0c8d009e0138b869807156c2af856118a92b0e8088f2104723f1a510ca210a56288a546cc19044d009e0138513180529d6aa6968f151929c663393731596147c56142038676080c850442f885e29d42198c4c885f10bc2248a7095932b24567852d18d52a96295853715495a3e2968b46ad17041c4ea50e5820627527aad0170922408a745ce8b17e214c46044e8b8a4a14ac5fb4e6385664392716ce631eaa3a2c11c8e2c9eab08f411b8f54acf32bd41a58b06abe71f6463955d993f203ca9b7c9a726dd31f61da8c7c84030a441004c678a5a319aae7c7172e55569640e95a4a9fb0064a7e54b98f0a52e28e1c5bf2385073e14a81ce88ef150c23b4cff835e33fa504c59f141109e600c8278964b189c59250ab812e42aa8b1c1df22c5476e0ed91daa62b1e1c98a4a0d8aba28329b0c79526c1559631395f2a73b1d949ce536fa7ce4dba63ec23b18f93a3e0228e8e8d2b170c34a551383f64c1a64bc08f192d15061be854096372c6c7df54b98f22573a60dc7b52a252c4660d8b109a5b059cab245278f6a52e228dcd2d0a4e146a827d04f0b264872751cfed1d72281c7db45739d8a15cc1198ea2a09712a482555d7832a055c0ae8486ab732e9c0528bdf05c156deb7296ec981f5ab46724b25856e0452521cb25181e2fc2520c31128f1111e52084470892290a520ca4108962e42ad8d1c90da2046c6f7402996b62d8c5b08b6500522d62ad6c20d26bd53b62cd86eb29d956564af89df10210c8e1918fd893ab07e405489d494ff0db453f4b138f0e2c4a202ccdd0809204e11888129eb31e547ac40c78092031a633c53718cd44260dc879b22b1236e0d488da9f074f6484c4e89a21a3d4c7c191091d1216c44cb541ba2b2108c32c83ae9deb506c8064eed9dea126c2468eec9d4308d47504ec9a2821f1c7645585acf2403aab8cc0113d64562883c5f3154d426e77a9105092a3bba77acef5220e123c886504f9ac2057482742b5841e0ad24f2c20f13c941868308318a11b1d242cd8c708f8315f43e05085a11a426c1da9084aa570bc4196879ca9eb300421354f39fde4c2c79354db9d6a4034a69c4931fd1532e1b482d8a977059418f549b84ee21f2a4acc330bea30d2800d0012bb23952a11d2cb27b14fcea05902b91ba40aa972d5d7017e030c1d549d793ae4b9443e538fab5a407a815d02b1c56163ca4a44ab89564fda9c6cf2b1eea08b472a533d89aa4cf2633c52118cd4e0eaca802ea6f35ab49ef4f2f9e5e01da9adc23b1e414ce624e8fe890fb257c43e42b5856a279294fcf6b202208d47255257a0563712324cf07102a3d9a2b6c6490ad949163d586fc8433086418c52158aee39da8c4cfeb1fe612347f6515791ba32f43e35117a22e569a894d6e91865445e24795b6a1cf3c6c7f7823b1c8941ee04d809d005d41de1769434a0d32f0c1a48a9aa0cb462412d5061a4ae20a2828cbe117b652ec54d504fa43a35842cd90a4a09713142415045a8ea2fc21f5cf4d05e60faa815c8dd1c56275cadc887c8487090c8df4ffbab0a53ca352c2bd13ae21f43ca879112be03943524ff59e42404411d8e4a9eb7257c4084f319e4a407c11d8e4e9e0b0dac1d4938f1b5e43541d5859b00c60cda764cdc5043e08840308428980302f46004e8580c2109a1bcc78906f120a64148318933350bcb8c41879332236cab984f51bcd05fe0c3817f0375298e5ee844b14a1287e50f834914c52ab66928aac9cd34cfc36886a126d50cde0dd83372dcd362e54f852117dd34ee39a96ca8a332bcc57a8afd15fe00a628c802881d30b6471a82db01d2106c32f4d29803e31c25a5d37916953376299853115192b1e29885330a322b1a607c51317dd2c7e58f956296332c645a34bff9a4a54ec19e833b0d3e529a5c3c0271811146e565851b15852cbe1c38b36964b149428c8bfe963f4a7c3344b138f1e1e543cb9290961b54ac16e4b0ba0ca4fca584ce692d5d2b460858c2293eb08644fa4a25969a2b4a4fac11b13ea308a314c629235924ee3378c22913b) (ReplayFast.packedGroup 6 0x15fc7aa8155012a2e9c5ec8bfb12621ee426d8c770aca46dc014861912f23c14ac39117255656ec983877a8053025441286190051209604a92dd1eaa15fc4128a410051209696e8b8722e900a60aa893125ba15fc04a8bd90f7216945c380290ebe0604946402982aa152c4988095174e138426d8c770aca46dc5c38bd917f64f5c00c87b90ee239740cd8733104a0a440144095a5ba05545ec8f550afe1ee42a5835f1aea06543b88403012a568491085c31f534f0c1534bd982aa006496e8f550afe1ee42a58bd906be027493081950ee648842e192ab081a177c0ab826a97b3055432987b906da2f646dc867709c24f727d1cfa322ce3f9c1fe90069f47539cb564c6b8b7641525fdc7b90a961cdca4f4bd98f72152c3b9876b06ba1cc45fd8bd9187f2e9c16f4bfb8a961dcc0aa87b90ed625249404bd98a9605541b692330f721dac4a492dd17b220a48ba806a97b3152c3b9835d02aa0db4919890d187e1ee43b592dd1eaa24c439a87311c560db48ba8ba709b64cf42438e772e611dee5e98a510ef62f624a3ca2516be001c51b8d29128d20964bc85c723310b0e16187c682ab4b74b7680191eaa15fc3dc854b02d605543538b87104a0a3caaa835f1aea027491381950ee2325c6dc81af13f21ccc21483a7074a4fec00d970d13965b2c2d685c7029206c418295871e7200e40f3800710161fbc83e8bd726ea29425c3c54b2e9a4a4a412c4e1174e3d5441281cb0a961ee43b88731090a325c7aa92dd0afe152c0ca815b2b0e066c88b95ba904b4b74b76815500320d74b749175273a2e1c20b865d260e20925c3c4e102aa1d7c3dc879d09b64b742bf96ed030231ac36980192dd24e748ba8e0d06ba0d145d385a50d4e3d542a5932b170e1ebc2b28c3f234651e452091bd060a5ccc93c930717f62c9a635c4cb2ae50556b768f550f72152c3b9891324661dac1a2835f06ba5d349e087350e622e9c99e8e031cee055261fc35f26912e1e2cc859116d645223bad59b170d0a4679c8fa30eea0a4414b83f11f513086503972f18d52fee3d88d6910aa214447b88470dfa2e0c6108c3f17f62eba8bac57f007e45d2ba7c03f1b5518163b5974f0e661cc4302574d9eaa1ee42a58793016a38343b54e6bae0a39aab76c45b25b94a369818e2f026601aa8dec7c72dda19748de8d1882ab23745b08a55173e2fbc5f98155178d462626481ba9eab4a343dc854b031a1f4464b4ab9a3122ae47aa528da5ba5d3404d817b008a139409f835f127e15fc3dc854b1aea4a4c3b98771080612d44bc904d1b721cdc4e591c90b8e593c09e97551e9a4a32baac25d2ea734744f74ec79d8e116aba8c26115ed5d3e8da876aae9b06342a592932e9704b444e534da69a2c943ce57038e364b6a694ca3716ba01d456947498b26163c6948748a89b00ec2de8d62a68f170c3ce89f70d8d4c5602182532b5d4ab68c99393268d3d86206926e96973c54b818f60968b07e405481db28990f4e56183d287a30f443ee888525592d0e5a589888f5f1b2c3af9314881f2d0c3d7840e96872d0c3d48b44a9cb539417e86990b555d263108272ae8f55744da5745a9c243a272ec7891cb95d0e338914d8e0a4132066d14d01995a362ee968c8e3f1c7c3398616ae83091c129806aa84300d4a10428983ba271414456a18212040c0ee802f13f25a82144c28b0512257c6f74ed9831a3f8a34ac7170d292c2e76c8b0a9d0b502c7428226ae7f005c00f8080818b016406246ed898a1bb2b9ec4b91eed3b268a08ec91c52134ab9dcf4d23cd5ce6b569737ab163fc2b9acff31caa0f0c81354bda97a3fc2b99c79d05ea45f2b98cbd51f1e2d82b97d16707fa3f9a55dc51f2a8e2aeab5acbdb15365ad45ec509b925e47725fac08d17e93bb6776909aae5b15dcacd44c98992499ab8bc74f22ba40a2b6ed0210e9a408a19acd6d066a1e72ad5d6dd1d61082e2e8820aa92b1c5c63653d597e618d45fb521b8c224f725e7d6791d162f3a5e1c4e5226120965ae8b9d17ba20945e150eb99de5c5a5b2cbe10c6a2f72288cb650a222d9a874c7890f221db2851c7370f721db27a5d5e3243641a22f0c5e1075d3a868cf8c309d3b3dbc57d4c6dad264f72630cf4b1e752b8ea3c922b26251abe7e3901104663daa325c6af160d140e30b8ad70c963f3204bc429012e140c0d94ae19d763a847084095812a06cc31590a295bf434474e83b721d123c61ad8c6c845f4cbc11790ea881310244784ad7ab563184a4a41c795ba2b8c56f8ad715c2071c9ea4b17966e331c58b5685ad0a45aa9f5d3eb04c1029e02280a6ae5758345b6519d85b20b6c00b919ca75f1d8c3ae81b29e874ebc7a145d58baa454a28cc51915f55c660ed8069005d48be9178b00a62b4c543ce524b95362d745ed924b17a92b9e57382dcae1f4ae46224dad83f202a4a3c922b1b595bee3b5970f0ee52eae38b86168a07140c1f34b7ba6be4cbc273434d96f62eac60e8c33069a30da4bcc58f12f15ba64f8953cadcb1cd4a5a4b8ba5722e2a589cb1309a558ae9729156a94b34d4a52962aacff28c4b6b4e3f9c7e394a867d67f2dca433c2db90ccadcb16bc2d890d0adbf394c1f98e48ad6332f427c96b09dbb0edc76e52938f1a4a4ab6ecebb078638427d1c291052e3e8ab57ceaf1e323f4c7538fae98d330f49834aa5954a))) (q (ReplayFast.packedGroup 6 0x11140e285250ade22ec4508155079a137457e43cd89760994241924d15e5055657d8389144e11140e285250ade22ec44d84a101ea127c353806f000e228443a856b09ba2bf41328af302360c543738c2300da0f3485a85ed2c221182039cafb00de001c23184dd15fa119457f8a27088a0714292856f117222042b58afb0712289c2228401079e4be45e7406f95f60e245138445038a14942b788bb113621d42b586f500de0f1c2608391081a4f74039864b2472127c369969080e71bd430b878302aa2bd4af88ad280df2bec5138445038a14942b788b7114a15ac2fc806f0d4e1bdc32587b700e61e0c57a84ed15fe3a941a296d880e701bc37b86a70bda2bec1c48a27088a14942318ecd1cee04fc82d406f8dea2bec1c48a27088a0714292856f1176226c2b581c9093e118c69a806f15fe05742b286cb217a432c2738459023a220c20a84192d0232c2037ca27088a0714292856f1176226c57d8389093e118c3d584a301b623dc43a81c902d625444a6846508ce2bf403796b70722174c4568af280df03d42f885ef0dea11140e2856f116e229445d88f70ad601b4037807329d203dc18287e7248a23143e1877d07aa054c2774ecd95f60e2451384450a4a07142b788bb0ad613042fc87ab10ea1bdc32584950a8a2bfc2328afd218e5adc036811d1a6a3b34829817f027e599c03550539a6a3b4422c8419235d3b36829813f1d99431e1de914e89831bd457d8389144e111458081c50a4a15bc45b88a51176226c43a84c1078e0e4486384e71eee174c3698d1d28f5431e57d8463093e192c2a28aff2a7613b46778af48983289c222852509822bec1c490c68983289c22285250f564e2445d88f71142042c26b8afd0db24e6435390c7097f12e423184c1097e06841db949c8a4b14ac2898525160e2bfc57d82e906be0d745698cc715e947565138b01160647545754905a63a241235ac6850d694c16533844918611ae62d286b901493a1668c93671d094b763018260a5af04e409697069da712747694801848e2002949c237020121c62e18870a43b036c38880fc895312a490e528d8c2e48fc03546f18b7e00d411b81e485fb1bc417e422b84564f3a942c24d249f01744555221831a029e09c80a6900b16d44029496a3a716d411d83bd00a650828dec6e70e49466668c916b27e5459e2e28251250927360c489cd2561238e01f94810b52238c6d5514d831a04dc09592d6a2930d5453e51478f0e20a283ecf4d2c0141562e1871709621794b2b49cf8f3a24b45b589ce9fcf1ccc9824f558dce5c2a6bac9df2a312ace34c95b08f171dcc0bf878b15652eae1af8d750ee62eac7f38251054e50e47aa909c9fcf0d7c6ba8773031e2eac49f809d013627147aa8c2304a60a9ca1c909c9eab0d7c6ba877302aa481a48dc5b9123537a608191d29aeb1c5c0aa8d750a9a31b26bac155013602742e1860f2d262eac1af8d7504aa0724ae7922705ee06526bac35f02aa35d4914835f127e05545d58d75013a451a6bad6932b9d325e1728bb4975705545d58c9694071e1c5014c97a3420554014968908c22fee8d1909c97b3118484e45e58ec61d746dc85e4942b070c06441558f6e5554014815508b201ec4e1d59d2139269e9b48f7e82ab05542a5c5c5095a4f0a0aac1550a96153432887b706be02d44d3914d1efd269e0aa854b016a062c0c1809b0ca20d7c49f87370e6613dc4d381bb0852270c95749a7818650ca2a5c6510f6e55541af893f0ee61dc42e189cb192e17748e5842882ab1edcaaa835f127e269c2e1818f1cba1dc4910882d139617740aa809d192e10a41f58107180105562a5818f0052116499a8154934f0d7c375c18f0ee5152e93884ad84a25d021f5c5c312f218520aac1c906be24fc3db87710ee6170c4e5882d244248fc0aa806b027e04cc04d8195013a0bde0d78157142905564d387b706be0554af6825506320bdc1b581c90236026c06281bb1bd21e3c20186eb1efe15349ee42f782aa1edcaaa835f127e00a43ca879b0ca6397487486510c9a193c2a6801b0632046c0e48183013a026c35c83eb07de54ec7bb415586be24fc0aa879b0ca63974328864f05ee062c0c1809d0136574c03580c5249d0bde1af893f21d21934327801b1cba15343288653054e4d0c146818b030633bc34c93dd04c2096406282f70bc505563db835f127e055403d8677244227dc0c780b50a9a5d0c7bf415582aa15349a787b72aaa0d7c01481c90a96164c30385c31e5a3dfc3c78793095a4bc408d950d05be5cfc0a444ad8b262f6403594e9228212b47bb4bd98b265cfc24296bd1eed152e0aa854d269e1edcaaa835f0052152c5ec87b706be24fc0149555269e05542a6854b17421c5c5b54bd98f6e24fc5d0801b0c29152e2cd86010bb6177c2ee806b2e7e12147bb4155a69e1edcaaa835f127e1dcc94984030ee2170c486882d247e01ac2d48a1107ce5d4a014c7b902aa0064014854b0e2e1afc5c3c6bb13fd152e0aa854b0f721dac014893180321cc641695a080534b740aa89310afe1ee42a58bd900521dcc3b5835f0f261cc4099933a904b38ac03547318a964b742bf8f5502aa00a43b9835f0f721dac3988ba712621e4c91987352716244c5ec85a5030238bc99e8e031cee046c148c56713dd0256148819a80532094270854b25ba) (q (ReplayFast.packedGroup 6 0x13740ad81c906d24c9c2cd8d19265e1394271811104ca1d04b298b0c80e7072427284dd09c604440ce82650332056c1b4816b032a2e9c9c9834506ba01cc19481551a324c9c9978e0682ab16940e48ba709c61374272816b00320adc8d18a050b325b243128ddf28f23a140aa42b78b4a0064a0d96db18022c2402389432b822e2a039d39300e60adc65e81c4856f5154b4d879123461082039d39306d2006468c93272b6e163c2cc859b0cb201cc9b291a32ae239dca2a803f160a4e149ea8a0684cb056c1b4848319de09945d3848124321d047a892d50b364c9c55b426589060da4ae6854f09e20d0c21281c5264e0fbc2cc8115283507162108b250845067608884e309ba13940e2848304ca0674875426589062e9c2d2848107561d047a88ab725a9067608881c504ca06d426e84e3090633bc2728a7302b60da418d81c90dea57341a1832f125a0672132c4dd09c6120c0ad8369039200648c88de724ce59747a8859b0b262adc0c990a4838b1394539819909c6056c1b481c90dea07148b88cbb232209940ca95a525f2153c5ef91ff07a509961b4815b2322064c1a293931cde1dea0e2c4e514e604440cc84e309ba0da40e481b5038a0d7413285a522e60eac01f907f1cde1c6c73b8ad484cb04440c981c5836a138c272815b06d207240ca95a52a9a1ae497c803f0a9e41fc39b8bdf056e399a088c4e309ba13940ad81c900320d6404d819521d6027424189c51bde0444ad292f90a9e1cdc95d80c523ba1c6c83f4111803207241ac809b013a27146f784dd09c6056c0ca84e521d6120c0cc83690dea0714088854f0e823494b298e6723fe044c58483d28223056c3da85450e6e57d408841c58f121e4420f8cb113e21db20ccc4e309ba13940ad81c900321c74385819906b22eac04d819521d602742a78483138a349497c91951bde09f420f91ac8333138c0ad81c906d21374957871709ca0c6c37a819926ce29cc0ceceb5202a3fa42de849d007633dc83a8fb3090640320ccc71d02b607241b484dd255e1c5c39184e502d64dbc0aa9145033229cc8958b0883333ad480a8fe91e4254b487787ed2c6d05560358b091d6a3fdc7e38e4b202a3fa47b589c90066014c24e82311e5d054e3dd83691e5a1d7435d86bf0e0e577a089c1c902b61eec1b484e309ca006404d809d235627142168dab1845044646d842080e754f4a82406f8c5652344e98a01066a50ea011ca27088a008c580802909c22c1c57d853107121394365960d2a89008e0378023160e1534132402380e601bc5138445038a14942b788b7114a22ec45084e3000e135c57e86d900462bfc2a1826480e701bc03980cb89c6001a039ca27088a149403783730222036c0b5848901f61f9c446807302aa11c2039ca27088a14940378373022225444a680cb00e50446231816b091203ec3f3888d144e071457f9153142e0ba42b2868d068a49f458340cb822606740d087ab01b605ac24480fb0fde23b43f38445038a15bc45e87e1116e229445d88f702220e2c3e183d701964b3c1e1944d2731044625e81110db21eac2b788bb11ee21d424483c7079217c403683cb2b021c0456840738db201bc1b980db08c605ac24480fb0fce289c22281c50a4a15bc45d88a11186042c2ad8951129a130c1cb80730aca2bfc0a981990ae901ce5138445038a14942b788bb11421b6426187ab02d601bc244837301f61f9c44688f7072a454c9cc83b500e50e565838a27088a0714292856f1176228436c84c3072a0e5c037837301b605ac24480fb0fce22e444088c30ab625444a6846902a601cc35688c507aa18cc1ff415387161f0c05681530ff50f2e2b788bb114222dc452802308d21ca443a819d097a267450683c707aa1734462426582d612241b980fb0e222024513844509c22c040e285250ade22ec450810b03920f2c13284a7033242fa132cd3509ae2bf4271800702d6122407d871110121f9c419880f021607244a784b92196118c87782652ab63cf45798057285a3df481782ed2c2e27d457143cb89ae2bf427180070db2289c22281c50ade22ec47b88a12dfe12fc3d58afd0d4e4e64a1383b5060a4bd4579947912424edc7a24373944e11142708b01038a14942b788bb11ee228408584e309ae0dcc0038afd0d4e12c43d59399284e3b541da83c3060a3b7c97a8e1b12422bca1b9c4e106e60c14b3f4373944e11142708b0109c6001ca6188bb1142135c57e86d9021607241e6806d02620f2c1b9839112424bd457943739602289c2228ef108b20dcc575836d01861f1c46e96b103750f2e5138007088a01b4a6188bb10ea071457e81c90bda584c6fe8e0f07962be468e837315d6030cb3887c6879b042c0e48ad128f24f9c915811109860e4470e861720fa01aa0ccc06f0216289c2228525033212c476a41998d4e118c0378489144e11140e285250ade22e444088bb11ee22dc2ad816b12a2253407d80db0fce223403986c10aca001c57f87ab02aa11c49cc86d90bde17c4462872d07aa231c30e83fe80e705ac037848901f61f9c06d8a27088a14940e28b0700e61a3493e834505d22bfc0aac469299d01ce3d2888d0ade22ec43a8951129a11c42398729033218cc31d88c50dba0e541e385cd141901be57d806f000e055423184dd15fa119457f856500e505560378007144e) (ReplayFast.packedGroup 6 0x4d67d28e3d076e3e82091d52f2e2e5b72070c12305f5032e1fe8d50804304fc09e80cb030a05ec010932323de006419794491e9a113433740cb814a008609f80cb008a305c25a80208197008419e832f21ca042c09a825f175611c2010c0cb07fe0a940108fe101c2063c3b98fdd22ba29846068ba3089635ba070c04500320a94150833d00423f8413280e11fc63ebc7c583ff01ea057c0a8810f01ce3f6c0b98491239d05ce5e38a5517e62a7c19087b12b96070c0b94151854a0ffc197801921161384584815108be3f620afc32f008a080a070cfbf03d64904070815f286e138c25982b722ba3f72132c33d03d60a841528019008a0d1c13280e5067a0cbc022933f05be0e5c4ab434781ca01141e44021867a0a841528045004203941a383c9a72a026c734842d07990d1e01082a5065e01141e480e5067a01141a3933f05be4f6404d8956868f0cf40f582a1054a0064022826584ca05ec04d8e692d164c649e84265867a07ac15082a500320cbc0228265040706940d6970680430cf40f582a1054a006410183472dfa349492080e102be50dc271848909c212cc15b80212bb10d1e1528347083e042c9ec441f865e01141e4d5a325ad0d1e1528347178e0d2c1a48bf70dd62a7a1a3c2a107923e6c8148fbb083e0d1c18e834317a21d3c81043c9854a0a8414783c91f3a3ef418e84650ee624ac1a1904288cb4f645e8818f0ea2408a1e4c2a507fe0a8400c832f008a1d341a393d914c22f44606818f02f62ae422580e721160c8c600845a868f0a943b9818f068d080e7c48fcf1fa23eb43a681cf0912057c2328773068611a20afc0c70675032e19e81eb05420a940228c0b0942122425f80cb1f123f3c10186a51fa2083c0e7815f1f59080e25b8fcb07fa3f02065c4bf054a0a84250849f067a302c0f58019008a12f4107815f04064f6406586bd020a5652065c045054a0cf41508c0b094212f4107815f048a091c25f84890802032c71f415fa2c63e4c99f40cb8942057c41088670912032c4878ff282bf0cf402282a103d6128425e8211041e091c25f82a5093e2374154828f003213047cd9025205223fc37b9009000e023c85383c9005e057c9ec44c1867a011415084a1097a083c12382a5093e0aa414780190982032c7cc89e10c42020c13844c19f3a23fc493900a8197128437b80ca897f0a9415084a1067a0aa41478019008a3f847c58621097a091c122820f1fbe390c25f82710106278225fc4891042219c48791ce897b041443e44a189420cf21e4c019065e272c1e48c1b1256128e32b8fe68943006439c832f02f6061404d866f07de26a224fc185031e0114b458bbf10f911c638b86ca88d33e247e78fad1f823f2424881ce88cf1d347e7446581a62f4219ec13f067910067dc90251f32073c813433d865e011419e80e52786163c20089db21160cf402280e5054a0a8493993c30b260b74216811b065e0694b834401867a011407282a5054249cc9e1859305ba10b40878d2524e20f2c8e383ff17024cbc8c68401140654c427084b32bc65994b9a938f158a1d3c4918d6b174510b6022809b26d643944f9433d808a497c1e582a5238e0ffc150842d236a1394271812d02720cf48ee84651c863efc7ef94b7047a3fea232c019065e36f474793ad27b206bc98383ef0cdd10b61e582a5238e0ffc150832f025a04e46de8401085a1194b17877288cb4f64b3c90e524763474acb442da38e0cec7a896fd2482031ca9889b1091238fc03a95e2883f406c2488ff08803390c7df8fdf1fc608f437b8b49146644cc3d892ef2b662bc446e8b328407080c05f890487ff04fc1978045026a01ac87292d687ab501496f43cd92ae0b7a1e5c32f026909961a082650e761b421e4c4031cba274a1e3c32f24450e5e0449376872b1e1c3c78795139d0e2e0c7837389660d1e65093da865f34d4197892b1aae0fcc69f4343831e01148a8432f9a6a35341fe8d568637469c98d92d4861350c414642b7800e0c245e040c786d206940d7815b018d099619d90bb05a606762d5821514210646a7085c30d2e27620aac15507262fe46638bc882ab294c5f395f11789054e5ae8b5f146e2d645b4877916c5044e0898b6d068e2f42089c74506a65172088c35902bd0246048934c815f144c28f8b468047008c57b407382b60da400c84e509ba138c03981030212422c4af8c01015e064487595a509064be42a787b517be054cb508061265e2b9a057c07306d204b444e84e5003201cc081815b06d2422c0848c0114e611644af813f025a04f426e81c906b22754717932f00d6018c08880af0f22197c368833e815f0d640ad90d92d0602ba088c4dd09c633b427287850e261c741a08e6f0542290c74440af86b20da486c879d2dfa4a5c71b8257015d01ce272807308c2116436a836902b601cc2728459022245c405e945309ca01cc22c84610ca2056c0e4835902260652088c07309ca11840358c230232139403984610392138ca3c81111b5a57bc11241118f76180437192532e365412039c4e309ba13940e48111033a0994039815519de153c9668199a5ca4d9a0aac4e309ca01cc0e48111033a05540cc854f0e82137413292f9156e064c9b5419982b60d742a28bdf2bea07120aac07309c61374272815b06d207240aa854f0f6a1cdcab94155833a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a493c91fb0462243c43188d7078608d44268357250225f48f78f73295e3d7c147874d0c4248c42fa9618909b08a43d2927890971a5c9354231891208cc118959724f2212c570849d09260d5c42688c2909708cc4258231847a08c47b848c398aa4062426c6971a3d08ce93c8229046639543d2c047276908ce93c823315c2011c11492791c663944722849d03a607d40f785911ca60a8471d862107f20fcc1fe8e4b1c92393c9ff87a51c9a391c3428540846738cc7288233109704fcacb433d867a50f21abce552ad23dd2139c31d0b761d4431083571096213440d880904e6000c0f3468f894a587a18fc1af082a0c7a109c9ed04261a3a45cc0e51cfd07169b38ce5038922b632893672ded113605485c522ce1774123844d18823464b33923f2282371433984cb251201bc43648a99e5a475a3decb5d06a22a6a3cdca9706aa2f023c6c27513ad10fe21f8c4f08a2309a21fc43f0f1917e632885f92db51e3621c8c328e5b1ef42c143c5878a4d6a358c14727091a3e13e827b27a11a2e1ad90a282c701f403f81628cc71c64a70436da68655221b5d0111f8e32ac80a4369a022173c7fb432f8452332493c42aba98e11820ebc5bf0e5902d62dd8996815302a41b4836b1a6a22b405a8d310d6222e4697832f11520b946598d111176356c7068d33063a2ed205ac147016a22e445685ed065e029469386b102d6529205ac30518de02a445685d11a6a16cc2f6837b06d21e6c3c6836d065e22a435880b5196634446978147054a036463f8d570cee34cc02882350c420c7434581d71736293c5e6868f0556070c331890b2ac522b6a1488c301520da41b5832f11521ac405a8d111a5e22b418e8c971a61230e4618d3291530cbc45448c580fa01fc01748c3865e230c6a948ad84a222b2461c907016922ee24e807091730cbc05a48ad86d64a92452c69726d9228626296548e2706bc0ae8aa28c4715dc25893a3082e188c27387170e2619dc0424623896215dc23284c52746105c26588a10c4610642309081281a2294035813f016a459c74148a58f1a04f405a93150ced22869d78cb6913b1d743b18c189137177c55e4881898a31da43bc7b12b3121d637b823d16a5200625897028ff719cc338939a8fdb0dec02983b72c991e0e26287828fd7023c20880a108b2072c1f147a5882246b23cbc4a508d11e4e72c8e568f071294b6080252c81175606d85d48efb28ac2198b1c87670ecc1e08edc87670ecc70c477ba8a2566a2f8c25125790df61be88ce8bcb5c9c30485e50be11de600384e516111c062bb81930e011db64e587708e83236448a46d98b76225c446880d11d21b640f342018b760802049c09318020f9239dc2e328591ce60b580fa8e5b00e487793c52be6202a394c23727891b76050934301491b6631e958081f303e41f9887689e703643438d9a852b549461141cf8a9a1514a9d41b781f20fcc7f740f9a1625a9c87683fd21f21b74774803b0aee06dc0b58193212a03e47a782971bca200c40587c50fde58dc07d80f7220212241c48493001a0354879958f0d2e31dca2c84f326e612ec869839d080e4e8a07cc16b003242c402391ff1f4e073c88084b123fe3e9c14a86210aee42c436e8ee9007616e49d184610cc2194436c90f30926036c07c87eb11ae18fc3a295a119611b662e384b10d2e598433b41cf832642540b586dd1dd200ec2dc8ddb093a1d340e78d63206e43cc9d180f10d46129460086d8836f42c41fe90f92d4e43b436e8ee90b7202946508729051e15dc6ed81b72202127447c8903101643cc9d184610fde129432892950ab203643db89011baa40da0dbc577096239942a887630eba379440587ef0e5a38e487984f5036d1cb625885771bb60e249d18461252a194406d892d0f3a43cc26384e68e533d3c02380a1011606de2bb93a3036e1182380c7691cc91b760c780451bb64b5a36cc18b099246ba35bc5b70d0a1254b368897111a203447486b711f10a56147829528e242520dcc32f1d1d02460dc8090814f0cbc05346d5865e45320eec1dd1ae91b462d995268587030c16146b98f2e5cea356c32f11390cde3c9833689a3069c26845ef8f7217ba352c1171bd102f605e95e68d430184731468d8f2652e232fc045013e06141978e8084ff09fc052421b86d6086a32cce29265518ee3b290ae8c671c5cb80461d86d2559a19bc6a1066d17e62ee90568be324fc5d044d1836a1342210c4550ca21efc2108427130e06e405e869b296212942638cf28bdf1cd4a9c45cd975615be3db94c48a4b568400c87b70ed61af44ff451397ee51d45ea4287850e0a2ca0f8c4889df5ca427344ed818a27a2267d149160d130e89b85ab042a0b72260c82b055912fe7df8fdf04723c6225ec7ad0f66310a25bcf332b8e3b2a250c65922b206a40d784210bba17a488482592e9d127e32c9159035206bc88481472e9e196421085e90bba0962234d3ff09e21684b4a8485288203aa232c411274511362e28800885b137c30b441f882211621ffc08f003200fcb1889c5235d0f3601f948e80cb07e4054940500c201948d743c9835e44e4a0d439784b23064a8d4347a7b20eea190c4cf02622904a5642fb8e2e4e6a15fc1b505fe4b4a132c10b0149080e0918ae882e70cbcba5415fa5120afc96e822682a3432474a83b721c1) (ReplayFast.packedGroup 6 0x10263dc9657078a16043c48019081212fc23c84c529ea00fc4e4874714ce30cc2259012897f02a425492672432120c0558ca102d6072c1a28a5527aa2fcc9d58451140d10263dc965725d2102425496c688134ba43c4801908f21314a7a80452d8d0f1622a9447130e0d86a0293cc866f02a43db87351af10cb6054801922f22434b8642d3881a595a117c51b26fa147462e852f18b1086e7c78bd4842f06d4a9a41ff8152312414641c78aee40820aac19d02aa1c942938305062e13940e396c52dad071e118920116125b542309011078a392a0aac71b01521afc3da801909ba05540e3879d13a654f439b884925ca53dc118917f237208520e3c4e5003227c435f86bb13be055426e81c70b3207fc693825883ff44c422f91b91dc608ba0e3c4e5003227c4898845f0d7e1aec4ef815509ba006c3138d27038e250c11741c784b2055605486bb0d7e1ed40ce801902aa1e444ef85a522f905560548019033a1ed435f86bb03fe137468c84e50d822d143ce953d1a761cd439b8217042246e4b52845f22623fdc561850d02aa071a10bd4f7042e087c169807f04350b4e054915504c2050c09e81311b7a4fb210bc013042e01740fa87a1042b449c56941ff81520b6ca8f8737003e1e744ef917c833b0d84997801905a60c54373833709ba346427287250d7e493434c86f503fe08540ce8b450caa117c898821b261a0f4a10dcd2704c107fe1968361265e0b4c18a86e7066e1c9435f924d0d32006426e8d19043613943da88cb03fe006c5a287f70caa189c3d0845f224e427c56c41ff8032306439b91cd1bfe005c012973f2e4607fa1b0c2d3062a0cdc3da92770ced0cde054801905a60cb499786e70bbe0cdc416890d18350cde16984e3065a49341b083372b761c5c05491d90f6a43a4a8691fc86c31ed439b8d990e2e43a219bc32d09ca2c249a542d3866e1c5c19b924d05a637fc00b81f7065a044c8e68eaf062a0b8c37a8fbf1fbe3c6425f8408866f0cb41698113249a476426e932f062a1bd419b86c31f7e3f7c7f18fdb1c8634642d8823d26aa3f5475783bd00a645bc8e493970062164c8aa8f18866f493499782d30e3a0cdc26e8d1906c20cb408983151f7e3c647ea8e431fa6014c1db8a5e866f02a4126973f05be375488d89a285a701cc79a82d3066e4cbc94286c3a65e0cb4926831505c61bd426e84e32c2e120c68c84bf10890cde19680731e6a139499784dd09c63f4c7218d191a86492a169d24d05a64a9c2e186c30b8e16b419680731e6a4cbc92683150dea13742418d19066e389c7ef8fd31e323f54721803d22dd0cde09e8874865b0cb40398367062a4cbc19b8361129e46f21b0c24703e10cb619b83610f0a1e44196436182364cbc18a86e706c60d840e496171846513c3da95da866f253408d932f249a0ca489e92d91b460d8c0e48337258125364a6894fa49a1a6461f8073014925364a68315237a0d9c0398362929b02a491084e30e3a493426e848309ca0cb415591fd17e22d843f28942865b02a49268d99065a2e9c6ea4409861e00e420448759fb63abc7e984bf02023c62422cfbf1fc63f7c7ea8fdb061e16c4420884511a223bc43a86b51c8604f47574923838602cc97389889243102c567859c92173c9c14b902490db02a4436414181520504aa448c38e323d8200ac0151185241e932965e920b006405d8f7b20fd236e05481c922d1233e272845891870094a4d487da1ca4baa431c9e513f5213605487b72bc219da38ac01705a2593a2f2c0a90c0600643db890d0bc91abe39b93c08c534bc42b341b3815211ec208826908b218a48c884cb0afa06ca134c41104d115ce2b981b7204915ce7f7902501523c9c118822907fa407c032808f08f624ac27b8cc31d7613a427c84f1203256a435b9027046a1e848f387150f3a1d8c2b99699260d15ce7538fb90e92501a11ac03f084508ce22c82ab085108c611889bd0462051c11993290462010c11482352e7e4fc44264235846608a411881cd008600642d4973f010227144af823510f908ce118822924060a9411944238152050c6d54233815208c4021823310c608a4010830b1552230c35785732b5e02047fe8059028645c446788db02b658c421148db815208c4114804301020164ad78ffd00325cfc010830b0d5e2c6c6d588cf084653d479b953f27b1233e42684e1161647f489448c78152050c0988dab02b65c1a461c0a9045208c402188630ae600642d4973f08b611844e28c012a9200a401091af2e5a048c2708bb318c629dc4d58c36909b117c89886ae8ae708c401082330086218c18588c3109a1a8c2b948c3846608a44318a0f0462010c010830b01020164ad788a3231a2aa468e80a9046208a4b9f8fcd1ec63f447e08ead1f9e3e247e181d30c4215041fe86810d0a3f2c1708fc922e2059c252953a90c708a49db8230861708a4118830b1fa23f047568fad132656bca89484d81521224118804304520064b9f808100b2218c426917090c7171cb3089fe909b12242b996bb2b351006168807306310d5e0549172867b0b8c8c94235955234e41508d47262108ce0a38231815249e4114823323f608c411a928112fa011c9e19025295e4ed42c88593080206dc1fe83f9235a468c80f929f082a3494b73944105bd08d693c8229046a0cf457042358466)) (q (ReplayFast.packedGroup 6 0x3d0c5b189dd0e0a00bc06a847d099210541e4901c8993561c63f8f388793105423d84fd08b6267428d8c3523e60834a5643c5974e0d8cac19393234e51a4562424989b613942708029039200641e28131028e0f2429f815d25f61c143c38785007e2534455802f0a1211f4124906d2e4254dc2b38445216e0ada1e4c4e109ca00a436584e507920f140e48131129a1324b3d8506899300a427084e509b603e41e28147039204c401f894d0992120423f973f0b42255c1f382d72e42159c86b960d056d132601484e109ca12a407c83c91ffa12821e2c3c507921394264967b17f50f1627084c907921394b3d853f02ba4bec3c2954b0a120f148d644c9879203e425484db09ca1384014816b0032132429f815d03964bec1a287851cde552c284808f0a320274b918305000e2f845eb8bd516ca23d228cc4830c722e9c63b8a06899313942708029099235f45fd44c989b61384264848108fe00942d0850787ce4272264c3c901f212a427284e1005239bc250d60f205247f43a3443f8f32530424043c98f7e511c33d912b138504666d6806a822f1bdc31889ac81f300a407c857709b6072429f8579022e04640d8c41d2139046627081c909b604644f980f90af200a42729501156e34640c384a913122774839806b23fa097c2814119830603e208bcbd10752232c0ad91e481f3136c0e4811901f206bc20c8bd081f3136c08c82690afa12a427284e10052072407c81bb141e27cc0ca811708aa105ca808345158a39dc2838c5c81f304642be84db0052056c0ae80f90752479446540f9823215f426d802902b60574568841708aa12a40d681c900be0524270826909ca03e436384e109b607244be84a91cee0c1421584e500522a5c52a819b275a001c5a18bf281f3046420b8455095206b40e4857d09b600a40ad815d15a2017c0a484e112fa09a4272859323c62b3c18886cb28ca39dc56b80f8823306c425484db03920464098805f27f635242cc83c90376065420e803f09420a941ab41b1860a07242c187890f3e490c26d8d1909521394270802909920fbc031815d12fa06c48ac95b7227235f473b8a55173e02c46378445089630ca0d8c4e10992018c26d81c907de05744be85a502660c142c187870f3e490c68c84a909ca00a41d4858f0b3654040d88e77105229544f1843f10ad132626d83ab075e16641e484db075604cc0e481bb083a0fb208cc1c90b061e1425484db09c2052483f922b0232523486a85990b36506c2648509234512a60bd818f0392042408189e512be0064600813f027a04b444581c909b6238400c84e1020604244f284a909ca04fc09e812d2486160cb3d87870f0a14240c6802106ae4394b8590bb1246388428c49238042439412e48e18032040c08489e501260fb400c8103021227944af8c01027e04f409681c91117116c03589bd133912a6254904f0b42024a42bcb9f14aa26e442c8857111623844918929189e4cb462d492398c6248c6284c7f80724c92637c1c32b912f9e00c895f04ee2f9a484cb6117ee2fbc4848be298bb2fdc5f78a5527aa3b8262ac5812c25312601f8183110530d63df867681f303e48124c1b803201fc03e88da982f006420c805f11b52f9e4e281ba97a30fbc1d54bcf8a361cd41f04bcda4362f263db8ae88bd7100c2f5876c978b299c9ba8c34864b05341924bb59c823c5c7e880350b7e4b440f28fc91012464c46c95508cb7196c4084bb3883a2772389c6a70ee502a6054871288d302a4234428781520a1a3fdc0a90ff51e5e0548796974302a48c7406f815201ba1cac0a907290bee05482fa82bf02a40af43ff81520ffa5cdc0a925ad273605489cc971702a46244b81815239aa3d7c0a90f5d2d8e054974e96bf02a482a4b5381524d1a471c0a911c52d260549174968b02a483e469581521a522f0c0a90bc10cae054832a966b02a47644b3381525cca264c0a909910cd60548334965302a49f54b1b815254aa585c0a92a992c1605495d295fb02a4b8341878152061a0bfc0a902fd03a605480e88cb302a432c49998152266257cc0a92a192bce054953c95e302a4b824aef81524e2a574c0a9209918ee054863a8c6702a43194ae7815246ba571c0a91651134605484d095c302a45774ad581525baa568c0a92a1d2b3e0549078958b02a49954abd81525b9a55bc0a9255d2aa605494b0954702a49334a9781524ac2460c0a9118129de054923c87c302a41f0473d81521cf2521c0a92ac928ce05492908d8f02a43634a0f81524642506c0a924c527ee054939c93e702a499349e9815249fa4f2c0a921152776054917093af02a498149d381524c4a4e7c0a92101272e054919a937b02a47a649b181523de24d5c0a923b50fbe05483ee913f02a444f492d815224b24d4c0a91c6926760548e2e932f02a47014989815232ea142c0a9050925f60548de692a302a46ea494f8152370a4a6c0a91b791a6e054869a921b02a46dc48cb815236ba441c0a91b5521d60548882909302a46c74845815235e21bfc0a906fd15a605485688f3b02a46b640eb815203aa386c0a913b91c160548d208d8702a448646558152465a2c0c0a90e1914be05489d28a4f02a4382451d81522cd228dc0a90f3906ee05481ba8a1b02a4934445388a64ae2204cc270866299a1e2c3c52d26102225fc0a92311) (q (ReplayFast.packedGroup 6 0x18e46e883ef10e62034115929b19f918e61a180190b0615742ad94671a2e017c6fe84b92ad618e2289cd5d00760ff41a184a91ba2051c6c6851310af37ec1d587988f970eac66247c987fa335a3e3c3fd19ae0f2c653479987e237823c2d63d19c51b1e1db839d22ee3b4a35bcdd90756372232dcc9f07fa329a30cc08f011a18622c1c5831a6d184e47c8ce28b070e2c1a185830d8e184c047846509ee196c63a83b71981196e1a1847b0aee35742ae849d0cb61e141da83b71946329c64d886d2cda1adc4478c7922be17141f7933318f51e161a184651aba15746e887852cda1adc4468ce711d2011c6fa8d9503262222309c6c70b060d0c2bb8d5d0aba1e641f98c95198a0edc1e1849d1b8237742ee87c71bae59b435b888d19d623a40ec85c5089a459c6fa806b1b2e47d430947c78abe156c25284c518ad1e6636383430b064e8c66b8de1194e0edc1e18dd11c1610642ee948d15ce35742ae9405014a4f341478dfb2cda225c448880d10f623e40438cfd23fe34aa363c34307fe35041f98d588b070d0c2bb8d5d0abe156c2c183ff1872135c618849d0f31160e1a185771aba157c2ad86c70f921f1c3c284651872160c26283f31bf51f1e6ae86c70f920d0c2bb87cb0f8e1e5c66547c7893a3b4c32d87c710bd1f2e6ae86c70f920d0c2bb8799093a3b4cb23885f094a1f1e3e2839d19351e6666b83f319891e161a185771aba33046e38dd1093a196c1f98dc08d8f00dc01d8c7487ff58c41ff8095082a116232dc55d0ab612942788c588687357432d86c70f0a25944bd849d068626123c2c49112f51b1e4bd865b1aba25a4363896b0f3225943c283f312ce4ffc2d08ca10d1d1e662ae83f30d6e259c49589848d8f196c4b48d5d008e1e644b286c7130a063c5cd47998f0a011c1f993e112cd1e160b5818f03262614321874d1b2625bc252969d07e6259a3a3c3f32c62259a363c0472c6622341f988e912ce37d40478643054a45ea32dc96912e60ff44bd463989b63162318c13f1afd0fbe2b0855f29510eae26284110756300c3e5857f07dd186668d80871b51163e6db83bd1919160e2af855b0f9258fc61c453f8b7a165490b88610b124582289d6330d0a22344748d008a0704f464f44fd898a09a2254c3b50b2a12868bb940088fb2034459443f887e31e411e8cf8887f08e411b8ca28837125c24e8cce87930ed4a0043c5882a27721cec5610abe014c1db839c85ab08c494d822903920b5401f818111050b56118822903921864153809d1106056ca9196872c2618ac43642499a8e2af207cc15d012a07249d08f77075e107443a40e996120daa04ac2490392138426d857d078a10fc25484e5005202543659214812b00a425480f90492072427084db0afa0f1421f82d508aa03a41e49509023615dc04a8c1b23960d1462e4095812a00a425480f90492072427084db0afa0f1421f82d508aa03a41e49509013a108c45588c700ba5c2c91d879528550f2626d84e509c20c140a383110c2e1b2c90a930708f903a604a824905aa11540e484e109b615f41e2843f0aee03e425484e50032027404d834d138a1f1c1e4814701d2472c60d9587222e140a074c09d152e06041ac80e92d450f2607c84e5079209221a6d1a30b32144a04ac24905aa115401481c909c2136c2be83c5087e03e425484e5012a046c4a694531482185c3659307094102562d282d5049214fc20d80950262306c455409584920b5422a84e509b603e42be83c509fa0724270843f095215dc29f95532b0e445c2d29503012a011c1ab81332592140a04ac24905aa115427284db01f215f41e284fd0392138421f84a90aee14fcaa99587222e1694a81809504ae140a04ac24905aa115427284db01f215f41e284fd0392138421f84a90aee14fcaa99587222e538c20d802908560c140998def152e02541a68b8f147e2d0c5c6453f81f20b54990824928a613941e4c029095215dc27083c88a27468c91b8aee89fb030c3e38cbd23462bbc32d923685ab006416a824908b613f432981c909ca136c2be83c50a262044789853f26ba046c46d8def20e64984b09809d276114fe22d8653005249845a2923f081a056c8f194ad0a35144e124845b09fa15f493084db049215f40e484e1078a10fc25480290d2a485428945198b22168452189fe8a271384124857d08b613f416a8f13132215dc1e291b709ca159c930824b13dd11f6b07847c89fb138427e82490302056c2bb83c5095207248db84db0afa10fc27280290d964854284c19b0a0f2f1c1a58bf689fb0b541248577078a12a40e491b708b6138426d857d087e139401489dd131241cc08c9501242a0a4216ac2490aee0f1425481c909c2136c2be843f01f2139401481b5129a0b5406286cb242a144a16ac4a9049215dc8e581c909c2116c26d857d078a10fc272802905aa0d14365921512110b5605f8653095209242bb81c9035e06d44a691cb09c2136c2be83c5087e006404e8359054600bc5c0926123e61a9416a928524a2241221fc97d15e2106c22d8653087d0f16124857701f212a427284e100520f140a383c98d965cb428943c5849212a40e5802907920f1223ecbc518590f162bb857d09b613841e243c989c200a427286cb049215dc0e4815d0952072c2be84db02d60064147809d01360a941519723138a) (ReplayFast.packedGroup 6 0x79220dc0410b86382c0db83fd073b11a470041e58082171c2c884a70d2e00241e488730f8a203442f839d19fa4e0420d8de1011e468c8d681e509fe105424c84bf19ae0614975441b810e34ac0468de5051e4c24a298ca6873b0f24439880d0082171c00483f307fa07946ec8ceb0e02365c167c2971bc907961e488730fb601042e38591094e002423491a3235a33d427f8415007a27744a9865a801300144bd8965001216444b483f312ce0ff49ff8972801300144b2897b059e25dc00483b5073a25d2004c2cf12ee07943e288cd000a25944bd839d12ea173c1d192050dea00221d1c229249e08c2004c041094e4fdc4b48041094e1a5c1f98008873b0104253871727ee25a41f9874712ce2eac1e642cf808200144b284a712f60e442ae855b076e0b3c4ba871727ee25a41f9896707fa023c4b9875d0ec613c44a78c3b08420f8a167c97b073a1f1446683b7008200144b284a70d2e173c6e78041047608f44b5884b12d907964bd804107de0f24318400992ce0ff4047897309e2106c6794005800a01040f28cbf096a00220f2c1e5000a036cb108897111e1fc48af83ef1a0615842af82cf1b6e173c00083a2859f01042e18717272257ec91f8c8d1b7635fc1238ce30b761ca2115c2cf03cd07960028489001232fc4bd848f1b6607946b2857701b615842af822b19c60b3c1a1803903ce31fc401816b0f8a21ac446861908ea55242c48c8d00a60e8a1a1c5bb1b750b3e020897b0e02364414b8dba8457010434c855f0ab6171c36684dd17f10796002804112f612240048cbf091e36cc3808d9101b61a4423e889710722034167831d1a3636ec8ff8ce3007216ec8c24009800a118c1c8838b001211f444b888f101a457c2b0855f027a04fc0108c8d1afe338c0298237006a0e8c2c281e480130114020855d0abe156c6b28009239a4e542e99393012a31920efcc11195d0016002848b0926122423181df08fa225c447880d22be184a0efc391196a01042b0855d0abe01141c58d7303be002407291cd0952174c9c98c0118a50036020896f117225ca002c00510be21a43e2888d101a58843094005808215842ae855f06865884237846d001e0014006858b0b0e1624340838f07460ed41db886f10f60f6c1158c752b9e328a115c13d130a33141ff822a8687225c447880d22be0d0c309c3c907de01043099635272204f4657461387de0e7463d8c750c26328c1da81068c2701042e18717266248fc6538c79045200f4aba4343911e457c1f7839d112e203402083430c26328c63d85c30e2e177c91f8ca70c1e08a425685b9279e31e2309c343111e457c1f780410c2618c64b8939112e9184e1a1888f22be0fbc44b880d0c263434b0b805d19f222ac2e08229279d184e1f792851a1e0fcc1fe8d0507fe01041ce83ef193e4e4468545838926588229cc4c70a35140e1da8e0a862715842ae855f0ab6319422a8c528427157c2ad8c390abe156c1c48c56818f473434c800903be171c8e38d7b009257e406392db0626084c90544a995664e52250c5c30ce6149c246c8450c29041ea008107194511f634880df08e911364f8892c8837131c3b18aa886870ed425093b8826f188c020412b814204ac09b894c820f15842af961c80830d0c6ae85830082041c20d8dbb1b66126c2468cbf1b620084671844d10061bc4318444d8f8a11341fa8da8889b039c022948f124e13f44ea8da707de340a20dc1070082160c1a18d5d092e124420d8e051be6008467a844d10061f141ce83f30d6d1136378813f1b0d041e2c18107089a008428184a907fa1e640228d5d0aba156ca478927051e05ac0c68da10e9e14e423e8de48953160c0838041089a008428180451aba38141f98dd9291e249c147818d1b3a47444018815111a0edc254444d8b06041c0208d5d04561134363888d0953144cb19834309520ff442b44a9868638146f983f309fa3762226c583020e010401b8d5d0b7a01b400c83430fce200c42f890f071e0edc25485030a2618e47028e0107e611348b386131bb118e6020810700da00641a183fd07e2382c48e8de1089a184e0358c988a2737241fe8dd08a0733d41fe8cfc895323e4147963901f508ae3e48cce820f160c6ae855d0ab636ec6d9874b07ea36a40478107100622bc29c816b124e02840528cbf008e0a3c30941079aba36ec2c18db307ea36a4047874b0aba156c115853902d6249c05080a5197e041c023828f11de338c40688f8845735746dd85831b660fd46d48041116622c440688ed020e0084493818d0f09041e6ae888d2c6636c43e283431b76160c6d983f51b52010465f810709fa369a083c5610abe014c1d185891d19010600c8583068635742ae855b020e36ec6d98c8d0e9608ac1fa8da9011e0f34a0b9631051e369c0b580410a7232fc45788b30f8a20341f788f91a06585c67140418aba156c0b5817b030a14e438288af10d6223430c9633008236c2115c107191a160c6d98d5d093658b2083c5831aba041c24b85030835041e00c85831aba08ac7028c9f0952333c1f98dd9011e249c0c6817b030a1dcc6ce870d0e9a041c5fb44a98b0638141a18d5d00760fcc6ec808f079a505c1478dc9095238049428d0b07de21cc40688f9253633d2115c7c707fa329c6ae83fd0a26382c9428d0f007e03d42de81471b1a)))) (q (q (ReplayFast.packedGroup 6 0x77c02080051b9212c41c583f4800b000c0068d811b9a077c1e1822b19ce0014660849919490016001800d0082021c0ef896300da1aac00c83f11b82023c0024087800600346e681df078608ac673823b1b8e118c11c848b19824c2c022828f291d00360ef822b010e09744b5897512da25ec00683a512ca122c78443a592f601044528421130a035424c9386801b09744ba81df12f608ac4b585b5010e01b4b218e2d008200344b288a508420ed44c2400d8472261400696ff281e11f212ec41b0792021c0ef806d045601042b08137074a11a47008d891bee10fc949848b19a612d41f88ddd08225a6412e8b2c88d30e9409b841b0792021c0ef806d045615841e1823b08d2118c6ec83f31c09118e11d83c3006e15742af84630916243c42f8869111a1f6c639846e88d31044b4c825d1639118e1f88dd6874b04dc20d83c903be08ac02085610aba157c67c8cf119ea0f0c11c848b195a011425a8c2713a230b461783a5082255aa20dc3c9010e077c036822b0abe106c67c8cdf098a24cc1e1823d08c5106e11581df00da021c236841b0792157c09b84c5126611a4700446d9266255220dc3c9010e077c036822b0abe106c6c484c5126611a61e1846384ba2c8220dc04108361086253888088370f240ef80e701e25bfc20d8809078621046bb893301de4f8c686441b99b612641f887ca8793021c0ef806d045601042af81371b6e338c6bf8db304760f246d884a7098a2204499848304ba340c9a28d6505ca2c3a1e4cdb703be08ac671823b0b6a0eac65f83c901ca359423e940f26110f260208cbf096a01146db81df0456338c11d808700da156c984880310d6223430c847d2e32359412e9395012a2c021d5c0db091e4f12043c0871a6d03be09b80410d2e129c2628881075611fc00f80ef254654041d7408783be08ac043896b12ea08ec1e1813f130a08e44b28cdb093225cc3c18420810f04dc04383c887b710644c44087808204fc09b871b03be0f6c6a58239199e122c04343db8082129c262888109ce005c01283cf812a02820efc1df079e051c1ed43cf80060f3c643896d068636021e7c1df079e0f6e4bb8003192204dc32d43cf879e077c115800300820f6c4b1896b027a26144c68803111a160c4b284a727fa13144408d4901de2ecc24f43db80060d0cb1483cf0456000c0ef834319ce0e8c4c6880b0fde106c24c8dc907fe0f6a20dc03f0e7202821e7c1df0456000c6e68975194633e409b805f007e1704ad78e01027a00641d1822919a600bc24c839d81aa4f120efc22b000632346d38ce303be04f40a3887f197e35fc406898d1b6d08ae69b839d000601041e78021045612c420d8963130a08e44b28697098a33cc210c96707e625a220dc0410962000c09b83f5998208e46e383ef88d20f6e6e083f31ba108ae1ce8021079e010470683db0456353a1edc64312e626141e185b307b508ae1ce83cf078616cc0208e0d000600841158cc11b2a0f6e24c81710f4d08ae11591ff205508ae1ce806d079e0f0c11580410b8e0f6c12f93c287b701042e38e0d008e07642ae855b126617a468c80692d32089ca5d916b18761a642be84d90eda1b221e7c0031b9a25d409b83c99c020ff4705439d800625fc69e8c8106870e8c083422b80825aa41158c808473124cb11890e845734dc11582390082124c1ce8343109637da1cec04700824fd44258d0886870f0c2d9849306f6122401980411e02011c9da82290b8e074c02885d100ee1f6c3ea88d508361a0434b858d2cb21884691422b845608e60108cb48457010402393b51a6e08a411583c31aa908ae019822b10d2243c1c785b91c1508ae01987f10fb600060008076820f006401f810683bf25ec00c803f0c32041e4e29549012a305c22c4087808215742af890f10be203c446846f08fa035465c951f05c60bb40ef400980ce007c022817b030a2b8a002c0e7008a0014017806b1d8d001602280e725d627540514003808200240438005094e000c2e187170d2a041c1db81e50cb6010401f83a301460f240504107820e36a400480031b76010400284a70d2a1c5c2e181e507ea36ca0f2c041094e1a5c2bb870127461d743b184e7127e0792001c0870456021c1ce8107068636dc6d485af00060fbc68181471afe585c11c8ce2800721cc437880d10f6000a11cc2390746006401f805d027a00bc65f83b581aa3384ae34343810e041c1da81b6820f0014043810706860e762c783b5076e328a1a1c041094e2e92083c009011e010400284a7010e58c4a2983c9020e08ae2818dba820f34dc004808f28a6010400284a72c620f241e78087076a0ff41ce4005800a352a043c005020e352a001c5610aba187c1fa808707b636cc68d800323fe338c1a1822a820f041c69b41e593d614e2083c041094e0024083803f0746514c05081e507932eac34a43a38112022c4ee41e587463552083c3a303ca010425386970d9a1c6c38b8d89020e328c43980370fb6460411493c3087d0e8e0f28041094e1a5c2f685b30b9e0f243e288cd07461b3420d86f50e3617fc21f8cdf23d6321a1d1c3c90f8a23342e785ed03ca0104253869700120e4401f83a300321b4490286610dea118422d93f7005227ac99080a08837010436693c30dea08a42ff439d873a37720f2c041094e002420d83c910f2) (q (ReplayFast.packedGroup 6 0x5f4a9b8de3068a0e34b90417d9f823f447568d931f59047e12e821b01221dcc919835d23da164c97882df023e0a52075ce7d165102ee07583c9017503ae0e4843f043602441af8bab2ab20de4431815705f102ee236843f0436024400c80290ee6244c231834501d6237415e8811041e06d405d893b048a117c898894318cd03ae00c8091043610fc140846303924824a2c93490b3216442d091ed02fa11a426b860f090e096489e80ea88d32e9c242417d8122086c00c843f05021dcc231920902fa11b42ba8e77052105f60be81030212257c4f24281839210fc00c815b17be0d741408469032a44bc337446f80fe0d5a236c43f012248cca3544698e6e4eca231c7b50c0910fe21f9335087e11a4212846303261514014913108da011c5d391ff12be43a4408446da0063f6479094fb29e111a62a2943911ba26fa231ca7f0122086c5d59559032615342a280192e4a026c0988c1b00fa5a5c01780c32576086c5d58091003200a48748a032a2a128c943872509ce582485c86a50b560844376443f8326024490389491efd106e50694ab269d0cbe2f285c88437086c1ae843f23b2106c0c9891306be0f24197813f012200a43a2816b0aea118c22e8089018641dc5d38c3f28a61a342cd85930a3a096a231d1d91cee245c18944419e423ecc75a95851c4a50fa21fc32f027e086c0c9830987920244114802902d60c2453c8461266d106e10d8133152d0c267a1877484371dcc10d813315cd086e20d808d0ee6060c0c585450a1e568c1e4832f043604fc182809100520c4458494cb06122e9ca2d8cff007e096c8fe969309090c260488311065e04fc5d591fd028e073c12d8cef137a0acc184441b8ee6143c1978029054e449c1828a3c87931edc0488019079252ac4fb8e08865f0244128832f07931edc2e494990ced0cbe0148461065d0e960289424865f0244128824f027e0c140148b09202a3ad47f49385202612741fe900f0a9a3a8210dc317012104a666c8ae08123097404881290f6e1ed430b412982520cbc1e4809104360e943b5841b0e6607c41ae802926922c24230894288371ccc0f8835d00321cc4471934900d6145c7498f8f20bd0e960c9832e84370244391832f06ba024420d81c9025207c41e483192c26046c21f83a50326238c54b959b2cce086a21fc129065e0d7404881c90632103408d843f1052064c919443f85be005c1ab443ba47e418220dc54d060a04a404881f107920cbc1ae8029122648cc2ba91d90e46051ca3284d71052584c3db8d19269219ec7c7842b2da9065e21d851681230cbc1e480910f6e1ed494081972ba255b20cbc32f03020624094835d01221e1c3da876725021edc014874502d648249eb9349225e16642d0841b23b22af415980c304622cc40cb441b88360c1421dd2f11a39106e1a2841b0566089454b82f313dd106e118833087070acc4d54331ad8a5b620cbc45f0625024604883c9065e0d740c481930302065c19889bd2b1a0ae4839433187920cbc0c981290cee1dac919838323de55b40aa95d0832f08c4489876b0cee1c9c1c182bd15ea2c0c0cb8aea81230244a4c832e81230f24197835d025200a433b841b0e6a1ccc21d823101220af45808af515fe4acc57540918f1e0cc404882c0887704a4197835d07924804014818903024d244e988dd226211744a1441ba7d20cba1fac73110d90f261978345025200a451b8b6726c6216445f83c887bf24d45b343c980522d9c2248892860f2b4c5128307033a2d621dad479023600fc58543a597160a2a197c32f0ee6151428790e92b4604a4014818b288a2e9c1d283b5144a28f21dad0e90f6a265c8fe8b60874b028c01f8ba723de280c8749127074a1ed435791dc874b449c3b9850f074a22a42e443a5800e2c241da83a5180a532c2fa91fd2cea242c3088484876b5b5c1d2c30507bd0cbe3b9850f140604a401491ef0b4a0e94893945b011a4d9484d803f0d8659f419791d4874b28dc5b38b4f0f6610ea094c3b5074a0424081835f1756172400c802907ea30040948b09079104a6094878a87eb44c41f7c13d079340449c28e4b027e3f1c11e8af6876b0d7c3b98bab0b92481a1d2c35f0136468404e83a503ea16441f3877317561724903909c874b0d7c1d28773060a143c5d585c900520a9ca1c8b09180a5b5c84e80852de215ca1d2c35f0ee60064b9281c918910c4e7908eb51dea405213fd1171d6e569a12ec18d0dd508e620c81ba84574c1422096448443194ca76822100d5084e1098c45156214d461842138a52557c61b41e58f761afc00c8b8683bf129c63b41378746514a077ca01291a2b9c2aa408795ce5012020c4c509dd00362e1890d0b5500160c089cc8007000c4bf8137000a000c02085c30bba1c5c307801901de19cc338890d0b5600342828a012d1a4ea4009827e801b001400180410b86177438b860f255619c433980190626132c26b8b528007010400285c30006258c38b8da71ba2003467381d907fa372425885770d2a0fac10984ad03ca0474b3d8b12801b000c00289631b4e010438b85c3001a3724258838b0d2a0fac66081e5045204046e3400d800637441fe8da6800b000c0068da7000600340028087027e3302043c003001a37340ef82391b8e144c001800d0082129c1f78962800b000c0068dcd12c6) (ReplayFast.packedGroup 6 0x2dac0c14215a7ae37fc10a894b04621c6441442f99d3e3af414b8eae84e700fc1ab4201a24e080417c8f231fb6406c7da82731f290be6893831305f23a7c78c8f0f06123c52189cebd1fc23eec7cd8309891e0c745bb42f98b760bdc7558eaf04e63aa217bc0db18fd0806792901720423e5c7ee82011f6d047e069811e852b48a491391cb1835000e00188f28513000c90f428380061ff2140c7650ebe146a135ca3d0a222d8210dca3716ce115c5b4417d831a449a0a9cebd09324082097ceb506d2392c7fb83a124ba4efa075d13108ba536a069c0d3017605f43ca80eb06ba02440a9831127ca06040c6875f0eca349c0e48019043609ac097814704b604cc66c426b862219742f1825b00fe5a8c5d0421b81a605f40a9831101d6060404880bb1a4e0724135865d0bc6086c12d426b81221a5c06980bb02fa054c07581811a4e072400c812f13ce12fc0a382b904b504be18885e304b601f4097899c81a705f40a980910cc6006404880eb0302054c18b817d04d617643ca875f01a600a419684e684d717643ca89cf0cc60644328821682fb054c18b831101d602443af8765121a146c0be86e9043905f60e480eb0302024405d8d2702a61d94486875f0a3605f40dd835d060a0d14014934f04d60a0412d84cb137a44f459980c308ba44c473789432af90a060e4846e84d707240488765121a1d7c28d817d129a0c4418b80bb0de6179ca31417d862e0c44097811d295a1bcc2f3825a82a703ac0c0818d01221d7c3b280bb1a4e072400c81530a3605f454b907310ea09ac046808f288a18bc1cb85db001909ae3af87650a3624344e2803f15e652b4130418f831e510c78d418f807a00e4758415381d6063405d815302fb022483f807f0145054e05d80eb030202441ae8d2703920064014907302a63a6c32982110cba195ca3992d92262006c7e38943227d054e83989dd165103ae04880bb01a6349c0e480191cba100c0a9817b02fa03ac65490731092204459440eb82f6042408181c90112257c337870d01d505f609f815381a6100c72e80910176349c0e48029032a472c913815d02b6055c60d9229062e054cac78b6b2692204418b8f7702fa41920a9c0d32396489c60d9229062e024420180bb1a4e00a424481530d8659ec584846120b9054e0e480d32396489c60d84d7148248a40ca809102b605640ae8e5d0176349c00c802926925c34893818f00263d6413583e70f6e10a40a9426b880639743b8809708b24da40a9418f82b227e417b95f6830707245c5828882fb5c9c63640d3812202ec69380bb15b607240c783b501221d8c3ae817d108a170c0c18ba70032034c34c95b905c216aca2d8283007e2ca2069c0910ed2153405d8cef04d62dac9a4912716b644fc069426b8e2e024210ec52715d1063e0be80bb174e02443b4854d0a1e00a41828311062e580c5b5951f19de4d248938a3c82fb153404880bb174e060c3ae87630ed20724014817d06220c5c5b58d272a3e33bc9a4818f043701fc0978356831f449c12d89d72d3e237422e93f31cde2d720bec17d007e4dea0bec0bb0122349c05d80a30746098208fc7a5012103a607490132ac24082074c0e91fd20fec7f640e987f2594205dc35f01d2026c05d8bab01220064014816b013a271408f82a717be171c0c7817d035e055c0c18e5d269e086c2448dff03ea306c2538461161240349c290131fd23ad47d980df1235086e1af80bb01d2063c0be913916d602420bec1c9012206542a2854d16d6468a08fc11f0c4e18b40be420f8a9a2daa0e7ceb11d660fcc75e417d97564d3c0148bd8823f00641af81c901d2026c04e89c50122047c2a686c50d7a2efcb8691cb032a00bc6f79247043a09aa08fc2a106be0724074809d023e05f4b4381952872063e01485cd17b105f600c809b138a2eac0be88db0566528a0bec20f00fa096a08fc091017625e45d582a11e7e00641af80e9013602744e28029023e5a7c0be801f017e2b9c72e89fd26ba0c64b92417d803227140e4816b11b600bc1c180c301aa08c4516845d1d6a571c790411f812202ec4bc8bab1e7e098c00c835f039203a404d89c52d0e07fc0ca8b0519de08c40e7811f005e27b406a84011a3a3c5c7568acd2789047e0e4835f01d206545d58091017625e458282310a8a006404d89c5037600a438280c12e4a28b41828911086a2cba074c0bb03922eac1af8091003200a4085810302122dac0748e7f013605ec72e89c5269e06ec600845d213903a60e48093227206ec04d89c48177024435d8bab0f6a006435f89ff010a024435d8bab0f6a006435f89ff06be46a40148b0920263fa41fe900f0eba427422691b68123024410d835f17561724014877314061c9467480e88123047c0c7811f032605f410d802914062c2414080290122086c05d811f02fa0a542f682db224e062ca2d9365007e16646d6825685b72d9c5a78a371ad62da214ac17d0052086c5848a0323da1714140c72508c20daa0bec09102fa09768748a03065d05f60c9811f84361dcc919835d02fa047c8ec92f0823f48cc048811f04ba00644898773083600a43a2816b16121184189417d8176006404889130ee648cc20d835d0436118c08f817d286a0b6cb49825882fb047c12e8308823f097410d8091003200a43a2816b023e1dcc231835d233a))) (q (ReplayFast.packedGroup 6 0x3d0c33d879f00f60354126912d1a26183411484d708ee4fec12e829509720d1407882b9004e0c4c5ed8de32b7d0c4e8929721089e54da15cc229088109760b5806d0a1e374c0c9821504c6447c0038a73096e0cbc5e5408d818a44b41268d130402094c2f6860d04aa0314189808d068a0ae412a860d0bda097451c964a84bb09746a28b830872113c5c48d85172509765b78439089e2dc46c28b74811b097419694dd224e5c84a9b808d089e02546f1432d800e28dc89f8b6d2b8a119c7df4313818a0954129860d06263f1c79090131fb20a5c89f4313828601fc062832d06264952196c3450c1a0ae46334313874645ea062c0c5026d09e62698419042d058e02c8a96818b01fc0a180c504f204c409e807d051e08041298f430ce219cc304860d0c0600641d1802f01aa058c34d84c70b56227c28d929914ee18ac196966f02d6132213cc24d04aa4d7c33886730c1226a43c6831282c71a9457e40c582c6183406284e682c704c40a1807f012a2bf2062c143027a01f403f86710ce60804126825504a618243068603003213840b185ab04f2344c91d878f018a48b413e91d9157a12e4b7180ab0a1e098c215806d261e034c00387ad065e2f2c4cd8a5a865f436c4ae88b714c22964527884729b1058e0988143027a01f403f80190b421a6c3ce89e9065a2e2c01780f3035e058c789828c865b0a9c1d189b284f304f403e807f051e08041298f430ce618243068603003216aca5695790a32227c53b82a72cde0e8c4d9816b005e035426440c58032284413c8143054e50541d180c529150c4e00c86030c1219cc3ce85ab21b226a45868025176209f49b080c5882a0312184c4e7098e1a6c44f95cd0a350ae6147813684e73a441db90dc84d740b439442359e923d041db8e30827319c425a860d0ce62ba2053c139025a253443e812d0272253400c80a70cbe0184337421d8db24f2210dc4591f3e1542100c1370436051c10e82010962094c25a9343052a552210ec21b0402129c38b85c30746552401f8019031206040698705280e1a94017421b8e2e170c20686c902864aac2ed864f066e345400d973f0b5205a45b142018e2e0fac100821b0032170c1ca87bf00321c5c5a9867125f9080610d8d850f7e094c00c85c30aee19ec89691870c9a2764100869900361da429e836d07c253ac54c946e843711c410d821c84470e8caa4421d8c06006438b85c30f6e227c5a9869729a23dda10dc0190b860e5210ac3cd2c624de46e942018c1a1b2a0eed4831e4106e68068eb50a92534c92c41a397921b2a0cec71712b659ecb498b5e811b02349ac4023833a147c9178023229106765138af70dea147c3a2844509c22bec32586cb071255120cbc9eb0189060e01282d10519047e00d811f06b6029208fc699003654a2075cc19044502ee0588c6e815300644ec40918552068c4ef401b823e034c05d80910052072400d854d0216247c054875f0e664d248938307146e2d9c8448b5c8153072400d854d0216247c054811f0036024479f84d7094e15343628525021602ec014816b01d64b94b52845f22623ff48068eb5107e3fa2075c0bb27ae006c054854d01221b14292802908c2006c2a680910d8a02a429286c10392047c06980bb005203ac893894303021d94b628ae1046103ae2fb8447202102a6054809100361b0406987b70c2d02a6048801b0d821b14069848c803702ec048801b01522f7c5d38dfe8153060c0e480bb012202340548b6b26921cdc0ad835d032a1d8c5d3951f20e60ed459282f10a3502a6048869901761ed435f819d00e607744d4401b8176024400c8cef01d6006c9a485990b22189c2978b6a8037047c06980bb005202a43db801b224e46a4183826a803703ac05486c30f6e060c0e4811f01a6024400c816b0ebe060414086530c9e2b8400d8829231a065c68e8fcf1f5a3c5c75685bb01b231fa054c0eb0152072408f80d30176024401482010eca1d7c0c081b9060a0c1c0cb871702a906e60dc8517046a04cc1844201a24e0c1c10d40eb815233bc0c1811f01a602ec04880290f0e1e3c3ca821d0cee080420191a90a1e2e9c584958f01d608548938307233e2d9a10ad3d708c2221a100c2010326024434980a90306072405d827f09a209cc0a442018302064c04880a90306072406980bb046a1ae418c812704fe2e9c63b40a999de072408f80d30176024401482010d2e0854054823506324f7408d82b90eca1d7c0c0830905ea228c1188add2d9e2c5a184c12910510ae68938b60846b1c2438c81e502a90856048869701760064904934928b216642c8862716d611fc372852e8153047c06980bb01524eec28b8b60815308040c181c901a64bc48b594790f0e1e540548234840302ec67795bb0306072408f80d3012215943528201042a4eec0ce92f128f248ec3778b6b0f2a00fc3fb93491eb508567df8fc903262d845f78fcb0a2e13ac9048fc48403024438d86a5017633bcadd81830392047c069809100520c645b5811b2692080405581af042a1ae43c3878f0f2a087433b82312d9e28bc207899a842b06bc4bc882913b62c1401f82b905022f34a5b96ae840305ac5738a97040106e61ef8a368307040c9ed812d031a100c0bd818d0212040c0e4811f01a602ec0488019129a06e4337870d12be26f410a8bdf00e6) (q (ReplayFast.packedGroup 6 0x1041f980f907fa03c41fc81a5001e04d406b8ee7083e3bba09ad0fd083e443206bd637120605aca0293cd242243c42089104801f2684405930b07fa201c46b83f30fde200c40d803d0032496cb1d82c92c6e068c07e81bf001e035c09a85ab1e8e1a74b9e413582d6198430d8c6b2c3205d43f98847069e5d2409a960b0c5a424a0d2c0d304524c2c01c808d0c12183430180190f7e361404a92fd09b607341d486711482496c1648ca103461e7472d82e0803b132c908801d1181068e3c983b7206503c6069860d011a00e402080f907120fe473b848904520ff44d083f310161f6401e80192956583c74b90fd221a460427e90e2808312b401c804101e2029c77f40f1808208a406980f1092e4c2c1fb80f90317034c01c808d0c12180cac38e1f1de6023c13484110ce60852078c041095a029c75f40418452034c4d0880911b2202c3f78039011a180c545930b0082068c1fb83f101e22b7c8889103082213f40478e61034a062a078c3f107ee03c40e29039207640fc27e9030838b22d429b872a83470b24820418b95be440ca8381b28083068c069822900722a2c98589a110161fbc2568f43003252ac04686090c1a180c02083f707e2062c0e28adf2222440c27784110ce6023c10ac4cb1181071607896371d2205ac62f83b7280a36141d690dc83173d1c326818a8083054474a91210782240c88580412229068e11480d31342202c3f7848901f605ac985803901ea12e400c94ab011a068c1b08150834705ac2708aa4831700649e280fb01aa317c3df821482bf006c052413b807204ec08f972681df18340d140d381a603bc01c84ad0c12183411486611fda3c6c7f885bb02be062c83883ab1fd5062e07780f5095a063c7f88f1b01a600e411486610e8a006cb938c6b2c1618847c6415f9e3616ec07a818f03c6202446c8ff30e963a342c58c6a81a703bc07a8039095a18243068229051e02947f68f1b1fe205ac06985bb279e0eac4058feb0fde41c4acd80fa81f312b405340ef895a3ac4053c0a7282100e601c80f90966057c75840398452023407c8489094a12c40e2825d02be15dc01c828f28e23fc47f98e45031647447e9403984ba00e40e285770cc208a425680f909121294258815f08b219c47a186090c06006412a90d1218a036c10d90b301de187c2148c6b063e1d144dd421b82be03e425284b104aa431406d838121a208a424481c50aee0974330860d011a12b425980391e86078c401888d043611640e886710ce61824301801908ca105485480530f86020c27b851b065e13a41ee835d08e509560e285770cc208a4306808d095a03e424484b3094a12c412e815f08b200e47a181e310161fbc401888d065a0be420a90c3043619c433986090c06006404784f70a360cbc1ee82550b5641643ce826a85f3057c07c84a5218612c40e2857704ba08a42568f4303c6201c46b866108b219c43048603003242b430f8c6b2c321d1484180ef032610a40d791de8317202c3f78803111a00e47f9832d1fd5057e04680f909660c4c114825d091212b40e282f926160d7c2328e1f0aee116420a89a1101223642588ebf007a19c433986090c1a180c00c8661011e13dc28d818b280a0cbc1ee82550b564bfc035868102be2454b058eae8317023c259854315ce062c1f385a106410d7e07c84890452097425684b306260be404680ef06bd0be6147947105f10d7e985835f07e6387a1afce17076e3b6a189c25d038a15dc07c84b1094a1224256808d04520c4a1aec6810b550cbe047822907ce186c2d08c6b0e8a1554573818b0641095627c898881df07142bb84590832180c33886730c1200640778254862700f47a194a11006202c404888d0fde219c1c7845906261044800832d1ff20edc726432d8d0a285c968916509d237e2189c03d06260fcc90e901a86274874802430987e6402a12ec1c5095a03e425884a5096612240468f1b1e523a7c7958f2301b6097415cc3f31e3d097678d846528fa263a12ac57704aa1162077c4cb0a3621340774255a91a106404393ca845700d4abb421b9c2639cc4818e7a838b03e425884a509661224256808d0452086c4e4909d04aa08ac14781c528e2449a115c8a704ba3ac478d822b1fe509761fc930b1e510956896825514e620744a196be84ab1efc29d83e08457240c7f5421b8c0603e4a46821b09ae17e49e5841d010d086e30180f909ae0ea210bcd8528fd03e607c85770f7e3614a2b40f98c1a180c07c8459042e1edca2b421788b244b427385590a9e32dc4e7821709e2427207cc22b0c1a139c30486030032194407c86730612146c51984cb04363e7c069854e845718243018019140227dc2a740f98ca2139c8969369225626543db85590a9e03e426284f12db503c601c80f0842b19645628997214a131c2804111a1b22c6c4a840f1a1de202c3f78803111a4b44b36852322c90316510852d0a6e29ea046c14300fa01fc06282010c120e8c078867b0f7e0232078c0190ca2194c276408d811a031403d807f00fa00641d1802f01aa09348968d13026204f414793690402095412986090c1a180c7a18ca102d6044460d80ab01e2139c1158e8b042a3bbc63f8f52842b08542a78479196108ae115825d1d864a74762425dae4254dc2278de281e3095465086090c064da4088816b04a6) (ReplayFast.packedGroup 6 0x586c7fb8d172019015612990111f66015480a88bb1fd101562f6830503f2097c12c805500e23ecc172822909623fa43e78ff705fa2ee202ac5c700e209147b5824f1f8e094c11484891fd2124c80686972d5632747ec8fe9007640442d98fb305ca03642e8830f107a210c420880f10661fbc468820b040e0b2c07b85fb00aa02dc322814d063a05bc141882f055d01c607a95c1049e3f1c1299011048a3dac7d980710b8e403c17281d9023a04ac8fb8bb91782137c2958bba82573dac7e38fb305ca036464986c920de1a0434b8bc1059a403441b8cd51fd21fbc29189a4823b3dac7e38fb305ca04747f4803b0256129c806869119aa1484936412b92f2159c5b5839529c904768fb86c1177101c607a90152b0a01c2076c2532022093c07a8245008603b4807811d06d6405450591b52b0a13940d684e327f22fcc52a8bf117ee114c1a2876e823b403c2e386990256501c366801b02c6047c7ec8171000e441c54d40ed84a6093c19681f70d32171c122932f05ba009407686cf13ba1d7408e892c83ef1bd412282532022093c80a85b10656403406d84950d6a23b43f78fe9007603f2095c1f70d32403c09595f909be3834807832f1eaa4ab4013432f9fb2443c809412b8036047c3608fd9025605c4806848f153d0cb61b585c72a810cae252812a835b1d2c80941a78912566c9128ab8834b15dc1554197a85e06ea08ec01913be065a066c12d0cfe177ca488229048e0c8475680cd1e2e3f249e38fd0819b177c33f9491034e003c08e81b5019a2a8c27084a508c241b2066c11b2326177ca4680cd0cfe524412381ad034e0934594800f0d3e5a4c0d286f509ca5a943bc96ee819b0c8433f85df2922091c126812d291a0a3c06643218bbe085218fc03115f90c4e2cc859104b90be6422825c85c3507487742c990da0972149c0192dc6322ca0240af86562af2011c023000d01be057806f168109b68858eed04d909ceb5c8b470a622cda136d099220a3d4c886868504d9008e583802315fd09b614b891511de20348e888f91c3509ae51896f284bb1854007860e84ab46ec0f942038ee6080a120c80f106632249ab4239a0ca098211acb8b1eb5086e27184dd2431085e2ee821590e2003c955400d801a12842ef87372c0d071626b962a8367025405241858912061473b41a5a9f221b204bc1af012d068e44d801f05bd062e2f48069135506169e684c5003e2b1438e84e682eb12747f74163801e4d3c833852482a7003c33c4151848207e4118413b88d62c0209cd15b1fe104d6b6f8e448257120c9af9192822b04544c44125a02208f4725410f913a5412079c0492bf2006c08740f1801e096a077d26f0b861edc13640d39f8e392c75a8fe925264032066d56f20d5029e06694c280df14ac59f40098f760024007867480cf501402d816280131aa43918009119d007622c85a9012a5522004c0090ce24c843038a090f760064436870b140200748ab8429035e06a45b18ad500d500263dd806707960024037818502f626c43c8868900d6346471584cd047101be1e380668013006437180a700125012033c4e300ce009400f8ca1020e30f49d287bb003e029c28d8019002e27e4504801b0cee52343038723279a280403580f3066a495a033c0670f76006461e80a70a360d0c069800f0c02181c9088723279652340358b3500de495a069c7bb00ce30f433b40678f76019c031805f01a6501206bc06900be3b02069ca9715ce13940e48c2300e61c6c26e81b305561dcc5628e770a11029e3c786e50bc1023602c8428810f2eb405d8a6880730eb4a838125010d007628d8a0115510046022812a801f035c078800f014e04ec125801d007204d407780e901a608a4244930b001e129c4d08803111a00f407c837b00720234301842b0316054410b8459082204e47c3904121f63a5488a805101b2357c1eb8010827317041f89039027243d20a8c5c102a240c4139813981b2357c290913a81af03e400e822901a603c44d0880711ae170400780390c1a180c1fe83f9026a03bc06b84a70ff644140808eee826b1e24338865128ad03c607884ad01a600e41fe8f2481e312b479440a7803a029a06bc0190cc203c2053c08d00d603e400780d3007212b4304860d0c0608a400c8661014e17044d0880711ae035c72790211d723f2c949901720e20644078c7450f6e003430d863e81af03e40698039011a08a41fe80e90196054cb4c94e72615029e06b8f24803b03c400780d3007212b430180190ce619c4006801d01ae08a4256803901a6003c09c8603003219c4339800d003a023409a83fd02a5007687b90210c5a0fcc803400f81a600e4256808d0452003c00e90f71e4a408414b8fdd2812566c66d83f301d23854a019006803b003c0698039095a0234114801d01e204d4053959a826b0a3c66d83fd0196539c2d2968c81e300e40744041a0520a4c7ce401d81a612b406b400f81a600e4256800f0082007407883fd07ee3ce47a4841f1ead03c61c8808d095a034c00780411e8608a4078401d811a12b4069800f00823d0c114801d072203c61fe8f5d1c6208d424b8037073d035e1fe8f28803b36143df80d3007212b4304860307fa3ce400e8f488083003c020401d803a0ea2020c4ad00723c92007c0d300720234304860d0c0608a44d0880b0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x5bd203cc05500022464808407180f2219479080b7202a01547258fe9121e4e040389010816f3c84432880900aa392c019803b21de07cc7f485951266272203cc86500aa392c0198079202a00ec02a8fe90002165480889c90b8a24cc8b3806b03c101e62e3803b109601540808717251900ee03c803b202a12c4074403b818e02dc35380790912015406f8eb50076417206fc0551c963c84378811c81a71d2491a40c78d4e01e424480550002031c80840b79016219c3538079016e031e01d8eb5096603a205bc079091201547259011121e3fa203cd00d00aa392c06390150d0a038c79080350b7e01e475a80db092a02dc401880b101222343f788d9142e03fcac084e902d6148c3a28557201d02de03c8eb501c63c84063901500aa43bc01d8ff480f304fc071807900aa392c0718f21006a031c80a900d016e3ecc06f80d31ed607cc5b982e50239034e02a900d018e405407180b71f6604fc7f484911e42392c7e396f519b61bc44e488030c8e346205bd00d018e40547f4849101c602dc0728fe91e420154022813f2dea336c4e480d300d238acb8c80f925be1974b1340b7a02a3fa42488f2100aa392c0f9813f1f8e01ac12b8515016e2ce2071c0e300423ad2071c0c70076031c80a900d092a01540009010818f4034076816d02de04ac02a91c70356097c0ec85c7072a031c6bd80491fd24e14245900f021e06b40348e2b291a195481582b501860a7c071817f1e963f620d6d0111fd216cc02a8e4b006e4e1406381d90b8e0e547e38ff7035a001c9788bb6835b471c1148dca8357471c38b800f18d905be0b68fc7201a015479096f500f21c5c2e18fe925b63eccb7f88031066586c17283211ed505b6076900d027e04aea698eb481db015407682290f4a07cc1908ff481db03b475a813f02021c5c09f8fc72b9e1a4c34c862882030154808800100f103b680680db00aa392c01980fd0fd21f54076901110463fa2076c055042e013e0278e4a80e3085c4e44055828e3f1c09e8eb51fd201c403c9011008603b47d98055202a22ec9f78f6a80ab3f1c09e8eb501da01c403c85c7008607d4986805481db04f475a807100f2040480a80ed276d04067f4813d1d6a01c4808810100f301e41c580e880f32b0c03c8eb481ef42743c180e881a73fa48098f21299224cc06983fd201e24ac84e400180023ad407b811c824b04fc75a411d827e3f1a07bc0011d6a3fa472583c30bda00dc0928bd501ee12d480a400181ea04ac7f48e4b121e21a43ed87f1078617b401b811d1f8e0494000411d9fd205b4487885f111a1f141e185ed006e405408e8ff706d2014c1d088fd02de4034b3686851302036c203888d0732150404183d907d2400a0b7c5ed23263c441718f6b04621f3a0b6c5c7100203a2095ceb51f6603647f485ed270a262a08ec90f10d21f6c01b85ed04863dac1188d82822f1314073848109ea412c7d990151f8e48347b5908f18022792080cfc7093a32ac076813109c6585c0d593ba80ab01547b540f78dee14fa01dcfe9201a124c06d80711c9600ec07a90150b7a03dc08e891d1e42074408b8591202604044e48ff724b206e43f6828f2af63c347ec808305160ca47d94101a02a24747f48071020208a409541019e4204047f4412b9e42124c01d81f3237e34647d984bb0439045e0388e4b201a40547f485bd01ee04ac08b89c88257405480680711c963fa42de80f7023a2474790849319b608a491f81f2823b3fa4806849301b603d4069898f1e4227242e281178bba097207bc6f526a901c67f4803b00e2403407b90150b7a045c37a9074822f01c480680f7202a3fa4249803b0626045c2d481430baa13a41f383ed189259ca08bcfe9201a08a412981011e4103de00c8201033a03a2038d29b028e01c4114924f2a5901c67908fe9028e3f1c68b8ff72dfe03dc40185df101e3dac0388057067a3eca07bcf211fd25bfc40587ef042a405424e8101201a4a5406a80d91f661a8c074868f213901e67908fe92dfe202c08b807901ed045e8088fc70fb23c8407a8e4b04c2034c9c2905d1dee24e4ae08ff71ed613143c183b081ef3c847f496ff1012236407b901510061f1407a811709125704249900d27fa1a5c7fb8ffd06d2427467984f1011e12ec1f184070735045e7f48cdb1ffa4ff4080900c81ef40447e38fe91e42170437b86b5093a0f4c80693fd20b901e68088fc71e423fa4b7f880911b2170401d85cb00f2405437b8117093a1acc05bc635202501e67908fe900f2017c2f482590102005c0808421201901e68088f211fd25bfc405886707a63fdc37a93b9091225e2026c0551ed63ecc18280d9045201341308f21001e177c7f485c1278a12744389014809f27248c08ff6809b08a402a8f6b048e40447258fb301b203d49c28fe91046264c24984892b8240548068697009a0b8c027812f097633cc84e404fa11e1314a058cf3084901367d980d91fd2208c24480f52b82264c80a8493201a1a5cb558fd9093200cc02680f70fce20cc16591ff0645013601980d902de05b402687d30fae20cc42082cb26fe0c3a026c07700f20134027828880ab3ecc18280d9045207e4172805504be392ca24800f0066014412087d3107a01dc18786f52b7901567d981f9060a08a402a82591e4201c61728fe92dfe200c407883300ae) (ReplayFast.packedGroup 6 0x1060528047291e0154020801b22aa07bc2c995a1174e516c0518f5b011202e4a2a8a97026e02ba05cd45f017101563c880550ca6538c052936b0036011ca4780b982263f5a057cc3f28c24a2c177825e80ab194432985a521420104023948f28e202940c4813700aa2e9c0b58e0d004202e48aa8593184202bc16e40b98ca6193c08c40558b4a19e43c494c51692037a020c00f03e100160af800519d21c8c006800500821f0402a809508c101064fd8906800b0034391800f000a18ec3fd4005801e10ac0a38723060a00140208e45033a36144a34041828e0034007800528e21c8c189842b060a02940208e4f012a0672020c42b01960ff48d68e5308aa0672002c00d0e460c4c0a380050082506406e9603001a02e40a3800500825b84a049471181e566c7b78fa2817300343918313028e001402094192c060374b03832901723c6c7d88ff31fe24714343940905c23ac205cc00d028e001402087230626506406e96e101720ff4a7340dd8566262205cc3fd001a1c8c1898147000a0104a0c960320523ca47298497270221a440689890566470c7b94041801e19cc3389603057a40ac94492c528e21b546f68f8f00c243dc638804107fa3ca475e8f0d1f7501060208f2a800b06ccb0180b9001a51c487b81472afe003c1a2842b060a029400d818903022b5406e81151f1e3eac2ee8004822b537cb87822d271a1d2c79440b9801a1c8c189941902290036b0187230626051c182817f001e003409495d51e86198421580b9033a388c7298e451caa390c6f2874d100e235c31f83f30c4239246728e3a817310ac2bb8d850ee6048c1018b57170a2e6452380b9128104a6006872302fe003c2068671127e580c189842b028e0c145af9365224e04a40d9819c8253394c72283fd1c9d0036391817f001e10343398671127e0c4c09485c3027e0034319895929fa472c052412982fe19c4a0f8723001e1034339831303220af446e9289255206bc0d482f505da04a419d84590aee1dcc3a186ad039602920cecb7f1cbe01d4b8a419182fe19c4a0f81910e460c4c22c80c3269237bc052419182fe19c439183130aee15fc14386ad262e02920bfc17f0e460c4c9b294c926a505fea648723032205fcba282bc8323580c89387232d260c140c88b9708560e1c5c885770246170cafe4191ac06449ca648723085617b4182819117321e8c0ce8b550c8a19b4473885b1cda35a404a8a90833b4ca45228d7117110646b01912729921c8c0c89329057a117ca70857703390646b0191270e461f040c88577033a256c17d419d860a048c5c28101148d06462f682da82ff580c89383050bda1c8c215801b151e05fc43b81bf1132168c3228b5482ff006c5478723085617b41828b95070e06fc5c886ff0aee1c4a07fc0ff19c905be00788ac82db074c1be403d807a08aa012c0250e2904be0ed84c28257063c6264125837a4a8208ec1db13e9045e08b8efd1dae122c77c4117a1821264889410f892a1752086c29d0cd504165638abb158104062288b4281ff0a8cb3b40fd889602c406787e311ca26d207bc1bf0386286a072c45f01c903ce22c80e794e60002072d1310001038e3ef8a9a81bf31a49c240c7809a000205bcf1b1c460f0c793408d8c4e18ac2c04079801e0982038c2c105e606ea031c78f25ee2be417f4055adf60d9a027c8dd274501362158b092db629ca024c019021a2784082823480775cac5b0402b80be0232000c03b01d200040159015095e4272015c0e500aa272401580491f8e392c7fb8053272e3c82024c13f000100ae000803b01d2129409f80710056013402480b6809b12942628d6109ea4f3403189e480573fa401d80e9000204fc7e3802b00aa392c7fb804d048e3dac409832b1f6501367fb803b01d212940008071202a3fa42de80551c9600dc09f8fc7005608a46da9010800301e401d80e9094a3ad4015805500023f1c0268483098a3fdc25d8e4b006608a402789c90fa604bc3e2824723163daa03cc0551c9600ec07484a51d6a00ac0008fc7009a120c2628ff700a63c847f489c914bd000675a80011e4200ac114803b00aa3fa403c96ff1016219c06f9015018e3b4a06fc02b001e03a4133893f033901e675a800101ca01e2000c02b00760154128884b202240547f4849d000101c6073869701e500ae07b84dd00e23fa401d848901be00ac0719015092e403c20680f9ac3e4272071c717042a0b4cac783370c2d00ae01d80f700e2122406f80ed0056039c0908eb501c60c4c7f495c1093a40540c88b5e81ef00ec038848901ee005c01280e701c60f3c27340e381be1c5c07140f780e2122401d848301be015490c869f081a268c4368723044103b62ee84c5279a0ea400f92190b261a7c2068f8510d9037e06f80e581ee00ea06fc3ef202200ec02a8e4b00f2038c42580df047a3f1a071ceb500e24ce480a40df87de01e402a8e4b20223fdc1de803b0b8e04bc25d93bd03bd01e602a8e4b20223c84984880b0fb200d47fa8c8f1fed012680a804903b24044244803b00aa3fa49c28497022e403a038c0711d6a01e405bc13f020101e60388eb500f249c401d8055016e031e07b89c8816f3fa402a8f212dea336a03cc12500e30154725803300e21c4403c80fd01b23ecc01d80f71e4200ec02a8fe91392336c8c981f305da)) (q (ReplayFast.packedGroup 6 0x1428d8a0d03371cd48d18022832359cc035418d8ce200641fa418b8b3616842c989cb081906264f88280830b01b4a84417f80aa308a0b9c03f00ce02020b0ca61181211248cf413984224ca209ac38717590426738840b1c3a127424d96d1081639d470e40fda35a008a07dc1af263d03be2fc95ea81cf126407d40c3a2621cba011c0230dad030604980bf807e0e8c1e7409781aa571a049c461011b2c24000404d89ba185a011c0cb0271005e94d82230046026c00b961700da011c01080190f0e1e7c1188ffd0856051c2be970b292611843dd808d052a27142878ae71bc60424a9b40238f1201048a28023009a0392046ca27000e029c588404d8afa3ff2011d32124f500760de80fc802f0a9409b4015801e37140b74005802a008c0078319002a001400b82a7268610346c28095039a046c81a85c3003a1a8426d9073009a4da419c90ab194205a427085772dca4f640cd404d801e0c6400a8005002e103408d90350b86007417a80950f7e146c2b194052b19007608d80951b0a1efc1539343024e0c0c3c78795225a026400e92eb194213842bb8ac5296a39dc6c58e9c802f00541898019001e171421d4015801e0c642a582f1001e1034189800526860a9c00a87bf1b0a025400b808d0cf64bf48c384e109b654648d6965b0aad005e3df86710a3632841c2401585e2003400a8017051a19cc33889c70669008e00a8007001a008c5ce8a5117b62f8405887ab089214ac2b64023801a0c140118a6114b614ac5114023802a0c4c2a5800d000a003c9a182a7051a03fcb2e8147004601d409a40178a9600149a18089001e152c00282a7002a0c4c6f580171b8a00041538a732256451c19981b11311005e000801702de29ca00bd12d001e20a42a58005054e00541898deb0666005c006800f0a9600141538015062637ac1828a73009a194421380c12bea22ac4e482e920a1005e8969369001a003c2a58005054e00541898deb2686006400b8097013a0c6441480011b4a0b44049804c812f00342ac800d002a152c00282a726d2005c00780e70ca2109c06088ab000205f47b7826a802f003c206926f062637acafd8749250a05bc19f965d14e65a1ca53822f0aa609b200ac00f123204fc00a8459017e001400a82a704ea4d0c39183130ce6031c329800d060a003c99480c3194250144c491e702d2598c04b850109f6005a05fc005002a194ca0f87230032003c04e84592652030c10c88da811301549754015818e194c0068005060a003c8c392ed002a0664994816f0186237413b84c5027e051426b8089013a062a044c559002f061425c93d917e21f948224015ac0a005400687230ca6507c002918725da177c2f882a70566005c0078147060a006418c935d20f60d1c8284017828e0c1400c8017003e262446d816127b20eecb5a40159e2602fc0d78005002a194c15e81472c0a461c9769369001e031c006828f00325acc53980ef02d641ec8ff825500aa03547a18e8718c23e04ae3808907665082077d4bf0a1629c47c140c782fe003600295ed001e1034046845906261edc00d800d120257fc5098919054e07146f5400d800a57b400787b70b86246400682a6811b006407789a6801b0c4c17c95fb0e6e4ca46f54005801a00140c489a6800b580c002800f028e023479a8d291c850236b018005012a1c8c1828007146e2d9c49e8b5c800b0a3c893808d26ca4d24329941f000a063419980c7056624940dd81c91be1031e893828f011a4d24002818d06664da49b2912d0ac6194c68a8001001e4ca478981a9017e28b445582e7018e0d4c1a88173087900161478004831b449c147808d26924d94329867b226a0292046d127011a0c4a063d127051e4d9499491ad0ca65b8406393a30cf5031e00787bf0e3e031a0c4c1890f6e1dc420187190e6e003c20685c32bf6006c18c8ca11d9d06263db85c30e321d7417c417f801e230a082d547020905f69b88b3a82f70c342fa894506ee1e0437d41298252006c096417580aa07240ca412d825204b404a8272825b04b42958b01012a04a2096c129012a04a4096806e82e701540ca412d946a2d1c22482e9068a5332094c12d025233745418537167904b609484e114e904a60968129160104b653e853309c22bea094c50f0ad62a14aa784e30e6a04a43db91790d8a0be4a6241298a5a2a042968a890a1e2a14aa78a1909c6001c39a86df02521a9c37c41298ee645e41a284531511048e182811980aa5c9208ac717042a49942ed85d90501042e81381751d750426055895c820714dca4283552601037686f8cbc815f106422d40899e863b4463f8f3a80ab015401080af00e706341534055815e040c08481c900aa05ec5f34055831a01cc9ef8055015e042c04d8deb0636006c2d08ddf0336069c2834073827e02bc1ac807300420a9a039c10b00e6006c36580af02b6022408180950392006413d866f0e1a26f408a8aed01b904564a59271046103767e88b7b1a3902be04481030216042404a81c9003250f4096813f003602bc0ad80731bde1b2c600803b02fa2e2c350870d12965c4400390470c963b6201dc6cb00760c1c7e840af815e006c1b140b9a6824632057c089025a0724081810902f606ec4af8285003604fca1e81131f7e05f41834089820605cc01089d528210156081810b27b5) (q (ReplayFast.packedGroup 6 0x5dc0078009007e56d2032c177017e006401f83cb026e0e8c012806500ce054c22c82ab068656849a7802b2492231414a82a5030a1b2c27380f50242069c2b34067807e56bc04080ef00b208ca032c025007e01b40cb95af0262020492780ef02860164033842b08b20aac2118d4702ba03ec03280c305aa001c03790851632029c514419782a6116420a8131183506161558459264200fc79f8489003200ac455802f0452561c1ce8f3882ef02fcb8e414f8002484c53940ef807e56bc7fe407ba30601ec404858b0e8103460df834906e9033e1188fdf1faa3d947e98eaf2cea1f3a012d721060a417c0128b9d001e4b84930402594a2033c25e97210236417c0588025051e03440e193a701de01b403f91430fc222f40a781c906ad053e4498ab081df294406784bd004a034405883052e42046c9d3817f153503460d7905e804b417c0d78a5101620aa406784bd2e42046c82f800f060a2d74451918d03f24bbc1a2802500da549442e82a70fba098c2604025801e228c978918d1cfa046c0bf80792bc641a40f586c30049033eb90905f001e0c1404a87bf2bd6034409280ef14a2003c0e180b10cf2228c61a842b231a19040fc80cf25860ac2077c0ef14950496007926081df2ebc54a8ba901de1eb41a8899e81a32944068905f001e1efc9308b9c81a30c14b90905f001e57ac0e180d116f22e0c07787ad012a070c06692ef0fba0d14af188850fa22df2068c0b1012a073408d800f02a6556421588a3186a4634978864103f20ac441887e301a201b40a484e1272903be07781b1036604942248c42824b03bc0d8830d04d503d626b968481df03bc07a814f14d903d607780f50f5a0254215817714de28741aa91c1037e14dc42988eb030a049453586350eae1d643bf86f70ccd06162158a650862054c53541778856298c00787bf0866484c5e94125801e57a207ac09501de5c8418281b3029e0c345958a812c2a470442c87f90fc614dc0928177142a03d40c2414f9896025455a842b0fbe10cc6238c2b0f7e44aa077c42b2e421ee401481b10236136c0e692fd0a1e14f40d9814f089610cc6238c2b242603bc1899713032d053e21587ad061a2a04591877d0896053c5938f0b15b2484c0388901162906ce515830d14d906c653181af8856054a0d6c00f2d3d06ae79f94f30bfa234c46a8867101a0e3c8f88f1a83470ee4a8583c32da102ce05880b317510666007825e83231e1c2638ac480f70a5c3a6807a83075cfc10d41139e6a056c0894169806e0e3a097d55d0cd1049e25d93d2822b1884b3440dd80aa0f1a012c025025d033621982ba818f116c396403d807a079a061c62d0eed026675e8eb907fa3ac203dc5bb2b1101c608a807100f61384a4a407b8e2e01ea038c71700e2118403dc00500f501c606182150bb2167c38b83130b362d7c2ef82170b86031c584872f014a3284038932929ea011c15380dd0132129c96d40c7818e01ea061c2150e2e006c932407b842a177c0d54071a26246b4397406588061b0a031c6450f5219b2026c5df04ba007e5d5801f049601341ea404f88ba030a026c04f009a007c125807128ca237417a85910ca6283407e404f854601c2026c01f04964a9200fc0710b2201ec00f800f009a083415188dd235a27bc03282d6809b01c4151804f003e0934007822900f617142c9859117561d1414785ed20d653fc026956f176a060c8cc404f80f603340c885930bbe2eac8e4804f24660bfca028226809f2eac1b9401f803e00e43db807b019a01c40c885c50b262eac14782a3024e19c4954804f22f2018c835404fa80a013c96f4127a66a44b40d192de803f01c430b801f0546237430b80e589ca039203dc07b009a049c303801f09ca13740cc80e4824f417c0078a63000101ee03d8127041a003c2e285930b222eac2f68ce9030648cc978412780e20a8c093800926a2007a093c617024e417a03dc07b001e049c3038c1480f701c415185df1756501422d88dd044d01963b3876100ca116c46e8a8c80e31dcc038807b001e33a203dc5c5032201c41258591054e37ac106860b175601348349721209101c603d8191175601c43b98a030b26177c0328ca1044a0b7c97840718b8a1dcc1538bab0b2206446f582b32686177c0328225194201c42bd800d08c101c6874807102d21cd42f78f7f08c101ee2e282a721d201ec000909d16121f4465e41918d162404049418383060d6c6748772830710ac16f91d92392060c153834519d239dc25c8b9f17e619146b38a9e803f164c3da860b25be483cb66801f11e20b7a060c1a5059101360268d190072136c046404d809a09344e4404d8072030401c89c9009a346201cc12700f600e4093800f223631044e44039824e01ec007801b0322051c09389c90c9e085448986510072545a0d5c20100d5067600c882d0a4d049e0ce818d0626006c33887b7001e1d14a0280a5194222ac0358305035624040d682a51e860c644a88011024e20a408d8145279648cc18f850f0aee4e8c09d900109ce26645a581cf091213ca0d6c18d000906ae0ce800f00365014455806b031a18ec002419d803602942ef82151202003c00d86710f6e5014650822525be25440ce916b0356582c50987732c564e8a0d5c81111ba0afc9d19232833b006c3db8671031a003ca02831323ce) (ReplayFast.packedGroup 6 0x169a040c1450266253427284dd0e461c3c39086a92b0602145848aa90e5d006600c808081d700640c440e78032048a070c0192705036600c907a81ab00642f540cf80320462064c0192e45031e00c914a81870064a7a40c180321b8205ec01913d502e600c852e816700642d5409b814a004402784b906b605041528ca1068a0c1426b84e309c2026c206848701e603a40b38d2d015710544c4409b81362a94798409b84d65b62027c141014a0a94a02830500e21c6c027835b0d96499425384d709c24e4c53883af1e62068c963404f8e3601c435380112c163284a028345060a37fc04d86cb16d600343af8765028a013c46e80eb046220a40038b030da61e540c887a90dfa09fc47d8a2f10b6572a027c00d235a031c027409b86ca003402d408d80324e4c12d83650e6a1d9466686c50d7a306438140818f7627fa03fc03f0746028400b8059812a024a021c3a300b2010c6749549012a023202cc05900df051c0174043826e0e8c02c8147027a010c15282950141016694d961704622bdc02181f50b264edc040805902865b0c94d8131028e04f4b0b807f00de0b8c070918d2916092450184cf019d01feb61929b03f501be02181f50b264edc09e8d1d09c6060c8fe93ba809b5af403f82950db900e602f8bdc801b0034038809a801b01bc006803908aa4e8a01cc09b003601bc00680390a8e328429e8001134e49d46c2840923fa136c240400d8136003c48c809b02be006c05589a7001a0db4004804d00d502ae00d87b72c1602ac95a9186815701bc04d80390a1e1edc05987b700de006c04d80390ec2501400792df2c1602ac4d780b9108a5054079800f003219440c540b9908a5014650800f0a1e006450291b700d602cc2b440ab908a143c05980ab0c9a030433d40aba80a003c96f8845194200640558a05011e0f942b4806a8167003c303905f01e644ac21587cc81571544a02800f25be2114a0a80ab052600fc035856901e502ae34d865101e5026e33c856f00de57ac9d1406f80de1dcc72e8071269d021e79c9587007a0bdc63f880b205a03643f780e7207901be043800f00de1edc0b1934f2a42194407e4087803202ac00d8ca1280a0294043809b22f248cc398868d1051026e00d9405014a021c055811f00e201bc04d40ab82e6006ca0280a500d6021e3db80ab0ebe021c07540ab803245e4ad087310099026e4518828810f01c4930406f8012079433e95e480cb2944000806f08aa021c18a80650f5a001a037c06f17b5021e03e805f01361bd482f87ad010e01bc00092f101560b140e18d9f10b221443f1884701662ac405c80cd185102e60e1865118de067c0818c450f6e345428d8c1f0e4e0d2419240b388aa019204dc07d00de0004004809a810f01bc373807d0156021c04dc09b188502ae03e8a69013702fc1e39508810f01bc000808708aa2f6a03ec11b00f9021e37387ad00c901be1c3806f00be0004182905f00360634373971b20d24ae2037c06f02360e1c182807d802e05fa037cbe12da62a6a032c1c300be417c1bb88590fc6070c0668bd280bf017c0078c350c9a19e4af5857701f9017e00786790856017c01296d4806b00d409287bf001e19e421581ad00be00940378035024a1efc00786790856017c0128065064e310a032c035024a1efc3cf800f0cf210ac02f802514a2070c1bb88551076019405581a11e2626440fc82eb064e304a032c035024a1e7c02f80c2806b06bc032809500be009401a838714d100d602f8025026a017c0128035068a232405e4065801e19e4052842b280a0a3c00782290cc2088c078807900ca00440c781ab0b965352032c223280a122400788a300be009400c80f100f20c44a81884d186a084c3e6403580be00941148035051e4d0c15380651f7e01f4a448fd706220044650862d01fe547c3bd407d80ca003c7ef80351e32054c9a1828f0452198402a8eaf100a3f54083823880cb00d40a9842b054e003cad0805f004a019403e95e302b602540ba84bd2df2021a03ec00f2b42054c9a795dd0ca24e8a032c05f1bd641a403e93ac806b026c05c912700be009405e8853104e02e40078fdf04c624bc9b2829b053216bc01a80a500fa019201ac26300be009405e8851105621643f1800f1fbe08a433081c3016602c40648035055902ce9b2892f00be009400780d5015602ccaf58bf5175a10ac052919f00fa165a06ac05f175e1eb4061c00f004a555c63740bd86e20dbc0e18a6c8173017c51d8b8316a21eb40d792ee8137258400d87bc806b00d41df407dabba083c7bf406f870e3112032ca3b0c7a29ba02fc00f0d51016e2708092805f01bc00c800f1146054c05f82ab109a03ccad0805b00fe01f400b855502ca02f401783c52a39016e1a18152802f016c007867900b604dc04d8107002e019202dc1c90186493c05f80f30ca2019cb9f80d50392015400d88ab0026016c02f8705017203ec16c8c9306260c2c096813a81ab019c06a81c9018503569278d1d02365cfc05c40c382b62d8a053c04129b901be03f81530262050c57e80658262003c05f80f31836019420a89ee802f02fc07986512642003ca62934f114601bc1e5806700320ffc46280d5014e1224258800f219e08a4b8481cf004a4f1400b9476814f3ddc94e84e680df00fc32881532b69019e05f80f30ca2)))) (q (q (ReplayFast.packedGroup 6 0xc62019c0590005002e001819303021c8c189802301d202ac07e400382820294152828f0006013c0058f29204a394c8e98ffe801700541888003028202941528015007a00d4019800b04b6501411395030bce0a045b24033802202941528015045200f4b9c8033000600d4049814104b65014531800b16ca000411385ef0f7233a42f38aef0045013e05282a5002a0504001825b2c1600cc9f9403d814a0a940018f3f0282005412d8011031e08a4147960b280a4c1c9c280df016e38ac9f98d191266078c17182f505da12ec4018833111a00f4140862322da02349c784d514e100f6ad59735025650b477d8fb48007004405282a5031e050400a8229051e501418285ed00e2003c1258f43012600f402781e31006202440788d900a240044e494e72e5a15dc04c8e1507fa3a343a58f671fca5c7c2c5868318d61acc10487a90c8a000a028c00f01264f2c00793cd09aa47f45f9844300025a342bb8022809f3ca478d947d03ba5a3415c403d802a003c04980a5054a01c47a1824b0022063c0a08229051e582c6509405007a3ca47878e9f1e563c1c310805709b64f2a01ec07103c6200c391888d2d26013c7588ff3007a4f2c9e684bb00a1013e985848923fa566cb9680f8807b078c40587d91fca4604722400b8552582c46e80a5054a00540088229051e00f400583fd07f23c9467d80008017582c052828f054a004400a8229007a4c2c1f983fd07f21224000845d2e5a002c7cb8f9129ae023c39e400b9e7e063c0f1880310360ff43108271001650841338e4e807b3cfc0c78f1b1f1a39140f186211006206c138800b284100ce1888014803f11142218a5c802b050400a803d003e4c1c57b401f802a02941478033007a0044152801f02820d140408077237e45041718267009e04aa040c50f0d6211942bb8ce9001a00249658c85150d01de1478267009e3fc472280b51ecd013e985973723fa0fcc3c18eb320c6402a01ec03300e2389400a801f0282004405282a5051e32840c781e31006223401e804f20022724a32871f0aee069400685590aaa122425284e9010215c46af966d02223aaa027c03d002a0294147803300e2389400882a5031e078c40587d9100620cc00f81412c16501402780832e6e47f404280771c8a418c72a40779ed201da041c28f00e238940c781e31016219c9c0809b1c8900f600a80a5051e00cc0388e2500220a940c781e31016219c00f8141280a00f4027808327023914038828f1c4a063c0f1880b10ce020c9c0809b83ae3fca041c48901da47f2027c0711d7a3ac41f9930b1d6647f4047809a807b00f47088eb10782000423281ce807b00f47298e4507f20fcc0278000807b01c471281e31006223401e90291fe60f040008465061100f69e584bb00e200f49e680519fd647f4a09403da79612ec1e08efb000211949e687528067005400f814100220294152960b194250147948f0f1d3e188401e80711e563c6c0198f0725be249478a8993205651f2019c0711e563c6c7118f2900a2015c01981dd08ca0ae2019c0711e5600cc4c140579e363ca42db8f1d28fa3b4c4c9885f1e2a203c0b680570d02320a01ec0a5054a05040088e9f002a007c65094051c463c6c05b803d093a020a01ecf1b1e4e00cc48782671e56264c78a908d074a3c1a00ac01f014a0a9400a803d0107099c795403d8022029415280151d3e05046509405007a08c478d80b71326423478a403d814a0a9400a8f29007a023c78f83f31e3500f605282a502820054a02828f003e582c78780111d3e00f47948f1b01060ae404dd3ff09ee189462a40839e360dec3538e2301363c1c79485b70c42075474f828f1e461a1404188210ffe07f42eb88ff1e3a3c7cb4683f90001020e78d8e23112a219c0a5816907e612eca3e81dd04d23c7a01ec5ed1e521884287830503f24b7c4929601047e0aa478a82e3103250b44278837106a225440f88ff04e209bc78f928f0106330cb3684f11e450056a0280a5051e0a940088141003e099cb05801525065cdc8fe84891c4a08ec08580ed007a200c419809b25be021446e93a31391026e8d991c5093a4e32042cf1125be580446e82e3274600041fc8eb11fe6418ca168fb0802b5014052828f02823894040822d007a200c41980150c9220548738eb11fe62494b00873b1f610056a028141014a0a3c040823b002a15dc9d18ce9013623740068559094a021496f81b72b25021611691b3010a4e3200ac0010d6227241e09465242240ac00a91c4813708b49d184650f2e2374983900125be46cc042c9031ed9020671280a5051e394c7088e451caa00f41fc83f310060004724888d0aee33a43cb800d1c9a155406d966a809f1194724401f814a0a940278081003e05e41b280c72bca16640cd401f8102013c0a080a5054a0d1400f8365001a0514099894d010a564c87383fd1e61021618280850f720cc2042d2330ed61cd45548022803f020402780a519420d9418c800d24661844767801f23490206027801102820294152960b194250141ad809b028a04cc4a6808106320214077959b02fa0c142d38f6f05da4b7c7a888dd2d2e10bc22c872e81df3284b0580a5054a0504008804f06b6026c0408085280a136c9e594650626261c07e4085810a136cac184811cee04147988afa810b0c140be8f312b36) (q (ReplayFast.packedGroup 6 0x6600a8e531fe232840094017802a394c11b8ebd00e240a49cb81d7092a012c029901b279a3ffa00ac14700fd004e405886710061f1475e890f2b16124c80d842103be049c7ff400f9d7a00247948ff1001e0a3c2d280a502d64c2481280712052281c77286f1045a3f3c4928f72801f3ca42e0803700da078c831959300e240a2006c045011e249c49580a300e6500c0744009801200147f88093038e032c0478047079d00260028001213a011c02e93e0800b003c002803f0b520284002802b002d00160098003002a003400980090009005600a8013001a1c8c02840158006004a006c0270026003c33c800906320514099813f004a198400a8afd0062011c00687bf0aee115426d92611e0a00d473c8ae50b3a042403d840a801b004c013800f002a19e42158305001a00d400c94b6804f00ac0094025801a1aa43658013001e0c148f484e1004e19e4215803500320054a5b4019870e5992009c0130012139400087bb003219ea009c0251f9e004c01d808f1f8a0fcc7e040138072009401980cf001e00b40068013008e01ac2708dc525be55bc3d092c6807700e40128033019e0282016c039004a00cc3299445005a00e4012865300660034035803b25c6204415193d91f7d00ee0d481b500c2012483f40339c821224006800f0cc2010413284d71f9e3c5c83f922b0b7600ec32994451e264b940268fc300263f04ab7816918fa21a47e6880d2c020b3c08e959e804b00e401982652456009401dc03b0149009600780330072099483f84d7004a194ca228f1325ca013400993072c020474052404d80ee027a019c03300d600e4006800f009a19c42ef949102fe501496f84e101ba41fc9718b4d0381013603580250072135c68c9306806719e401c806b09ae13840194039801e00e406e922b007601ac1ea800f007203740358dc5245600ec33c930708565014032821e8077003c03e81c913a601aa01cc653288a02240068653001e41fc01c92e3019e421c9ec8d1d169a54240264039801a003c83f8f13007600e40538d1d169a0474a849711009b10149174039801a02141b3402d813a01da007c00f004201bc0088078801f01bc0068153001e0134016800300be4c1ca5b84650aee00aca11402d809a00ac02683050cc2000c01c940502a60024006802d001e52f4ad5938f01be52dc61a81710ea22b24062893d1595013603c8041019e01e402082a5008e0a84006800f2b4202849f0808b06824f647eb402f839a0132016c00f0cf200bc3308039005a0c1402b8317062206dc006800308f63f7c61a96652a62001ca99879a805f003c812402d801e19840178199007200b474c800d219a39e401b83c1010601a42f483af1266523400095eb0996020488c969921fe0fc488e8ae70c460e2c2aa91231e0613a4087402d8cc200e40178199001e06dc033802d00aa01e40f480e727c1019eb4c815280ab0104052801700f1013608d80dd029100663288a728017139400591dd1262024a005c0710e0e006404387b500161dc407580e480170064026800b0e3609843d08b0300361d7c39b820522661394979404d9c1a021c3da8771010e008402a86c109ba34ec13f400b80ce01340468707010e1ed40058bcf17d21cba026d4870017010c09e808d125a1ccc39b86bf0e0e02e4579871b00e2021c3da815501220134005409180860a9c92781391bd5023604386bf0d7602f472e8345015201c42729511178611747fe946c810f1aec35f8087015202f407240878eba24b202ac0870d821aec35f801b0f6a2a7c52a808d068a0d441a48b61178e026405e80a917c62fcc3b8850f01221f445f783d100a902666cc851b0c3a09f4060409197e2295405e8091015244c45cf8bf323c2341a046c6c100362a7c2728bf1003224dc5f940198d761afc054819d0031021e360801b0e6e1cd454f8a55178e00345f987b1010e21643fc8d8b069205349cf4087953e03445e3408583920254a744083810603ca02ac1bd0199004602a8010810702fc4124081836a09e203bc0550191017604a8b0880af0164015c027032600ac004802b012a1cfc079402b826600ac04a80f3004e2b9c20c8051800a19e2015c0270cc200ac18c800f007200340a3850f060a02548f4892102c100ae188802703923124002930700a1009e02a809500ee000c0ba91cb001a055c0ae8081010a0c540028057013a036407994ef011a00d4015805d1b8a009c0d1402b80ee000c0ba80552396020404281c9012a0c54002800d00ae0274079815729de023432880d9051e489c041842900560e9c06b84e7013207fc04385931f51021e04c9227239605ac12495d71d4602cc3d285ad010d02662d08c931d45020e03b800302ea01548e58081010a025418a8005001a015c04e80f302ae53bc04681590822020a046c65102ae334406196491b8a5a3c89c4085810a1c8c3dd8009012a053a042c0810631020e0a380e08103000c0ba815d00aa003491391cb0cc2025400780391836009c9c7407780aa07240ad80030329015e02b8345022605d202bc003028e3f7c72194b300a319e401ac42b001200d2027cbe1181a0404530403dae42159c4db8beb022d00ce68c816f01e5002e72e80d48007002c019867908561aa401a800b0066000c0c08679060a0254a8983db01e500d633080650072) (ReplayFast.packedGroup 5 0xd4c001810c801f001c00a800114c2004c50d80f7001a2954365960d0046003c18886db1499003e003801500022984b06800e8047005c00a800114c21e8c005817b144d003e07b8015000254c450d80170016298452885f303da1b6cba38a27149a2924aa195ad1816294c1808a5705460e4c848400b8896007c5284003812a03da000c0010aee009c00192b7001e1ee43b887330015003e00187d1001e32f4011400f80061ee42018aef0002136c161800e804f00a40524003800600a401c8001001e037426d81cd09ca1384017907f004e01c41bf803b082600d44f7403b8f72136c01784e509c21eba013c0dd005e1ee426d84e509c217bc0138291005e1ee426d84e50699009e3b58d3b1ced000601d8027000100ee00f8000807307340988037929a5522002c007000a013a00fc005003d00d6002803c806700145ee4031800a2fca016c005160500ae0028b64804f00145314025800a5742010c0050c2d006e0028aa6803300145de4017800a2972008c0051819003e002845a80174afc005800d800a016a005c0050126003c0388011054a0a840238021051e010c006800b270a4c1c2bb87eb0045002e00b8c1d00165894b7e8c24802f0d2c1a48c3700362aba006c00517e600247c594b71c863f4c8998fdf14ce4eac48780b1015a045442f400b8016171c006401180220a94007802104fe005c26c95c303be072c6504017801e0a942e39071003639743dc87d11942265a008c00f0012008400285c700e213942bb84db008600049c28bdd0cca56a477584aa801f0a841528021002600540e6800f2b3659d48fe972d0af2136c0c38bff00862724834400f854a004c1508047001e00449f080228023011c008400f800a2fcc00a81cd054a004c023800b001e428c5cf93e115fa3f5c84b811b157e287c2b387a90175005600280928027001402c4011a7c2155c5568fd6801f0a8402382a5003643a46508f5a801b47e436640098012394c09e800e80130024006806d2b26003c008838b04c204a4810400d801a003c0048f291fe201c4814801107163f3c8108237092e336a006cff100da0f04a738001000a003c6748021001a008a007c005002a394c00b8ff1001e409400994e707821774000872304ba0b1c67480228027001400a8e53002e003c812807120523fc475e891d1e523b941168f7304523c3439180d31f75003e7f88ebd002a394ca5e944b0012003c79495910032004c0b58096802f001400b8fcf002a394c75e8ff129ce52f41e09025000200247949293203624cc45084c5012602bc12b84170afe10b42be850c802f002400a8e531f9e3ca411b80172ea1))) (q (ReplayFast.packedGroup 3 0x5d1c5d180052a860ada004c0070006002c0e1800d001217cc31a812e80130054000802b0011003600a8355001a025454d400d86aa001c0058015000217cc04a8f3527b2301c549806311be23dc26d8aa1138213848d84007801e004c01680070622046c00a8095039a00dc0174007800e006400a80010022025400d86db001a00c2009c0130066003c00f800300ea005400080110386001c5a6875b033e0254081801a8027000c11480150002070c005800f000e00840128b4d1b3e2c7c42a802b102e01d40a840038006003e2728014800700540008a610006025429b8a1a8007005c0058015000229840078a370c6e) (q (ReplayFast.packedGroup 2 0x254003800b000217cc00284db001210dc54e83552382359c429877f11d61d542708be28013000c5f28aa106aa36fa000c005000e00540008be117da10dc26d8bfc800b000c0038015000200245f085f3012a2aac0028f3527b2301c00e8a92800b00540008009000e002c0018be10be6004c58386f50386) (ReplayFast.packedGroup 0 0xa87f50006001c00a8001000a02540714005802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36905 : (runProg 6 (evenMask 217) (s36905,get4 s36905 0) p36905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R Z7538 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z926,Z4688,Z926,Z926⟩,⟨(R u38 (R Z1946 u6 6) 38),(R (R Z5579 u26 26) u90 90),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z2678,Z6691,Z2678,Z2678⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3672,(R Z7690 u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨Z1063,(R Z5063 u100 100),Z1063,Z1063⟩,⟨Z2131,(R (R Z5975 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2912,Z6853,Z2912,Z2912⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3873,Z7816,(R (R Z485 u12 12) u26 26)⟩,⟨Z1392,(R (R Z5231 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2340,(R (R Z6238 u24 24) u88 88),Z2340,Z2340⟩,⟨(R Z3096 u44 44),Z7169,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2499 108),Z6459,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3241 63),Z7363,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,(R (R (R Z7562 u24 24) u88 88) u118 118),(R u65 Z26 65)⟩,⟨Z965,(R Z4764 u72 72),Z965,Z965⟩,⟨Z2024,(R Z5670 u100 100),Z2024,Z2024⟩,⟨(R u49 Z2707 49),Z6748,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z3719,(R Z7734 u98 98),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨(R u70 Z1108 70),(R (R Z5109 u26 26) u90 90),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R Z2158 u44 44),Z6018,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4000 u72 72),(R Z7851 u118 118),(R u79 Z551 79)⟩,⟨Z1464,(R Z5271 u100 100),Z1464,Z1464⟩,⟨(R u38 Z2357 38),Z6326,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u108 Z3116 108),(R (R Z7208 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4416 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,(R (R Z5429 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R Z6527 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7449 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z7628 u118 118),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),(R Z4795 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z2041 38),(R Z5783 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2806,(R (R Z6794 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R Z7756 u98 98),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z5177,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),Z6135,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3003,Z7107,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z608 76),Z4160,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1497,Z5306,Z1497,Z1497⟩,⟨Z2380,(R (R Z6371 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3166 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4496,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1831,(R (R Z5520 u26 26) u90 90),Z1831,Z1831⟩,⟨(R u49 Z2551 49),Z6571,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u96 96),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7651 u98 98),(R u65 Z126 65)⟩,⟨(R Z1022 u88 88),(R (R (R Z4825 u26 26) u72 72) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5850,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2859,Z6820,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R Z7792 u118 118),(R u65 Z434 65)⟩,⟨Z1287,Z5203,Z1287,Z1287⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6194 u98 98),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3045 127),Z7142,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4276 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5333 u26 26) u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6406,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,(R (R Z7307 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1918 u102 102),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6623 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R (R Z7520 u24 24) u88 88) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u1 Z7 1)⟩,⟨Z940,Z4704,Z940,Z940⟩,⟨Z1978,(R (R Z5583 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2686,(R Z6702 u118 118),Z2686,Z2686⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3684,(R (R Z7695 u98 98) u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1072,Z5070,Z1072,Z1072⟩,⟨Z2136,Z5986,Z2136,Z2136⟩,⟨(R u49 Z2926 49),Z6865,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3878,Z7827,(R u76 Z496 76)⟩,⟨(R u32 Z1401 32),Z5235,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2344,Z6271,Z2344,Z2344⟩,⟨Z3101,Z7176,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4396 u26 26) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u38 Z1723 38),Z5395,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2515 49),Z6483,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z970,(R Z4772 u72 72),Z970,Z970⟩,⟨Z2029,(R Z5764 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2743 113),(R Z6754 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z3738,(R Z7740 u98 98),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1129,(R (R Z5113 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2166 108),Z6026,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2966,(R (R Z7068 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z593 76),(R Z4018 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1478,(R Z5275 u100 100),Z1478,Z1478⟩,⟨Z2361,(R Z6342 u118 118),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4424,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z5465 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6539 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z7466 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7636,(R u65 Z69 65)⟩,⟨Z1004,(R (R (R Z4799 u26 26) u72 72) u90 90),Z1004,Z1004⟩,⟨(R u38 Z2045 38),(R Z5787 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2824 63),(R (R Z6798 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3773,(R (R Z7764 u98 98) u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1248,Z5188,Z1248,Z1248⟩,⟨(R u108 Z2219 108),Z6146,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3013 u90 90),Z7117,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z612 76),Z4184,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u32 Z1503 32),Z5310,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2387,(R (R Z6378 u24 24) u88 88),Z2387,Z2387⟩,⟨Z3188,(R Z7263 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4508,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1840 u44 44),(R (R Z5526 u26 26) u90 90),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6587,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3324,(R (R Z7506 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7663,(R u65 Z130 65)⟩,⟨Z1032,(R (R Z4864 u72 72) u100 100),Z1032,Z1032⟩,⟨Z2095,Z5868,Z2095,Z2095⟩,⟨(R Z2882 u24 24),Z6830,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7796 u118 118),(R u65 Z446 65)⟩,⟨Z1356,Z5207,Z1356,Z1356⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z7149,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4332 u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5337 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6418,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,(R (R Z7311 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z902,Z4640,Z902,Z902⟩,⟨Z1923,(R (R Z5563 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6639,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R (R (R Z7524 u24 24) u88 88) u98 98),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7549 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z950,Z4716,Z950,Z950⟩,⟨Z2004,Z5591,Z2004,Z2004⟩,⟨Z2695,(R (R Z6734 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z232 65),Z3701,Z7704,(R u65 Z232 65)⟩,⟨Z1081,Z5086,Z1081,Z1081⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R Z6872 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z3884,(R Z7832 u118 118),Z512⟩,⟨(R u76 Z1428 76),Z5243,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2349,(R (R Z6294 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3108,Z7195,Z3108,Z3108⟩⟩,⟨⟨Z716,(R (R Z4404 u26 26) u90 90),Z716,Z716⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R Z6495 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R (R Z7595 u98 98) u118 118),Z35⟩,⟨Z978,(R Z4780 u72 72),Z978,Z978⟩,⟨(R u38 Z2033 38),(R Z5770 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2756 38),(R Z6762 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3747,(R Z7745 u98 98),(R u15 Z308 15)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5153 u100 100),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2174 108),Z6110,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2987 u26 26),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4034 u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1482,Z5289,Z1482,Z1482⟩,⟨(R u38 Z2365 38),(R (R Z6354 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3151 127),Z7235,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4454,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R Z5472 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2543 49),(R Z6547 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7642,(R u1 Z91 1)⟩,⟨Z1011,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1011,Z1011⟩,⟨Z2049,Z5822,Z2049,Z2049⟩,⟨(R u127 Z2840 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3797,(R (R Z7768 u98 98) u118 118),(R Z378 u24 24)⟩,⟨Z1273,Z5193,Z1273,Z1273⟩,⟨Z2231,Z6158,Z2231,Z2231⟩,⟨(R Z3017 u90 90),(R Z7130 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4199 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1514 32),(R Z5317 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2396 u102 102),(R (R Z6388 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3197,(R Z7270 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4562 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z5531 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2598 49),(R Z6595 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,(R (R Z7511 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z153,Z3649,(R Z7671 u118 118),Z153⟩,⟨Z1046,(R Z4876 u72 72),Z1046,Z1046⟩,⟨Z2107,Z5951,Z2107,Z2107⟩,⟨Z2891,(R Z6841 u98 98),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),Z3854,Z7804,(R u65 Z452 65)⟩,⟨Z1371,Z5220,Z1371,Z1371⟩,⟨Z2326,Z6211,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z7155,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4352,Z690,Z690⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5344,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R Z2477 u44 44),Z6434,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3227 u118 118),(R (R Z7317 u24 24) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z912 u90 90),Z4656,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1929 38),(R (R Z5568 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2661,Z6658,Z2661,Z2661⟩,⟨Z3420,(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R (R Z7554 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z960,(R Z4751 u72 72),Z960,Z960⟩,⟨Z2010,Z5636,Z2010,Z2010⟩,⟨(R Z2699 u100 100),Z6741,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,Z7714,(R u65 Z239 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5103 u26 26) u90 90),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2154,Z6006,Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R Z6881 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z3919 u26 26) u90 90),(R Z7840 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5254,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2353 38),(R Z6310 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3112,(R (R Z7204 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4412 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z5417,Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z6507,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7610 u118 118),(R u1 Z43 1)⟩,⟨Z985,(R Z4786 u72 72),Z985,Z985⟩,⟨Z2037,(R Z5775 u100 100),Z2037,Z2037⟩,⟨(R u38 Z2769 38),Z6776,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z7751 u98 98),(R u15 Z320 15)⟩,⟨Z1174,Z5171,Z1174,Z1174⟩,⟨(R Z2187 u98 98),Z6119,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2991 u26 26),(R (R Z7091 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4134 u26 26) u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1493,Z5295,Z1493,Z1493⟩,⟨Z2371,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2371,Z2371⟩,⟨(R u127 Z3162 127),(R Z7249 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4476 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1824,(R (R Z5514 u26 26) u90 90),Z1824,Z1824⟩,⟨(R u49 Z2547 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7646 u98 98),(R u65 Z115 65)⟩,⟨(R Z1018 u88 88),(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5843,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6814,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z7783,(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z5198 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2274 108),Z6166,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),(R Z7136 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4258 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,(R (R Z5327 u26 26) u90 90),Z1534,Z1534⟩,⟨(R Z2400 u102 102),(R (R (R Z6395 u24 24) u88 88) u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3202,(R Z7288 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7515 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3663,(R Z7685 u118 118),(R Z166 u12 12)⟩,⟨Z1053,(R Z4898 u72 72),Z1053,Z1053⟩,⟨Z2122,Z5963,Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6846 u98 98) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z3861,Z7812,(R Z481 u12 12)⟩,⟨Z1382,(R (R Z5227 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2330,Z6223,Z2330,Z2330⟩,⟨(R Z3092 u44 44),Z7160,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4370 u26 26) u90 90),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1659,(R Z5374 u100 100),Z1659,Z1659⟩,⟨(R u108 Z2492 108),(R Z6442 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3233 63),Z7340,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z917,Z4672,Z917,Z917⟩,⟨(R u38 Z1936 38),(R (R Z5573 u26 26) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2667,(R Z6666 u118 118),Z2667,Z2667⟩,⟨Z3456,(R (R Z7533 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R (R Z7539 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨(R u38 (R Z1948 u6 6) 38),(R (R Z5580 u26 26) u90 90),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2680,(R Z6694 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z194,Z3677,(R Z7691 u98 98),Z194⟩,⟨Z1064,Z5066,Z1064,Z1064⟩,⟨Z2133,Z5978,Z2133,Z2133⟩,⟨(R u49 Z2917 49),(R Z6854 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3874,(R Z7817 u118 118),(R u76 Z486 76)⟩,⟨Z1393,(R (R Z5232 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2341,(R Z6255 u98 98),Z2341,Z2341⟩,⟨(R Z3097 u44 44),(R Z7170 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2504,Z6462,Z2504,Z2504⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7379,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7563 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z966,(R Z4767 u72 72),Z966,Z966⟩,⟨Z2025,Z5691,Z2025,Z2025⟩,⟨(R u49 Z2719 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3721,(R Z7737 u98 98),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u70 Z1110 70),(R (R Z5110 u26 26) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2162 u44 44),Z6019,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2958 113),(R Z7058 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4004 u72 72),(R Z7852 u118 118),(R u79 Z555 79)⟩,⟨Z1465,(R Z5272 u100 100),Z1465,Z1465⟩,⟨Z2358,Z6327,Z2358,Z2358⟩,⟨(R u108 Z3117 108),(R (R Z7209 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4418 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1791,(R (R Z5430 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z6530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R (R Z7451 u98 98) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,(R Z7633 u98 98),(R u65 Z64 65)⟩,⟨Z998,(R Z4796 u72 72),Z998,Z998⟩,⟨(R u38 Z2042 38),(R Z5784 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2814 63),(R (R Z6795 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R (R Z7757 u98 98) u118 118),(R u79 Z346 79)⟩,⟨Z1181,Z5183,Z1181,Z1181⟩,⟨(R Z2214 u44 44),Z6138,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3005,(R Z7108 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4168,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1499,Z5307,Z1499,Z1499⟩,⟨Z2381,(R (R Z6374 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3175,(R Z7256 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4498,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1834,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1834,Z1834⟩,⟨(R u113 Z2569 113),Z6575,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R Z7503 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7653,(R u65 Z127 65)⟩,⟨Z1023,(R Z4842 u72 72),Z1023,Z1023⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨Z2870,Z6822,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3830,Z7793,(R u65 Z437 65)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6195 u98 98),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3049 127),(R Z7143 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4314 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5334 u26 26) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,(R (R Z7308 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z887,Z4634,Z887,Z887⟩,⟨(R Z1919 u102 102),(R (R Z5559 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6624 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R Z7521 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R (R Z7545 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨Z1999,(R (R Z5584 u26 26) u90 90),Z1999,Z1999⟩,⟨Z2688,(R Z6703 u118 118),Z2688,Z2688⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3686,Z7698,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1074,Z5071,Z1074,Z1074⟩,⟨Z2141,(R Z5990 u98 98),Z2141,Z2141⟩,⟨(R u49 Z2927 49),Z6866,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z498 76),Z3880,(R Z7828 u118 118),(R u76 Z498 76)⟩,⟨Z1403,(R Z5237 u100 100),Z1403,Z1403⟩,⟨Z2345,Z6279,Z2345,Z2345⟩,⟨(R u108 Z3105 108),Z7181,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4398 u26 26) u90 90),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u38 Z1725 38),Z5399,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2518 49),(R Z6486 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,Z7567,(R u65 Z31 65)⟩,⟨Z972,(R (R Z4774 u72 72) u100 100),Z972,Z972⟩,⟨Z2030,(R Z5766 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z6755,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3739,(R Z7741 u98 98),Z300⟩,⟨Z1142,(R (R Z5114 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2168,Z6102,Z2168,Z2168⟩,⟨Z2968,(R (R Z7082 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z594 76),(R Z4024 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1479,(R Z5276 u100 100),Z1479,Z1479⟩,⟨(R u38 Z2362 38),(R Z6343 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4440,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5466 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6540 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R Z7484 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z7639,Z88⟩,⟨Z1005,(R (R Z4803 u72 72) u100 100),Z1005,Z1005⟩,⟨(R u38 Z2046 38),(R Z5788 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2826 63),(R (R Z6799 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z375 u6 6),Z3774,(R Z7765 u98 98),(R Z375 u6 6)⟩,⟨(R Z1256 u26 26),Z5189,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2223 108),Z6147,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3014 u90 90),Z7121,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨(R u32 Z1504 32),Z5311,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2390,(R (R Z6379 u24 24) u88 88),Z2390,Z2390⟩,⟨Z3194,Z7265,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z788 79),Z4512,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1843 u44 44),(R (R Z5528 u26 26) u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2594,Z6590,Z2594,Z2594⟩,⟨Z3325,(R (R Z7508 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z7665 u118 118),Z139⟩,⟨Z1037,(R (R Z4865 u72 72) u100 100),Z1037,Z1037⟩,⟨Z2096,Z5871,Z2096,Z2096⟩,⟨(R Z2883 u24 24),Z6832,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,Z7797,(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),(R (R Z5208 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2300,Z6203,Z2300,Z2300⟩,⟨(R u127 Z3057 127),Z7151,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4340,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5338 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,Z6422,Z2454,Z2454⟩,⟨(R Z3224 u118 118),(R (R Z7313 u24 24) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z903,Z4644,Z903,Z903⟩,⟨(R u38 Z1925 38),(R (R Z5564 u26 26) u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2645,Z6642,Z2645,Z2645⟩,⟨Z3415,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u65 Z19 65)⟩,⟨Z951,Z4720,Z951,Z951⟩,⟨Z2006,(R Z5613 u100 100),Z2006,Z2006⟩,⟨(R Z2696 u100 100),(R Z6738 u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,Z7708,(R u65 Z233 65)⟩,⟨Z1083,(R (R Z5088 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨(R u113 Z2940 113),Z6878,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3885,Z7837,(R u15 Z530 15)⟩,⟨Z1429,Z5246,Z1429,Z1429⟩,⟨(R u38 Z2350 38),Z6298,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3109 108),Z7198,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4406 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1770,Z5413,Z1770,Z1770⟩,⟨(R u113 Z2527 113),Z6498,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z7601,(R u1 Z37 1)⟩,⟨Z979,(R Z4782 u72 72),Z979,Z979⟩,⟨(R u38 Z2034 38),(R Z5771 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2761 38),(R (R Z6765 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3749,(R Z7747 u98 98),(R u15 Z309 15)⟩,⟨Z1167,(R Z5154 u100 100),Z1167,Z1167⟩,⟨(R u108 Z2175 108),(R (R Z6114 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2988 u26 26),(R (R Z7087 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4036 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨(R u38 Z2366 38),(R (R Z6358 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3152 127),Z7241,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4456,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u49 Z2544 49),(R Z6555 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7494 u24 24) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7643 u98 98),(R u1 Z92 1)⟩,⟨Z1012,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1012,Z1012⟩,⟨Z2050,Z5823,Z2050,Z2050⟩,⟨(R u127 Z2841 127),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3799,Z7773,(R (R Z379 u6 6) u24 24)⟩,⟨Z1274,(R (R Z5194 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨Z3018,(R Z7131 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4200 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1515 32),Z5320,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2397,(R (R Z6390 u24 24) u88 88),Z2397,Z2397⟩,⟨Z3198,Z7274,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2607 49),Z6598,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3351,(R (R (R Z7512 u24 24) u88 88) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z154,Z3651,Z7677,Z154⟩,⟨Z1048,(R Z4879 u72 72),Z1048,Z1048⟩,⟨Z2108,Z5958,Z2108,Z2108⟩,⟨Z2902,(R Z6842 u98 98),Z2902,Z2902⟩⟩,⟨⟨Z455,Z3858,Z7805,Z455⟩,⟨Z1375,(R (R Z5222 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2327,Z6218,Z2327,Z2327⟩,⟨Z3068,(R Z7156 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z692 u6 6),Z4356,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5345,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2478,Z6435,Z2478,Z2478⟩,⟨(R Z3228 u118 118),(R (R (R Z7318 u24 24) u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z913,Z4660,Z913,Z913⟩,⟨(R u38 Z1930 38),(R (R Z5569 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2664,Z6659,Z2664,Z2664⟩,⟨Z3451,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u65 Z23 65)⟩,⟨Z961,(R (R (R Z4754 u26 26) u72 72) u90 90),Z961,Z961⟩,⟨Z2013,Z5648,Z2013,Z2013⟩,⟨Z2700,Z6744,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z281 70),Z3710,Z7727,(R u70 Z281 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R Z5105 u26 26) u90 90) u100 100),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2155,Z6007,Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z6882,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3922,Z7841,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨Z2354,(R Z6311 u98 98),Z2354,Z2354⟩,⟨(R u108 Z3113 108),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4413 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R (R Z5419 u26 26) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z6510,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7616 u118 118),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4789 u72 72) u100 100),Z986,Z986⟩,⟨Z2038,(R Z5779 u100 100),Z2038,Z2038⟩,⟨(R u38 Z2770 38),(R (R Z6779 u24 24) u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R (R Z7752 u98 98) u118 118),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z5173,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z2992,(R (R Z7092 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4136 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1494,Z5296,Z1494,Z1494⟩,⟨Z2375,(R (R Z6366 u24 24) u88 88),Z2375,Z2375⟩,⟨(R u127 Z3163 127),(R Z7250 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4482,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1825,(R (R Z5517 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u49 Z2548 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7648 u98 98),(R u65 Z116 65)⟩,⟨(R Z1019 u88 88),(R (R (R Z4822 u26 26) u72 72) u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5844,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2850 127),(R Z6816 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3826,Z7784,(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),Z5200,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6174,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3025 63),Z7137,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4260 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,(R (R Z5328 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6398 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R Z7290 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4588 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2622 113),Z6618,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R (R Z7516 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3665,(R Z7687 u118 118),(R Z167 u12 12)⟩,⟨Z1057,(R Z4900 u72 72),Z1057,Z1057⟩,⟨Z2125,Z5967,Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6847 u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3864,(R Z7813 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨Z1388,(R (R Z5228 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2331,(R Z6226 u118 118),Z2331,Z2331⟩,⟨Z3093,Z7162,Z3093,Z3093⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4372 u26 26) u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5375 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2495,Z6446,Z2495,Z2495⟩,⟨(R u63 Z3234 63),(R Z7356 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨(R u38 Z1938 38),(R (R Z5575 u26 26) u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2669,(R Z6667 u118 118),Z2669,Z2669⟩,⟨Z3460,(R (R Z7535 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R Z7540 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨(R u38 (R Z1950 u6 6) 38),(R (R Z5581 u26 26) u90 90),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2682,(R Z6695 u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z212 1),Z3680,(R Z7693 u98 98),(R u1 Z212 1)⟩,⟨Z1070,Z5068,Z1070,Z1070⟩,⟨Z2134,Z5982,Z2134,Z2134⟩,⟨(R u49 Z2920 49),Z6855,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3875,Z7819,(R u76 Z489 76)⟩,⟨Z1394,(R (R Z5233 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2342,Z6263,Z2342,Z2342⟩,⟨Z3099,Z7171,Z3099,Z3099⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5381 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),Z6467,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z7387,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R (R (R Z7564 u24 24) u88 88) u118 118),(R u65 Z28 65)⟩,⟨Z967,(R Z4768 u72 72),Z967,Z967⟩,⟨Z2027,Z5692,Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6752,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z3733,(R Z7738 u98 98),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R u70 Z1119 70),(R (R Z5111 u26 26) u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 Z2163 108),(R Z6022 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,Z7062,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4010 u72 72) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u31 31),(R Z5273 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2359 38),Z6334,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3119,(R (R Z7211 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4419 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z5436,Z1809,Z1809⟩,⟨(R u113 Z2536 113),(R Z6534 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z7457,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3587,Z7634,(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,(R Z4797 u72 72),Z999,Z999⟩,⟨(R u38 Z2043 38),(R Z5785 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z349 u72 72),Z3765,(R Z7758 u98 98),(R Z349 u72 72)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z6139,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3008,Z7112,Z3008,Z3008⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4172,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨Z2384,(R (R Z6375 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3177,Z7261,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z767 15),Z4500,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1837,(R (R Z5524 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2571 113),Z6578,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R (R Z7504 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7657,(R u65 Z128 65)⟩,⟨Z1025,(R (R Z4860 u72 72) u100 100),Z1025,Z1025⟩,⟨Z2084,Z5853,Z2084,Z2084⟩,⟨Z2871,Z6826,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R Z7794 u118 118),(R u65 Z440 65)⟩,⟨Z1343,Z5205,Z1343,Z1343⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6198,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3050 127),Z7146,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4316 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5335 u26 26) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6411 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3216,(R (R Z7309 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z888 u26 26),Z4636,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),(R (R Z5560 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6626,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R Z7546 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z948,Z4710,Z948,Z948⟩,⟨Z2001,(R (R Z5585 u26 26) u90 90),Z2001,Z2001⟩,⟨Z2691,Z6706,Z2691,Z2691⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3697,Z7701,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1075,Z5072,Z1075,Z1075⟩,⟨Z2142,(R Z5991 u98 98),Z2142,Z2142⟩,⟨(R u49 Z2929 49),(R Z6867 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z500 76),Z3881,Z7829,(R u76 Z500 76)⟩,⟨(R u32 Z1412 32),Z5240,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2347,Z6283,Z2347,Z2347⟩,⟨Z3106,Z7185,Z3106,Z3106⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4400 u26 26) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u38 Z1729 38),Z5400,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2524 49),(R Z6487 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R Z7591 u98 98),(R u65 Z32 65)⟩,⟨Z973,(R Z4776 u72 72),Z973,Z973⟩,⟨(R u38 Z2031 38),(R Z5768 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2745 113),Z6757,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R Z7742 u98 98),(R u15 Z302 15)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5131,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2169,Z6103,Z2169,Z2169⟩,⟨Z2976,(R (R Z7083 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4028 u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1480,Z5285,Z1480,Z1480⟩,⟨(R u38 Z2363 38),Z6346,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3138 63),Z7227,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4448,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z5469 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2541,(R Z6543 u98 98),Z2541,Z2541⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7489 u24 24) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,Z7640,(R u1 Z89 1)⟩,⟨Z1006,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1006,Z1006⟩,⟨Z2047,Z5819,Z2047,Z2047⟩,⟨(R u127 Z2834 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3793,(R (R Z7766 u98 98) u118 118),(R (R Z376 u6 6) u24 24)⟩,⟨(R Z1259 u26 26),Z5190,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),Z6154,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3015 u90 90),(R Z7128 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4197 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨Z2393,(R (R Z6386 u24 24) u88 88),Z2393,Z2393⟩,⟨Z3195,Z7268,Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4558 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1844 u44 44),(R (R Z5529 u26 26) u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2595 49),Z6591,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,(R (R Z7509 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7669,Z141⟩,⟨Z1038,(R (R Z4866 u72 72) u100 100),Z1038,Z1038⟩,⟨Z2104,Z5883,Z2104,Z2104⟩,⟨(R Z2884 u24 24),Z6836,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,Z7800,(R u65 Z449 65)⟩,⟨Z1369,(R Z5212 u100 100),Z1369,Z1369⟩,⟨Z2318,Z6207,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z7152,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z677,Z4344,Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5339 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2475 u44 44),Z6423,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3225 u118 118),(R (R Z7314 u24 24) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z906,Z4648,Z906,Z906⟩,⟨(R u38 Z1926 38),(R (R Z5565 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2647,Z6643,Z2647,Z2647⟩,⟨Z3417,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7551 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z952,Z4724,Z952,Z952⟩,⟨Z2007,(R Z5615 u100 100),Z2007,Z2007⟩,⟨(R Z2697 u100 100),Z6739,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7709,(R u65 Z237 65)⟩,⟨Z1085,(R Z5092 u100 100),Z1085,Z1085⟩,⟨Z2146,Z5999,Z2146,Z2146⟩,⟨(R u113 Z2943 113),(R Z6879 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,(R Z7838 u118 118),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),(R Z5248 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨Z3110,(R (R Z7202 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z720,(R (R Z4408 u26 26) u90 90),Z720,Z720⟩,⟨Z1773,Z5415,Z1773,Z1773⟩,⟨(R u113 Z2528 113),Z6499,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R Z7603 u118 118),(R u1 Z38 1)⟩,⟨Z980,(R Z4783 u72 72),Z980,Z980⟩,⟨Z2035,(R Z5772 u100 100),Z2035,Z2035⟩,⟨(R u38 Z2767 38),Z6767,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3756,(R Z7748 u98 98),(R u15 Z314 15)⟩,⟨Z1168,(R Z5155 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2178 108),(R (R Z6115 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2989 u26 26),(R (R Z7088 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4038 u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1491,Z5291,Z1491,Z1491⟩,⟨Z2367,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z7245,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R (R Z5509 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u49 Z2545 49),(R Z6558 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R Z7644 u98 98),(R u1 Z102 1)⟩,⟨Z1016,(R (R (R Z4819 u26 26) u72 72) u90 90),Z1016,Z1016⟩,⟨Z2064,Z5824,Z2064,Z2064⟩,⟨(R u127 Z2846 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3800,Z7779,Z406⟩,⟨Z1277,Z5195,Z1277,Z1277⟩,⟨(R u108 Z2269 108),(R Z6162 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3019 63),(R Z7133 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4228,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),Z5325,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2398 u102 102),(R (R Z6391 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,Z7275,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1879 38),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2609 49),Z6603,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,(R (R Z7513 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3654,(R Z7683 u118 118),Z160⟩,⟨Z1051,(R Z4885 u72 72),Z1051,Z1051⟩,⟨Z2109,Z5959,Z2109,Z2109⟩,⟨(R Z2906 u118 118),(R Z6844 u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z459,Z3859,(R Z7806 u118 118),Z459⟩,⟨Z1376,(R (R Z5223 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2328,Z6219,Z2328,Z2328⟩,⟨Z3071,Z7157,Z3071,Z3071⟩⟩,⟨⟨(R Z695 u6 6),Z4364,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5348,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2479 u44 44),Z6438,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3229 u118 118),(R (R Z7319 u24 24) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z914 u90 90),Z4664,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1932 38),(R (R Z5570 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2665,Z6662,Z2665,Z2665⟩,⟨Z3452,(R (R Z7531 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R (R Z7556 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z962,(R (R Z4758 u72 72) u100 100),Z962,Z962⟩,⟨Z2016,(R Z5665 u100 100),Z2016,Z2016⟩,⟨(R u49 Z2701 49),Z6745,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3716,(R Z7728 u118 118),(R u70 Z290 70)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5107 u26 26) u90 90),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2156,Z6014,Z2156,Z2156⟩,⟨(R u113 Z2953 113),(R Z6883 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7849 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R Z5269 u100 100),Z1452,Z1452⟩,⟨Z2355,Z6314,Z2355,Z2355⟩,⟨(R u108 Z3114 108),(R (R Z7206 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4414 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1787,Z1787⟩,⟨(R u113 Z2532 113),Z6519,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z7619,(R u1 Z45 1)⟩,⟨Z990,(R Z4791 u72 72),Z990,Z990⟩,⟨Z2039,(R Z5780 u100 100),Z2039,Z2039⟩,⟨(R u38 Z2773 38),Z6789,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R Z7753 u98 98),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),Z5174,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,(R Z6130 u98 98),Z2204,Z2204⟩,⟨Z2997,(R (R (R Z7093 u24 24) u88 88) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4140,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1495,Z5297,Z1495,Z1495⟩,⟨Z2377,(R (R Z6367 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3164 127),(R Z7253 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4484,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R (R Z5518 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u49 Z2549 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7649 u98 98),(R u65 Z117 65)⟩,⟨Z1020,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1020,Z1020⟩,⟨(R (R Z2080 u72 72) u102 102),Z5846,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3827,(R Z7785 u118 118),(R u1 Z420 1)⟩,⟨(R Z1285 u90 90),Z5201,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z6178 u24 24) u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3035 63),Z7138,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4266,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6399 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R Z7292 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4624,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2623 113),Z6619,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R (R Z7518 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3668,(R Z7688 u98 98),(R u76 Z175 76)⟩,⟨Z1058,(R (R Z5059 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2128,Z5970,Z2128,Z2128⟩,⟨(R Z2910 u88 88),Z6849,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3866,Z7814,(R (R Z483 u12 12) u26 26)⟩,⟨Z1389,(R (R Z5229 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2338,(R Z6227 u118 118),Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z7167,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,(R (R Z4374 u26 26) u90 90),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2497 108),Z6450,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3237 63),(R Z7358 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z924,Z4680,Z924,Z924⟩,⟨(R u38 Z1941 38),(R (R Z5576 u26 26) u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2670,Z6670,Z2670,Z2670⟩,⟨Z3464,(R (R Z7536 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R (R Z7542 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z939,Z4700,Z939,Z939⟩,⟨Z1977,(R (R Z5582 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2684,Z6698,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z213 1),Z3683,(R Z7694 u98 98),(R u1 Z213 1)⟩,⟨Z1071,Z5069,Z1071,Z1071⟩,⟨Z2135,Z5983,Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z6856,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z492,Z3876,Z7822,Z492⟩,⟨(R u32 Z1399 32),(R (R Z5234 u26 26) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2343,Z6267,Z2343,Z2343⟩,⟨(R u108 Z3100 108),(R (R Z7174 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z710,(R (R Z4392 u26 26) u90 90),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5393,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),Z6479,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R Z7393 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R (R Z7565 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z969,(R (R (R Z4770 u26 26) u72 72) u90 90),Z969,Z969⟩,⟨Z2028,(R Z5761 u100 100),Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6753,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3735,(R (R Z7739 u98 98) u118 118),(R (R u70 Z298 70) u102 102)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5112 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2165 108),(R Z6023 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z7067,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4012 u72 72) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u31 31),(R Z5274 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2360,Z6338,Z2360,Z2360⟩,⟨Z3124,(R (R Z7212 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4420 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,Z5447,Z1810,Z1810⟩,⟨(R u113 Z2537 113),(R Z6535 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7465,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3589,Z7635,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,(R Z4798 u72 72),Z1000,Z1000⟩,⟨(R u38 Z2044 38),(R Z5786 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2823 63),(R (R Z6797 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z360,Z3767,(R Z7763 u98 98),Z360⟩,⟨Z1247,Z5186,Z1247,Z1247⟩,⟨(R u108 Z2218 108),Z6143,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3012,Z7114,Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4176,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u32 Z1502 32),Z5309,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2386,(R (R Z6376 u24 24) u88 88),Z2386,Z2386⟩,⟨Z3182,Z7262,Z3182,Z3182⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4502,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1839 u44 44),(R (R Z5525 u26 26) u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2576 113),Z6579,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,(R (R Z7505 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7660,(R u65 Z129 65)⟩,⟨Z1031,(R (R Z4861 u72 72) u100 100),Z1031,Z1031⟩,⟨Z2089,Z5865,Z2089,Z2089⟩,⟨(R Z2881 u24 24),(R Z6829 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,Z7795,(R u65 Z441 65)⟩,⟨Z1355,Z5206,Z1355,Z1355⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6199,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3051 127),Z7148,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5336 u26 26) u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6414,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z889 u26 26),Z4638,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1922 u102 102),(R (R Z5562 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6631,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R (R Z7548 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z949,Z4712,Z949,Z949⟩,⟨Z2002,(R (R Z5586 u26 26) u90 90),Z2002,Z2002⟩,⟨(R Z2694 u100 100),(R Z6710 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3699,Z7702,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1076,(R (R Z5074 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2143,Z5994,Z2143,Z2143⟩,⟨(R u49 Z2930 49),Z6870,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z510 u90 90),Z3882,Z7831,(R Z510 u90 90)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5241,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2348,(R Z6287 u118 118),Z2348,Z2348⟩,⟨(R u108 Z3107 108),(R (R Z7188 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4402 u26 26) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1736,Z5401,Z1736,Z1736⟩,⟨(R u113 Z2525 113),(R Z6494 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7593 u98 98),(R u65 Z34 65)⟩,⟨Z974,(R Z4777 u72 72),Z974,Z974⟩,⟨(R u38 Z2032 38),(R Z5769 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2750 u118 118),Z6761,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R Z7744 u98 98),(R u15 Z305 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5150 u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2172,Z6107,Z2172,Z2172⟩,⟨Z2977,(R (R Z7084 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z599 76),(R Z4032 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1481,Z5288,Z1481,Z1481⟩,⟨Z2364,(R (R Z6350 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z7231,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4452,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R Z5471 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2542 49),(R Z6544 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R Z7641 u118 118),(R u1 Z90 1)⟩,⟨Z1010,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1010,Z1010⟩,⟨Z2048,Z5820,Z2048,Z2048⟩,⟨(R u127 Z2837 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3794,(R Z7767 u98 98),(R (R Z377 u6 6) u24 24)⟩,⟨(R Z1260 u26 26),Z5192,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2225 108),Z6155,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3016 u90 90),(R Z7129 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4198 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5313 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2395 u102 102),(R (R Z6387 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3196,Z7269,Z3196,Z3196⟩⟩,⟨⟨Z811,(R Z4560 u100 100),Z811,Z811⟩,⟨Z1871,(R (R Z5530 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2597 49),(R Z6594 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,(R (R (R Z7510 u24 24) u88 88) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3645,Z7670,Z148⟩,⟨Z1045,(R (R Z4867 u72 72) u100 100),Z1045,Z1045⟩,⟨Z2105,(R (R Z5899 u24 24) u88 88),Z2105,Z2105⟩,⟨(R Z2885 u24 24),(R Z6839 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,Z7802,(R u65 Z450 65)⟩,⟨Z1370,Z5218,Z1370,Z1370⟩,⟨Z2319,Z6210,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z7154,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z683,Z4348,Z683,Z683⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5342 u100 100),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R Z2476 u44 44),Z6426,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3226,(R (R Z7316 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z911 u90 90),Z4652,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1927 38),(R (R Z5567 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2655,(R Z6647 u118 118),Z2655,Z2655⟩,⟨Z3418,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R (R Z7553 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z953,Z4732,Z953,Z953⟩,⟨Z2009,Z5628,Z2009,Z2009⟩,⟨(R Z2698 u100 100),Z6740,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,(R Z7710 u118 118),(R u65 Z238 65)⟩,⟨Z1094,(R (R Z5102 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2153,Z6003,Z2153,Z2153⟩,⟨(R u113 Z2946 113),Z6880,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z3918 u26 26) u90 90),Z7839,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1440 76),Z5251,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2352,Z6306,Z2352,Z2352⟩,⟨(R u108 Z3111 108),(R (R Z7203 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4410 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1774,Z5416,Z1774,Z1774⟩,⟨(R u113 Z2529 113),Z6503,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,Z7609,(R u1 Z39 1)⟩,⟨Z984,(R (R (R Z4785 u26 26) u72 72) u90 90),Z984,Z984⟩,⟨Z2036,(R Z5773 u100 100),Z2036,Z2036⟩,⟨Z2768,Z6772,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z317 15),Z3758,(R Z7750 u98 98),(R u15 Z317 15)⟩,⟨Z1171,(R Z5156 u100 100),Z1171,Z1171⟩,⟨Z2181,Z6118,Z2181,Z2181⟩,⟨(R Z2990 u26 26),(R (R Z7089 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4044 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1492,Z5294,Z1492,Z1492⟩,⟨(R u38 Z2368 38),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3154 127),(R Z7248 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4468,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1822,Z1822⟩,⟨(R u49 Z2546 49),(R Z6559 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7645 u98 98),(R u1 Z104 1)⟩,⟨(R Z1017 u88 88),(R (R (R Z4820 u26 26) u72 72) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5839,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6808 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,Z7781,(R u1 Z411 1)⟩,⟨Z1280,Z5196,Z1280,Z1280⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6163 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3023 63),(R Z7134 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4248,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u26 26),Z5326,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2399 u102 102),(R (R (R Z6394 u24 24) u88 88) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3201,(R Z7276 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4576 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1880 38),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2610 49),Z6607,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,(R (R Z7514 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3661,Z7684,(R Z165 u12 12)⟩,⟨Z1052,(R Z4888 u72 72),Z1052,Z1052⟩,⟨Z2116,Z5962,Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6845 u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3860,Z7807,(R (R Z480 u12 12) u26 26)⟩,⟨Z1381,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1381,Z1381⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨Z3086,Z7159,Z3086,Z3086⟩⟩,⟨⟨(R Z696 u6 6),Z4368,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5356,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u108 Z2491 108),Z6439,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3232 63),Z7336,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z915 u90 90),Z4668,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1935 38),(R (R Z5571 u26 26) u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2666,Z6663,Z2666,Z2666⟩,⟨Z3455,(R (R Z7532 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7561 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z964,(R Z4761 u72 72),Z964,Z964⟩,⟨Z2019,(R Z5668 u100 100),Z2019,Z2019⟩,⟨(R u49 Z2706 49),(R Z6746 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3718,(R Z7733 u98 98),(R (R u70 Z294 70) u72 72)⟩,⟨Z1107,(R (R Z5108 u26 26) u90 90),Z1107,Z1107⟩,⟨(R Z2157 u44 44),Z6015,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2955 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7850,(R u79 Z550 79)⟩,⟨Z1455,(R Z5270 u100 100),Z1455,Z1455⟩,⟨(R u38 Z2356 38),Z6318,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3115,(R (R Z7207 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4415 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R (R Z5424 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2533 113),Z6522,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7425,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3582,(R Z7621 u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z992 u24 24),(R Z4792 u72 72),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2040,(R Z5781 u100 100),Z2040,Z2040⟩,⟨Z2775,(R (R Z6793 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R Z7755 u98 98),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z5176,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6131 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3002,(R (R Z7094 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4152 u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨Z2378,(R (R Z6370 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u127 Z3165 127),(R Z7254 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4492,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1830,(R (R Z5519 u26 26) u90 90),Z1830,Z1830⟩,⟨(R u49 Z2550 49),(R Z6566 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R Z7650 u98 98) u118 118),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z4824 u26 26) u72 72) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5849,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2855,(R Z6819 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3828,Z7791,(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z5202,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2280 108),Z6187,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3037 63),Z7141,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4274 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1546,(R (R Z5332 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6402,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,(R (R Z7293 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4628,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1912,Z1912⟩,⟨(R u113 Z2624 113),(R Z6622 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R Z7519 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3670,(R Z7689 u98 98),(R u76 Z181 76)⟩,⟨Z1059,Z5060,Z1059,Z1059⟩,⟨Z2130,(R (R Z5974 u24 24) u88 88),Z2130,Z2130⟩,⟨(R (R Z2911 u88 88) u118 118),Z6852,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3868,(R Z7815 u118 118),(R Z484 u26 26)⟩,⟨Z1390,(R (R Z5230 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2339,Z6230,Z2339,Z2339⟩,⟨(R Z3095 u44 44),(R Z7168 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z704,(R (R Z4376 u26 26) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2498 108),(R Z6455 u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3238 63),(R Z7361 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z925,Z4684,Z925,Z925⟩,⟨(R u38 Z1945 38),(R (R Z5577 u26 26) u90 90),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2671,Z6690,Z2671,Z2671⟩,⟨Z3465,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36905 ok36905)
