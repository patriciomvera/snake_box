import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30879 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 828753597881057318) (lf 155653)) (node (lf 6510092321) (lf 94569274638376) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874249) (lf 666609717040283660) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 9002947931467330224136) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520455) (lf 1135014318951071772) (lf 13154222148) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 9150404810258172526636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 134153237332004) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 7305793435686459179020) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 936836693155233928) (lf 1135024766928781398) (lf 8117513249515194957880) (lf 936836693155233928)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 945863680263340100) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 7231970434992514236436) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 1117015860944044104) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 828737101985251336) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 852004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3375473) (lf 11409391658) (lf 1597579)) (node (lf 1368103) (lf 8264961092519480180776) (lf 1368103) (lf 1368103)) (node (lf 16040730767) (lf 81370236092436) (lf 16040730767) (lf 16040730767)) (node (lf 7852679219) (lf 7674512144379207122956) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 819749701120606252) (lf 120960372670546) (lf 13624500363)) (node (lf 103365704237196) (lf 1080958476085690412) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832803989) (lf 12819333180) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 747678904554389524) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 9002947960054632546364) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1116994970222919738) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 945866978798223434) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952545) (lf 891794097328144404) (lf 17248952545) (lf 17248952545))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 9002758780282980319240) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 990893079265738788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 107764085456946) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1080956277062369320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884049936) (lf 936830092729516052) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8389566549) (lf 945832893064970252) (lf 8389566549) (lf 8389566549))) (node (node (lf 702640716170477700) (lf 1135014320695902262) (lf 846774593460338738) (lf 702640716170477700)) (node (lf 3959873587) (lf 9298140892434703007788) (lf 3959873587) (lf 3959873587)) (node (lf 14430036119) (lf 16375513183) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 93468420816916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1499287) (lf 8043555114444149587984) (lf 9002956971651933814852) (lf 1499287)) (node (lf 33539064487979) (lf 14227767360) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 134153237332076) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 990873289130475540) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 981870486714056732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 7231925392399170682888) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293515) (lf 1098986069003108388) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 1008895936393117712) (lf 134152767569976) (lf 11208351879)) (node (lf 12349415590) (lf 136350717116456) (lf 12349415590) (lf 12349415590)) (node (lf 133605361377491) (lf 105015306240036) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 14227767331) (lf 846777891995222072) (lf 1187857)) (node (lf 4094058517) (lf 123156980039726) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825608357357961242) (lf 990893079467360312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 6936777493816350752788) (lf 1007711) (lf 1007711))) (node (node (lf 12416360585) (lf 1134986279256588304) (lf 9002956974950468698186) (lf 12416360585)) (node (lf 35738222026797) (lf 14362001480) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 6567707497755597504520) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 828755793682972708) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 138548935098396) (lf 1319067) (lf 1319067)) (node (lf 12027736542807803314182) (lf 860288693024784392) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13429788193594314408036) (lf 7305793433487435923464) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 1098993765584617508) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 9002920926362240368678) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 8264916056523206393896) (lf 1319057) (lf 1319057)) (node (lf 1486246157188948034) (lf 9396019212) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 13577312605488510992464) (lf 990866691792273416) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 756683911430455428) (lf 819747502097350696) (lf 115462009143366) (lf 756683911430455428)) (node (lf 24741897609229) (lf 8043618180232095678508) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879316) (lf 1098983323579875366) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710125199416) (lf 891789699281633292) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 1080987066810892384) (lf 1098979471933636664) (lf 5570207763)) (node (lf 101717107957927) (lf 8043744286519220420662) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 107764958199876) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 846758100785922068) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 756690503600504860) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 119860995244116) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852597349) (lf 909801896485879816) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 846774590507466788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3539313) (lf 828755797172748330) (lf 1089541)) (node (lf 100617059377319) (lf 837761894499958824) (lf 100617059377319) (lf 100617059377319)) (node (lf 130855844004038) (lf 765693306889125908) (lf 130855844004038) (lf 130855844004038)) (node (lf 16443662547) (lf 666609717912698892) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 1116987276527599660) (lf 14764802140) (lf 80999653353768227677749252)) (node (lf 11142112669538808283150) (lf 117659287601196) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134705007206597) (lf 13288333382) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 846758097832935444) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 6862945479326081286160) (lf 1098981670956892220) (lf 10537312403)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 945870277333106768) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 909808495837659156) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 95667980976156) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 136355548954736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 97865662087176) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 891816085010481188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 11946229810) (lf 13221666949)) (node (lf 57727112241189) (lf 954855485617012776) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948497) (lf 990873288258060308) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 1098955282677268492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907479523460) (lf 1335360) (lf 9002893911361545863218) (lf 774704907479523460)) (node (lf 133603213631667) (lf 9150666019036560490540) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868629) (lf 891817741525762098) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719037) (lf 101165002326036) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 95667175669776) (lf 1098986069003403332) (lf 12282159239)) (node (lf 103916399648923) (lf 16107044928) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 76974940848136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 1098959680724369428) (lf 3522833) (lf 3522833))) (node (node (lf 8117414155484147122316) (lf 1134992876326354972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 120959097626716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205353373736) (lf 6936804508817045258248) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244369) (lf 1098987168514752548) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 114361826410556) (lf 13356032135)) (node (lf 12349415560) (lf 9150539916047970631720) (lf 12349415560) (lf 12349415560)) (node (lf 8929206034056162730178) (lf 107758515421220) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 120955675049996) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389081661512728584) (lf 14631329882) (lf 7674728341350577111096) (lf 10035389081661512728584)) (node (lf 7852154901) (lf 9150593962542034059310) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139083) (lf 101162318291000) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 7674647256766074994708) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319049) (lf 1116971880478736400) (lf 990906274210873424) (lf 1319049)) (node (lf 4094124061) (lf 16643981384) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 945849385739436068) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 9298113862040845713436) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 882780300131205128) (lf 14430036103) (lf 14430036103)) (node (lf 13429788193594314358828) (lf 882780300735184904) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3539291) (lf 134148204068900) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1098969576329019430) (lf 1335429)) (node (lf 319523) (lf 783718698434543656) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 882782499154460684) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541456) (lf 666609713080860684) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9597722763) (lf 11275624488) (lf 134153707094086) (lf 9597722763)) (node (lf 59926403964941) (lf 954857684640202796) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 909820589593149482) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 9002947933666353479692) (lf 17249018101) (lf 17249018101))) (node (node (lf 10403094675) (lf 1135030262339436640) (lf 7748515319844572790844) (lf 10403094675)) (node (lf 135802102669479) (lf 954865381221597242) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 936857580520210502) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 7674728321559367811092) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 8264898035527627112476) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150198956) (lf 138552693194836) (lf 138551150198956) (lf 138551150198956)) (node (lf 7315693637) (lf 74773770305544) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 936846584397053988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 936842188229836842) (lf 4630585349)) (node (lf 127005875314855) (lf 8855274917277769089064) (lf 127005875314855) (lf 127005875314855)) (node (lf 130855441318030) (lf 801722103908155412) (lf 130855441318030) (lf 130855441318030)) (node (lf 16846315731) (lf 9395535884) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 1116999921649516590) (lf 16375513192) (lf 86321394720907)) (node (lf 131403384971431) (lf 136350985551916) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 13959422032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 936830091722522644) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295474325) (lf 7822176171160722800656) (lf 7748524331441874059332) (lf 14295474325)) (node (lf 8120705081) (lf 9298167921729048674362) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 990907373118521426) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3318163) (lf 936830093333495828) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 837755297430192156) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 8265123246295321624660) (lf 565315) (lf 565315)) (node (lf 62129454243913) (lf 108860778528776) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293511) (lf 990895278289027108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 734172510832263184) (lf 107764488110136) (lf 1543577607)) (node (lf 31338833158153) (lf 1080956277062434856) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026183699) (lf 81371108990996) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664461525) (lf 7231889365801174908940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956871) (lf 136350381572160) (lf 9002947954557074407474) (lf 9731956871)) (node (lf 1089971177395601554) (lf 8264979110216524578862) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040023) (lf 105015306682418) (lf 2040023) (lf 2040023)) (node (lf 1153060609606975676) (lf 111060607123476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416376981) (lf 9150404794865009737744) (lf 936857581124190278) (lf 12416376981)) (node (lf 138001394393243) (lf 981902372551442496) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304993) (lf 7748263089678137262088) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 828753594659684388) (lf 3391773) (lf 3391773))) (node (node (lf 270351) (lf 1116978477548503068) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 860268901815189512) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 828737105206640648) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 945870276460675108) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40133315338247) (lf 10469531676) (lf 12617351228) (lf 40133315338247)) (node (lf 102816082665643) (lf 9150593959243499175976) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 114355585286180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059465) (lf 16107724912) (lf 882806689282687032) (lf 114908697059465)) (node (lf 3825508373) (lf 12214337590) (lf 3825508373) (lf 3825508373)) (node (lf 138003407855771) (lf 891816086688284732) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 123154966773776) (lf 9003002015344788996178) (lf 1269787)) (node (lf 68723570860061) (lf 1008922871206674504) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 8117233999950018412552) (lf 1876131) (lf 1876131)) (node (lf 3522857) (lf 12348489764) (lf 3522857) (lf 3522857))) (node (node (lf 1564823) (lf 9298167905236374257692) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 936823495659749384) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 7748524298456525225992) (lf 7584210991) (lf 7584210991)) (node (lf 3293533) (lf 103365233573926) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 114360618450986) (lf 1335431)) (node (lf 1400995) (lf 819747495990444072) (lf 1400995) (lf 1400995)) (node (lf 16040730827) (lf 945832893937762316) (lf 16040730827) (lf 16040730827)) (node (lf 140753663541456) (lf 6936642381429482881036) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476787339) (lf 1080956280485314600) (lf 120960238452816) (lf 11476787339)) (node (lf 59927477723149) (lf 1135001672419377196) (lf 59927477723149) (lf 59927477723149)) (node (lf 117112149942421) (lf 93465736896554) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 9003001976861882023948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 1135039060579942512) (lf 8117459208518689669180) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1116994970222854202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121531399715726983196) (lf 108864469827654) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050865) (lf 9002893894868871446548) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 6862963500321660567580) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 136353804124246) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 6789149491433807593480) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 846777889042399268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 1098971775352242218) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 954855485616947240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843385361) (lf 882786897200971796) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 882782497342259212) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 1008906383028650038) (lf 828760194950823986) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 8265096202707324796972) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 852063) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366077) (lf 81371108507668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175955) (lf 6862963493724590800912) (lf 936856481612562500) (lf 3691175955)) (node (lf 16711622839) (lf 123151745351744) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471708) (lf 120953259155548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293449) (lf 945837292588253204) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 9297996768450533867548) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 120955406614536) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162443) (lf 945863679390810148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 89619861930000) (lf 115461069619256) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 117659019165736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020455122562727954) (lf 93464864047140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 9002776796880513089548) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1171595) (lf 131952334995528) (lf 7305757431078695960632) (lf 1171595)) (node (lf 3825623077) (lf 11677532206) (lf 3825623077) (lf 3825623077)) (node (lf 2040033) (lf 882806688410271800) (lf 2040033) (lf 2040033)) (node (lf 1056887) (lf 9932963860) (lf 1056887) (lf 1056887))) (node (node (lf 1515671) (lf 9664200720) (lf 990900776652734534) (lf 1515671)) (node (lf 9224227824150619963546) (lf 1135030259721961536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214430625952) (lf 666607514057605128) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3473695) (lf 91266444738596) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 119857237147676) (lf 778267) (lf 778267)) (node (lf 47833655336967) (lf 860280996443275272) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250155) (lf 7674692286165279014920) (lf 16846250155) (lf 16846250155)) (node (lf 3342675) (lf 1098992666072973348) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79791760605864921497911300) (lf 981891931620196380) (lf 114362363281476) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 819749694476828716) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995624981) (lf 12818645028) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 828739304229896204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114909770817673) (lf 981901277938794580) (lf 9002902921859335503928) (lf 114909770817673)) (node (lf 7852236837) (lf 1116992771199598646) (lf 7852236837) (lf 7852236837)) (node (lf 1126020867820241050) (lf 891820491177246788) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023663) (lf 7674674278363839266836) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 8265096187314162008080) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 1080981565829988424) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 747672307484622856) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 13556596772) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 6715389554328785485864) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 105012488142856) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 9002920909869565952008) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 134151559610406) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 9002839861568947552294) (lf 90119)) (node (lf 1319069) (lf 7822194198753371848744) (lf 1319069) (lf 1319069)) (node (lf 12101532530700077023240) (lf 76972189581324) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1958063) (lf 8117513223126915891208) (lf 1958063) (lf 1958063))) (node (node (lf 9731907717) (lf 774711505823563816) (lf 134153572876356) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 837764093523214380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 860285396503117862) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 882782499758440460) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155217544) (lf 1008926174237950042) (lf 9002956965054864048184) (lf 936836693155217544)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 7674692292762348781588) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 9298167898639304491024) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 1117024657037197384) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 846751500763168776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 884772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3441009) (lf 134151828045866) (lf 1335443)) (node (lf 30239724216359) (lf 8855256902879259574312) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040681671) (lf 860278798225293332) (lf 16040681671) (lf 16040681671)) (node (lf 7718199347) (lf 7748299120674179547148) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 11544059948) (lf 14093713490) (lf 1155085)) (node (lf 103365704237196) (lf 1116987273641525292) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416773) (lf 13154902084) (lf 16443416773) (lf 16443416773)) (node (lf 16980599027) (lf 9932406804) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 8264843985735028801552) (lf 9002956967253887303740) (lf 1220629)) (node (lf 4362543159) (lf 116560715481146) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977949) (lf 990902975072010314) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 8043555121041219354652) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 93467615510536) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 101162049536036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 114361155321906) (lf 13221568645)) (node (lf 1384489) (lf 1116985074618204200) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756624) (lf 945860935041040404) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 112434676557187077582389332) (lf 990868890009763852) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 774698310208405636) (lf 13087752250) (lf 9002857882564526833714) (lf 774698310208405636)) (node (lf 7717969971) (lf 8855446056262632734764) (lf 7717969971) (lf 7717969971)) (node (lf 135804116164759) (lf 860290894866645042) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245757) (lf 765693307493105684) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1761431) (lf 8264916043329066860560) (lf 990899677141106756) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 14362001472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695248) (lf 5460866824533992112136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375377) (lf 9003001981259928535060) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 1008892084880932892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940565910847266882) (lf 105012756471820) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487820840) (lf 7305712368694143107080) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 909835981346619428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 1080953530431176720) (lf 107764756545596) (lf 13355835527)) (node (lf 11342758024) (lf 138549740404776) (lf 11342758024) (lf 11342758024)) (node (lf 120410953375891) (lf 105015708942372) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 14228676692) (lf 846777892263657528) (lf 44531361882121)) (node (lf 7852236851) (lf 131953073193006) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 105015709335608) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 7231925398996240449556) (lf 974959) (lf 974959))) (node (node (lf 1220745) (lf 9664266256) (lf 9003002010946742485066) (lf 1220745)) (node (lf 35738222026781) (lf 14630469704) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 6789068426640514777096) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 882798990016725028) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 7896161312436369653788) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 828737104602660872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144620) (lf 7674728314962298044424) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359067) (lf 120953259130916) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 936839988938145830) (lf 1106053)) (node (lf 1843361) (lf 8855211866882985787432) (lf 1843361) (lf 1843361)) (node (lf 1486237360089219082) (lf 860285394758287372) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 13577380161132323242064) (lf 9003001974662858768392) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 837761900606865448) (lf 120959567364166) (lf 2885787659)) (node (lf 59926403964965) (lf 8264979109117012951084) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804051) (lf 12819185706) (lf 14832804051) (lf 14832804051)) (node (lf 16712130805) (lf 9002902897670079692812) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570224147) (lf 1080987068958376032) (lf 1098979471933669432) (lf 5570224147)) (node (lf 101717107957911) (lf 9150593966940080570422) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 107759388057668) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 846758101054357524) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 756690504137375772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 123159530176596) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 936823494652755976) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 882803388063301668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3277173) (lf 882798992701292586) (lf 872488965)) (node (lf 96218610196615) (lf 102265856147496) (lf 96218610196615) (lf 96218610196615)) (node (lf 114362766901390) (lf 12819005460) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443662515) (lf 9002677717688710758412) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 1116999921515298860) (lf 14764834908) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 119858310889516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330671253) (lf 13557555274) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408787) (lf 756683906530738192) (lf 1098981670956924988) (lf 14295408787)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218709) (lf 990906273606893648) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227907) (lf 9002920916466635718676) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730843) (lf 100066027552796) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 138554572243056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 909830483788398628) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3359103) (lf 11946262578) (lf 882786900221427845)) (node (lf 31338833174537) (lf 963862685005971496) (lf 31338833174537) (lf 31338833174537)) (node (lf 131956429430928) (lf 105013293416468) (lf 131956429430928) (lf 131956429430928)) (node (lf 139104933028069) (lf 6789149493632830849036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 1597504) (lf 891810589734125618) (lf 1171471)) (node (lf 133603213598867) (lf 819750793988456494) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761493) (lf 936846585403932722) (lf 1761493) (lf 1761493)) (node (lf 141304224522429) (lf 103364025614356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 819734301314039824) (lf 909835983359918150) (lf 14429642887)) (node (lf 138001394393267) (lf 16643981376) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 6789032397843495747592) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 765703198936973348) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615890572) (lf 10469572636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 12818645087) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 7231952413996934955016) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 945866977925742628) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 115461338054716) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9298113868637915480104) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 108864469516324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 9396092940) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512712200) (lf 15033720928) (lf 7748515317645549535288) (lf 10035389081661512712200)) (node (lf 4094107685) (lf 9298167915131978907694) (lf 4094107685) (lf 4094107685)) (node (lf 121510733373595) (lf 882810542942093372) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 8117369114535909539860) (lf 2105595) (lf 2105595))) (node (node (lf 1515681) (lf 116557896908816) (lf 9003002014245277368400) (lf 1515681)) (node (lf 8389107771) (lf 16912449608) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 7453151213295266594824) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 93465468026916) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 8043744272225569259548) (lf 1269903) (lf 1269903)) (node (lf 15503777927) (lf 891817738707189768) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 9002893888271801679880) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 134148204101668) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 101166478721066) (lf 1597573)) (node (lf 352291) (lf 8043564134837543878696) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 891817738975625228) (lf 14698504331) (lf 14698504331)) (node (lf 17181843694) (lf 6272559594774731063308) (lf 17181843694) (lf 17181843694))) (node (node (lf 10403029131) (lf 954855490918711336) (lf 13556842570) (lf 10403029131)) (node (lf 33538124849165) (lf 981879282807078956) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785989) (lf 945849386612178986) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956283577) (lf 8117513225325939146764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 1135030264486920288) (lf 8117450201319434911804) (lf 12013707411)) (node (lf 100617327796375) (lf 981886979388473402) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 945864779774967878) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 7748515297854340235284) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 8855193845887406506012) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198940) (lf 119861129461846) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 74774038741000) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 97863514603556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 945849387484594218) (lf 1409392645)) (node (lf 127004935774343) (lf 9297996775047603634216) (lf 127004935774343) (lf 127004935774343)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 801717702841630732) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743115) (lf 100066497396790) (lf 16375513196) (lf 95117487743115)) (node (lf 131403384971407) (lf 138550008840236) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 14093639762) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 945837291111481364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295408773) (lf 8855193839290336739344) (lf 8117459212916736180292) (lf 14295408773)) (node (lf 8120639529) (lf 9298276008120105762874) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 115455701016658) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326211) (lf 936830093601931284) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 102265050841116) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 9298140914424935563348) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 111059801817096) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342663) (lf 103361072824356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 756694357259911184) (lf 108863999754296) (lf 2617319431)) (node (lf 57728185999397) (lf 1116985074618269736) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 1098983322371915796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 7305676342096147333132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745239183) (lf 1597512) (lf 1098976173398753330) (lf 11745239183)) (node (lf 1089973376418857106) (lf 95662343979054) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950549) (lf 105015306715186) (lf 16711950549) (lf 16711950549)) (node (lf 1153060609606779068) (lf 114359142055956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237141) (lf 102264245534736) (lf 9002947965552190685254) (lf 1237141)) (node (lf 102816351084699) (lf 1135026961187029056) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474257) (lf 630578721601978376) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 846767993437601828) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 1134992876326420508) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 666607518017028104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 990906273405468708) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 134153036005436) (lf 40134926016521)) (node (lf 96218878664843) (lf 9298167911833444024360) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 115455096930340) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 16644333688) (lf 9002893914660080746552) (lf 88520417976457)) (node (lf 7852204069) (lf 954863182198341686) (lf 7852204069) (lf 7852204069)) (node (lf 138003407790235) (lf 936852082962071612) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 131951059927056) (lf 1098993765584797778) (lf 3959660571)) (node (lf 4362575917) (lf 1080980466318344264) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 666607518621007880) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 12616957988) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 9150666010240467468316) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 945830694914506760) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 8117459179931387346952) (lf 16175194347) (lf 16175194347)) (node (lf 3342685) (lf 107763280150566) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 115460130095146) (lf 1597575)) (node (lf 1466531) (lf 100066832859176) (lf 1466531) (lf 1466531)) (node (lf 14027415695) (lf 990868890211549196) (lf 14027415695) (lf 14027415695)) (node (lf 17181843664) (lf 7231790286609372577804) (lf 17181843664) (lf 17181843664))) (node (node (lf 13624270987) (lf 1116985077504344104) (lf 13959495760) (lf 13624270987)) (node (lf 103915460059277) (lf 11543314476) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470319253) (lf 1098983323848310826) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056315) (lf 76973062553612) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1135043458626453624) (lf 891816087292264508) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1135009369000771642) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 108858899685446) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050849) (lf 7674737328758622568468) (lf 17249050849) (lf 17249050849))) (node (node (lf 85835946946058649289785356) (lf 774704902110019612) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 138552827412566) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 6936723444023752441864) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 882806686598234148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1098971775352274986) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 963862685005905960) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192721) (lf 891817739512496148) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 891789696731217932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 1008913531129298998) (lf 9002839868166017318962) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 8855392013067104190508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 1564780) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 1098959680723779604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 774698305040252944) (lf 9002947964452679057476) (lf 5838921751)) (node (lf 16711622825) (lf 131948912115776) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 120953527591004) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 945837292856688660) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 85766739329052) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 9127657480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 990899676335603748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 120958627840056) (lf 10134560903)) (node (lf 10920940896786378424328) (lf 119858042454056) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 102158438020456222074355730) (lf 516132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 97865930522636) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 136350381572168) (lf 7453331383668640809016) (lf 11745222791)) (node (lf 3825623061) (lf 954858784151896110) (lf 3825623061) (lf 3825623061)) (node (lf 136354475983060) (lf 891813887665029176) (lf 136354475983060) (lf 136354475983060)) (node (lf 1056879) (lf 9932996628) (lf 1056879) (lf 1056879))) (node (node (lf 10805747849) (lf 1008885487811166224) (lf 9003002008747719229510) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1117024657037197376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 6124985639985762959368) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 91266713174052) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 123155772080156) (lf 188431) (lf 188431)) (node (lf 56630687883271) (lf 12818907144) (lf 56630687883271) (lf 56630687883271)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 990907372917112868) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205152082650513412) (lf 1008895937198424092) (lf 115461874925636) (lf 9740205152082650513412)) (node (lf 6862972516324592599178) (lf 819749695013699628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 6980100132) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 828739304498331660) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 1008922875703066708) (lf 9002920936257845018680) (lf 720655664502898824)) (node (lf 7852236821) (lf 12214403126) (lf 7852236821) (lf 7852236821)) (node (lf 1126020867820175514) (lf 891820484734795844) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023615) (lf 8117396136133673811988) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 8855391997673941401616) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 1008926169741606984) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 765686706262540296) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 13959299108) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 6862963506918730334248) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874309) (lf 74774039224328) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 7748569334452799012872) (lf 1958123) (lf 1958123)) (node (lf 3440993) (lf 6936804525309719674918) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 846767996390572070) (lf 155655)) (node (lf 10805813393) (lf 7895981175048344272936) (lf 10805813393) (lf 10805813393)) (node (lf 12101532530700077006856) (lf 9395757068) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1974385) (lf 945830695518486536) (lf 1974385) (lf 1974385))) (node (node (lf 11342520453) (lf 774711499381112872) (lf 111063962566726) (lf 11342520453)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 860288695038050342) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 882782500026875916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 1008926176385433690) (lf 990893080071340088) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 136351656640566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 107764958167108) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 7748479269057321205780) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 6346436651858344083484) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 1135043453861691464) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 882780298319003656) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 16375513124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3457393) (lf 7231952432688632627242) (lf 1597587)) (node (lf 56627600613383) (lf 9150404808059149271080) (lf 56627600613383) (lf 56627600613383)) (node (lf 13624729743) (lf 747678908379611156) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 8117234002149041668108) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 954857689941966892) (lf 14093746258) (lf 15944059559941)) (node (lf 12617883788) (lf 1135001672419442732) (lf 12617883788) (lf 12617883788)) (node (lf 14295802005) (lf 13154115652) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 801722100888141844) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704491029) (lf 9297861653864642740240) (lf 990895279094595644) (lf 5704491029)) (node (lf 3825655849) (lf 117660227125306) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 111057654505546) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 8264916049926136627228) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 765686710691774472) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 101162317971492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 115460666966066) (lf 10000375941)) (node (lf 31338833174565) (lf 1134999473396121640) (lf 31338833174565) (lf 31338833174565)) (node (lf 16175079633) (lf 945837291984273428) (lf 16175079633) (lf 16175079633)) (node (lf 139104933028083) (lf 76972793561100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774704907479523466) (lf 954865386523361338) (lf 7305793456577180106802) (lf 774704907479523466)) (node (lf 7718002739) (lf 9150593961442522431532) (lf 7718002739) (lf 7718002739)) (node (lf 1108003719927611542) (lf 882810542271004722) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067049149) (lf 765693307761541140) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159251) (lf 8855211853688846254096) (lf 9003002007648207601732) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 14630469696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 630578717038575624) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 81371109064724) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 1080949679992602652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940559313576148996) (lf 107764958093380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 801715507442368520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178833) (lf 108858631045156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 1116982327450206224) (lf 108864268189756) (lf 11208417415)) (node (lf 101166412513416) (lf 8265096200508301541416) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 101161445556260) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 114358605185036) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389073414974177288) (lf 14362894422) (lf 9002857885863061717048) (lf 10035389073414974177288)) (node (lf 3422855189) (lf 136351119769646) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 101162049855544) (lf 138003542139091) (lf 138003542139091)) (node (lf 974943) (lf 7305712375291212873748) (lf 974943) (lf 974943))) (node (node (lf 1515669) (lf 954842291477479440) (lf 945870277937086544) (lf 1515669)) (node (lf 68723839311931) (lf 15033172040) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 6936642379230459625480) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 891806189405683748) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 8043735265026314502172) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 846751503112175624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 7748515291257270468616) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391835) (lf 1098999263142838308) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 990883184466690086) (lf 1138821)) (node (lf 15100813457) (lf 9150359772062875484200) (lf 15100813457) (lf 15100813457)) (node (lf 1486246156182241290) (lf 828739303625916428) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13577380161132323209296) (lf 1098953083654569992) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033271307) (lf 92369916002344) (lf 13288407110) (lf 5033271307)) (node (lf 33538124898317) (lf 94562832351276) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916741) (lf 860285396771553322) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554745) (lf 9002920912068589207564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 1117015863829921888) (lf 7305793462074738245692) (lf 5570453523)) (node (lf 135802102669491) (lf 102259413745722) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 1098986074036666436) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 9002857866071852417044) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 131955623329876) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 945830694041714696) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 891810587452260388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 891806191956049962) (lf 1409359877)) (node (lf 127005338443943) (lf 7822257249148155150376) (lf 127005338443943) (lf 127005338443943)) (node (lf 130855844003982) (lf 9932890132) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577880275) (lf 747674506507878412) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 11678277678) (lf 134155183489116) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 123156845821996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206549) (lf 13556768842) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 891794094777729044) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 756683907067609104) (lf 7453376426261984362564) (lf 117108525670547)) (node (lf 66524279136297) (lf 8043744288718243676218) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218653) (lf 114356189388880) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 7748569341049868779540) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 7822239228152575868956) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 138555109113976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 103363220307976) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 936852081955274788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3383707) (lf 134152364916786) (lf 1105927)) (node (lf 57728185999399) (lf 981877083783888936) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 81370840555540) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 9002758782482003574796) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154255887) (lf 123156241842240) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 837769598262853778) (lf 8264961095818015064110) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950551) (lf 990896933328093234) (lf 16711950551) (lf 16711950551)) (node (lf 139104664395965) (lf 107762072190996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429905047) (lf 100065222246416) (lf 7748569368537659473990) (lf 14429905047)) (node (lf 103916399583387) (lf 16912449600) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305041) (lf 7231754255613330292744) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 11140382756) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 1008892084880998428) (lf 270363) (lf 270363)) (node (lf 125358554259650) (lf 12818677855) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742795) (lf 7674674271766769500168) (lf 7315742795) (lf 7315742795)) (node (lf 3293521) (lf 990902974870536228) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 89620667236380) (lf 120958896275516) (lf 1122313)) (node (lf 32438747504683) (lf 8855419032465845207080) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 108858027065380) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 9396125708) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 15033983072) (lf 8117450199120411656248) (lf 79724190736521)) (node (lf 4094107669) (lf 102266795671606) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139035) (lf 882808887433527356) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 801722104512135188) (lf 2105591) (lf 2105591))) (node (node (lf 1515657) (lf 117657408552976) (lf 1098992666073170000) (lf 1515657)) (node (lf 33539064438813) (lf 963886874261880904) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 7674512142180183867400) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 1098971775351734308) (lf 3326247) (lf 3326247))) (node (node (lf 1564827) (lf 8265123215508996046876) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 891787499385962504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211051) (lf 7453376393276635529224) (lf 7584211051) (lf 7584211051)) (node (lf 3244381) (lf 97867675353126) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 103365502009386) (lf 1138823)) (node (lf 417827) (lf 8855220874082240544808) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 891789698409218060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175186128) (lf 81373255860236) (lf 16175186128) (lf 16175186128))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 134153975529546) (lf 11476770955)) (node (lf 59927477723173) (lf 1008900880973955116) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206611) (lf 990896932791222314) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114361) (lf 945832894541742092) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161191059) (lf 1117024659922944112) (lf 882808888037507132) (lf 14161191059)) (node (lf 135801968418983) (lf 1008908577555349562) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 990900776048754758) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657838145) (lf 8117450179329202356244) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 9150341751067296202780) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429847708) (lf 123159664394326) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 1098953083654012936) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 97863783039012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 990885383758381098) (lf 2483134469)) (node (lf 100617059360903) (lf 92363809095720) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192777) (lf 860290892853379092) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 828739301008506892) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 100066497462326) (lf 6936804531906789441586) (lf 95118293049483)) (node (lf 131403384938639) (lf 7896161321232462676012) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 14764728412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 990873288056274964) (lf 2072701) (lf 2072701))) (node (node (lf 117108525670533) (lf 9150341744470226436112) (lf 891820485338775620) (lf 117108525670533)) (node (lf 66524816023593) (lf 589888) (lf 66524816023593) (lf 66524816023593)) (node (lf 9298167940976811344028) (lf 115455969452114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3350935) (lf 9002947938064399990804) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 8264979100320919928860) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 8855446078252865290324) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 114358336749576) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457353) (lf 1098981670956531748) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 111063023042616) (lf 4764803079)) (node (lf 57727112224777) (lf 1134999473396187176) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 105014500835364) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 7674611223571009454092) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187983) (lf 116559171977288) (lf 1098976173398786098) (lf 1187983)) (node (lf 8929061901273685835922) (lf 11677466670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843413) (lf 1098983324385181746) (lf 1843413) (lf 1843413)) (node (lf 1139548161054572732) (lf 115458653700116) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416376969) (lf 8264979093723850162192) (lf 8117513257211776352326) (lf 12416376969)) (node (lf 138001260109979) (lf 1080987063388209216) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821457) (lf 630578721870413832) (lf 17248821457) (lf 17248821457)) (node (lf 3522845) (lf 891803990382395428) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 116558702215196) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 105012487553032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 114356189265956) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740061023700435124228) (lf 954852741669879836) (lf 108864805060676) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 9150666016837537234984) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 120959097602084) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 7231952416195958210572) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 16644595832) (lf 7674737348549831868472) (lf 114908697043081)) (node (lf 7852204053) (lf 963870381587300406) (lf 7852204053) (lf 7852204053)) (node (lf 1126020867820241098) (lf 990895278490615868) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 136349106503696) (lf 1098999263142936668) (lf 6107144219)) (node (lf 4362575901) (lf 1117009263874179144) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 666607518889443336) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 13153894436) (lf 3244331) (lf 3244331))) (node (node (lf 855771900466610318) (lf 9298275991627431346204) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 57729796874311) (lf 990866691188293640) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 891787499989942280) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 11140923430) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 120957688315946) (lf 1204363)) (node (lf 3020234789) (lf 7822239234749645635624) (lf 3020234789) (lf 3020234789)) (node (lf 16040730823) (lf 76973062479884) (lf 16040730823) (lf 16040730823)) (node (lf 1990771) (lf 7305577262904345001996) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1116999921246863400) (lf 13959528528) (lf 11476885643)) (node (lf 12617883818) (lf 954857684640268332) (lf 12617883818) (lf 12617883818)) (node (lf 14832804037) (lf 12819251250) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 1098955282677825548) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 702640711002193936) (lf 9002902924058358759484) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 12482838586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441811996) (lf 1098987173548294214) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249018097) (lf 8117459186528457113620) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 774704902646890524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 123159932829786) (lf 516151) (lf 516151)) (node (lf 16376438980) (lf 8117315064743311228936) (lf 16376438980) (lf 16376438980)) (node (lf 3178821) (lf 891813885987192868) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 101167015591986) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 981877083783823400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271053890756680) (lf 891794096455729172) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389599349) (lf 909804095509135372) (lf 8389599349) (lf 8389599349))) (node (node (lf 95118293049477) (lf 1080963977066709046) (lf 7231970451485188653106) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 9150539918246993887276) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 884831) (lf 14430134423) (lf 14430134423)) (node (lf 68726792364093) (lf 91269397528596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237139) (lf 94567664025616) (lf 8117513256112264724548) (lf 1237139)) (node (lf 136351858475176) (lf 136347495497792) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 7248609375) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 9002956945263654748180) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730837) (lf 10469507100) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 9298140915524447191126) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 9127690248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244363) (lf 107759119400996) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 12348883000) (lf 11208302727)) (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 1564708) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 101164465455116) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1171591) (lf 136352529055816) (lf 7748479288848530505784) (lf 1171591)) (node (lf 7852204083) (lf 1116988373153153070) (lf 7852204083) (lf 7852204083)) (node (lf 1794139) (lf 936849883938816056) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 134150351650836) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 1080943082922835984) (lf 1098987168515031110) (lf 12416458901)) (node (lf 1548349) (lf 1135043453861691456) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 6272559592575707807752) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1098969576328445988) (lf 3195173) (lf 3195173))) (node (node (lf 778255) (lf 131951865233436) (lf 778255) (lf 778255)) (node (lf 12027736550504451858498) (lf 860285394489851912) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1126030764498567338) (lf 846751503716155400) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408215) (lf 115455700910116) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152083120300036) (lf 1008913529384468508) (lf 120959433146436) (lf 9740205152083120300036)) (node (lf 8633913991695816810658) (lf 100067101294636) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 12818677796) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 9002839847275296391180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936828446616682632) (lf 1080980469741125716) (lf 8117504242315940200504) (lf 936828446616682632)) (node (lf 7852040213) (lf 1116992771199664182) (lf 7852040213) (lf 7852040213)) (node (lf 1126020317460381850) (lf 909834883244310596) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1958079) (lf 828743702276407316) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 9298113855443775946768) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 1117012562409111624) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 9127100424) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 14093533220) (lf 3408175) (lf 3408175))) (node (node (lf 4362346513) (lf 774711499179786280) (lf 4362346513) (lf 4362346513)) (node (lf 44535120437257) (lf 1098983321566609416) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 8117504215927661133832) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 7674674288259443916838) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155659) (lf 3228003) (lf 9002902911963730853926) (lf 155659)) (node (lf 15100813469) (lf 8043555127638289121320) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 12818939916) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 9002956938666584981512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342585993) (lf 878296496611885096) (lf 114362497499206) (lf 11342585993)) (node (lf 33538124898341) (lf 7822257251347178405932) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 882796792805621798) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 891789699013197836) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 1135026965952036954) (lf 9003002001051137835064) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9150539923744552026166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 107759119622212) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 8117414150532183326740) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 6862945485923151052828) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 117661971955796) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 891787497707962376) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 828760191729549348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7453313361573549899818) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 837761893963087912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040681615) (lf 860280997248581652) (lf 16040681615) (lf 16040681615)) (node (lf 16846332147) (lf 666609717644263436) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 1008900885470511148) (lf 134154512400466) (lf 24740957921293)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 13289119814) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 828743699055018004) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046450943836164) (lf 6346436645261274316816) (lf 9003002003250161090620) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 123157785346106) (lf 8120639543) (lf 8120639543)) (node (lf 121510733455517) (lf 111057922941002) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195139) (lf 8117477200926966628372) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 9297933718055750565916) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 138553498501216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 9002776794681489833992) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1098979471933243428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 120958225186866) (lf 13221601413)) (node (lf 22542605918217) (lf 11274879016) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206673) (lf 990896931314827284) (lf 15101206673) (lf 15101206673)) (node (lf 136905641320661) (lf 76973061996556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774704907278172292) (lf 10939334720) (lf 882803390479368242) (lf 774704907278172292)) (node (lf 102816619585683) (lf 9298167914032467279916) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255893) (lf 882803389875388466) (lf 15101255893) (lf 15101255893)) (node (lf 141304224719069) (lf 97866467393556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 9150359758868735950864) (lf 107759388131396) (lf 14429642899)) (node (lf 103916399648939) (lf 15033172032) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 6272523563778688778248) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 1098959680724336660) (lf 3490065) (lf 3490065))) (node (node (lf 8117414157133615939724) (lf 1116978477548437532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115941660810297348) (lf 115461539487826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 9002812823478508863496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211601) (lf 108858899480612) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 111063291478076) (lf 13355901063)) (node (lf 101166412513416) (lf 8855392010868080934952) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361344659) (lf 107764957872164) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 115458116829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728588) (lf 14630469667) (lf 7305793459875714990136) (lf 10035389081661512728588)) (node (lf 7852154917) (lf 138550143057966) (lf 7852154917) (lf 7852154917)) (node (lf 121510733439131) (lf 105015709368376) (lf 121510733439131) (lf 121510733439131)) (node (lf 909407) (lf 7453286327881157722132) (lf 909407) (lf 909407))) (node (node (lf 12416458889) (lf 1080943082922901520) (lf 9002956978249003581520) (lf 12416458889)) (node (lf 4094124077) (lf 16107044936) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 936842186350477348) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 8265096193911231774748) (lf 1564833) (lf 1564833)) (node (lf 15503909063) (lf 882810539452432392) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944845590572) (lf 8117450172732132589576) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490139) (lf 7248609316) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1098969576328986662) (lf 1204357)) (node (lf 303139) (lf 9297933724652820332584) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 882810539720867852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132188991568) (lf 1098953083654602760) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5033517067) (lf 92369916067880) (lf 13288439878) (lf 5033517067)) (node (lf 59927477723179) (lf 11543248940) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416787) (lf 882798991828877354) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 936825695555420172) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 1117015865977405536) (lf 7674728343549600366652) (lf 10134659219)) (node (lf 101717107859607) (lf 12482773050) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 909835982755938374) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 7305793440084505690132) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 7822176177757792567324) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916332482716) (lf 136353669906516) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852630117) (lf 990866690986508296) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 909824986230177828) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 9002902914162754109482) (lf 2483101701)) (node (lf 100616656707719) (lf 8264979106917989695528) (lf 100616656707719) (lf 100616656707719)) (node (lf 130855843971214) (lf 860285395295158292) (lf 130855843971214) (lf 130855843971214)) (node (lf 16577880243) (lf 765688905285795852) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 13087653934) (lf 884840) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 13960208464) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 909808493555646484) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 92368640737296) (lf 7674737355146901635140) (lf 10537312389)) (node (lf 4362543145) (lf 9298122885732774887482) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 114356457824336) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 8117504222524730900500) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 837755296893321244) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 8265105231896812109908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 107761266884616) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260743) (lf 945859281344233508) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 103366441533496) (lf 1006706695)) (node (lf 57727112241161) (lf 1008898681950765096) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 105013293449236) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 93467883945996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956875) (lf 131952334995520) (lf 9002920932959310135346) (lf 9731956875)) (node (lf 1089973376620322978) (lf 9150404811357684154414) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843415) (lf 990889780932476978) (lf 1843415) (lf 1843415)) (node (lf 1153060609606975708) (lf 108861583835156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10134659209) (lf 8264961079325340647440) (lf 8117504250012521594950) (lf 10134659209)) (node (lf 138001394393259) (lf 1117009263874179136) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821469) (lf 7305541231908302716936) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 801731996492808228) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 1080949679992668188) (lf 270359) (lf 270359)) (node (lf 116561454579844) (lf 630578720997998600) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742763) (lf 8117396129536604045320) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 1098989367538040868) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293831) (lf 10469269532) (lf 12617318460) (lf 22541129293831)) (node (lf 90068884532266470469812234) (lf 8855446054063609479208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 111057050353700) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 16107462768) (lf 882806689014251576) (lf 114908697059469)) (node (lf 7852236857) (lf 100060390490166) (lf 7852236857) (lf 7852236857)) (node (lf 120410684874907) (lf 891817742196850748) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 801722104780570644) (lf 2105583) (lf 2105583))) (node (node (lf 828750302433935496) (lf 119856431841296) (lf 990907373722501202) (lf 828750302433935496)) (node (lf 68723570860077) (lf 981901273039798344) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 7748299118475156291592) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 11945787428) (lf 3424553) (lf 3424553))) (node (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 44535120453701) (lf 909801897895477256) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211047) (lf 7674737322161552801800) (lf 7584211047) (lf 7584211047)) (node (lf 3277149) (lf 101166210285606) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 107763548586026) (lf 1204359)) (node (lf 1368227) (lf 819747495453573160) (lf 1368227) (lf 1368227)) (node (lf 14027415751) (lf 909804096918732812) (lf 14027415751) (lf 14027415751)) (node (lf 140753663541456) (lf 6567707499954620760076) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624254603) (lf 1008913530189774888) (lf 115462680232016) (lf 13624254603)) (node (lf 59926403915789) (lf 1116987273641459756) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 990885382885965866) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018041) (lf 9002956940865608237068) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 1117024662070427760) (lf 9002893916859104002108) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080966172667019322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669852) (lf 108858631249990) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050873) (lf 882786897804951572) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 9297915703657241051164) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150084252) (lf 131955757547606) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852564517) (lf 91268592222216) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 1098976173398310948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 93465736970282) (lf 4630618117)) (node (lf 127005875364007) (lf 11274813480) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 882810540257738772) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 846753699786424332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 13087719478) (lf 7674674294856513683506) (lf 86321394720901)) (node (lf 855780147877691534) (lf 8043735273822407524396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 1564776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 81370840072212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 9297915697060171284496) (lf 9002902928456405270596) (lf 954848892909928580)) (node (lf 12416639145) (lf 116553870278720) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 1098993770618060882) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 8117513229723985657876) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 8855274910680699322396) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 62129454227529) (lf 115457848393736) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490121) (lf 891820483057057828) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4765048839) (lf 89619861864464) (lf 114361557975096) (lf 4765048839)) (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 105014769303588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 765688909446594572) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222795) (lf 123156241842248) (lf 7231970454783723536440) (lf 11745222795)) (node (lf 4094107699) (lf 1116988373153087534) (lf 4094107699) (lf 4094107699)) (node (lf 2040021) (lf 882810542673657912) (lf 2040021) (lf 2040021)) (node (lf 1153060609204125884) (lf 120956211920916) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1237129) (lf 79169669562384) (lf 945864780378947654) (lf 1237129)) (node (lf 9224227824150620029082) (lf 1117015860944044096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 9002641686692668473352) (lf 15101206689) (lf 15101206689)) (node (lf 3359007) (lf 990883183660941348) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 74773166325768) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7305757404690416893960) (lf 16846250187) (lf 16846250187)) (node (lf 3293523) (lf 114356457701412) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205138888510980100) (lf 981874339434151964) (lf 111063828348996) (lf 9740205138888510980100)) (node (lf 102815948431499) (lf 9298275998224501112872) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045651) (lf 120952655151140) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817677) (lf 16913031292) (lf 891813888269008952) (lf 114909770817677)) (node (lf 4093943829) (lf 1008906378532094006) (lf 4093943829) (lf 4093943829)) (node (lf 990912328639266970) (lf 103361341546556) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 138548129792016) (lf 134148204101736) (lf 6107389979)) (node (lf 8389140541) (lf 1135023662652096584) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 9002677715489687502856) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 13288128548) (lf 3309867) (lf 3309867))) (node (node (lf 2214830097) (lf 6420241649148895789096) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 74773770788872) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974511) (lf 9002902895471056437256) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 11140956198) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 11409358890) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 7896026211044618059816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027382927) (lf 105013292859412) (lf 14027382927) (lf 14027382927)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 1135014319756378152) (lf 134154378182736) (lf 13624369291)) (node (lf 11611226252) (lf 1008900880974020652) (lf 11611226252) (lf 11611226252)) (node (lf 16443482325) (lf 12819300408) (lf 16443482325) (lf 16443482325)) (node (lf 8389615675) (lf 1098955282677858316) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 702640711539064848) (lf 936852083566051388) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 954865381221662778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890978005) (lf 936859779543466058) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018081) (lf 891794097059708948) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 94568469331996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 136354072559706) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 747672311913824264) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 936849882931986468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 103366038880306) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1008898681950699560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513262256791027728) (lf 909808494965243924) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8121131093) (lf 936825693676011532) (lf 8121131093) (lf 8121131093))) (node (node (lf 6346382602072256233604) (lf 1116992774085738550) (lf 8117414167024857743410) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 16376127604) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 747678908983590932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237127) (lf 7822194185559232315408) (lf 945863680867319876) (lf 1237127)) (node (lf 1531963) (lf 138546787188800) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 134153237332072) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 990873288862040084) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 954848888547180572) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 134149546344456) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260747) (lf 107759387836452) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 954852740864573456) (lf 12348915768) (lf 13355786375)) (node (lf 101166412513416) (lf 131952670539816) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410819158163) (lf 778276) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 103363488743436) (lf 2023543) (lf 2023543))) (node (node (lf 1433743) (lf 138551552344136) (lf 8117414170323392626744) (lf 1433743)) (node (lf 4094058533) (lf 116559910174766) (lf 4094058533) (lf 4094058533)) (node (lf 51133398278219) (lf 945857083193573432) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 6789203541226405904404) (lf 1007735) (lf 1007735))) (node (node (lf 1319061) (lf 1116971880478670864) (lf 8117513259410799607882) (lf 1319061)) (node (lf 4362575931) (lf 14227767368) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 81372987424776) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 11408850980) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 136349911810076) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664485213765386246) (lf 801715506838388744) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930605) (lf 9002857859474782650376) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 115455969345572) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731907719) (lf 1116999920441557020) (lf 13154189380) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 7822239236948668891180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 7248535588) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 9002857861673805905932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 936836693155233932) (lf 1008923977362178134) (lf 936849884542795832) (lf 936836693155233932)) (node (lf 11363716799950965997588) (lf 116560447045686) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1810525) (lf 936856481008582724) (lf 1810525) (lf 1810525)) (node (lf 1153058960071049406) (lf 9002839851673342902292) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698127515) (lf 8855446040869469945872) (lf 14698127515) (lf 14698127515)) (node (lf 4094009373) (lf 1080987063388209224) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 801715503818375176) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 14764703780) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 774711499716657192) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 860268902083624972) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958119) (lf 936823496263729160) (lf 1958119) (lf 1958119)) (node (lf 3490145) (lf 8117396146029278461990) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p30879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5610d82d4859f086c16742d384360b4a141c219050510561de841488df0efc2375193877a464a93dc33924f548ae10c922aa3d7086c8f551cd87464732257c049095d4a3e080806104790aee11c823f0b4e0aea946c115026d4a2e01d83c6a51315d432a476f906e1dba3f0c8010fc11e1641b8784a50f01840fa52858bf2184a941c20902014a060be81c0a4ff1bfc15a81f4a4fb036c06b8026878f0ec41e3527b874619b40a0831aa4f314ec38a8546a4ef3b5c83681931cd149d61b1927088db0efc236527386f249c6287924ca4df05cc0ce526d88fe44f2935c48708fe44fa934c187019e07d2933c70d0a7e498c22787e30fca213442387f70fba151c0e784b4a4cb1c34287925b03f6200c0ce87558f361d52926c2012499498e0bb86a1089e1382930c20902dd152e29d854a87a7010c1e945f38bea17cc2c1525f8746050418b525d8ff620d641b8834a4b714ec0fd850f0a8d49667a1914508fa45c292bc6ed0de61b3a236c63508d949560bd80b50381494e38c86d0a4a33c34891847d222d493e8418edd08fa429a236c11f08d9493629d87150a8e47d41d6435787420d5a925c1e103d205ba3bcc78d0ef1492691f9247840607a40e25245822a11ba921c05d047d49062d585a70dfd48fe101816ea47b0a64718523b877e045423652398d520d5a594cb4b13be0d8c59451ed8e3247b291bc3bf08d948d62d080550b8e01ec40887398fea1ce2919c141063948c62b382270e6a202a1acc3a106b148be1d086a906b148b60be81c6a457176c0508280a45314b422552278e0618f435f5225840a02ec07f42bd874a0af2147c28f1cd9488e2c585c6a44318042fe858284df084c045826ea43f0ffc2c583c6a3670a4404591b2a41f173c109808b241e09bc3b9873ca3670ed42e891b31c05487601b8af89c07084c047826e95f316441e447a58fea1e923bdc6cd0eeb127c32b474d8f1a1d323b5ce031c1611ec6f347578eae121423c8e068eaf380c23f8e0a8d6715cc2ba86b28e8b15ac2b686b28ccb16b457c4139824a0672015c43b03fe1c4429d85f1073e033419f87f70ffa213441387570ef6212c3a2882524360ab407380e90c16183413585a300a6022c01585cf0b0e09bc3bb87750fea20bc39788070ed600242b38227027219940ef86e902e21a6c1ac521b8be20e7c06682aaa43317c42ef860aa42f1c241d552158a761c4421d8548a4270ec42c883c4a423038c4b8520f8116476235cc58f0d72179a906c7730eb5482e8ff87170dfd040e1398275082903f608181e501f90c161ce83048e6f1cdc3cf51f1873247c2904c0310789481e1848af8a40b1e3c901c84d0ef548064238750a3ff1a9435185828193034c08040c5818a0034064423d842e08f257cc21715f147f60eb80e6a3f71a9c29486d2a377037c8dd51f9812e10528fbc53b040247c42a491f58f2e1ffe40087fea3e70e7419491f184020eba8f7c6a102ee0d0a8f6c5f30dfd0f4602483d0a3d718d408f82d0839718942c1866b0cb107260e481e1039547a610f807923cf1d7439bc8410e6d479607a80c0a3c7015403d51e18e321b3a220c4010881477e40b875e8883038c3038440a3bb095410f51db8d6e179a8ecc02b01c602b28ebc7250f3947562e685e2a3a70d340fa51d1878a179c8e7c7a1102f20bc40b51cd8cee053418d51cb843e16f42f147b98f7220fc3ce51c98f7220fc3ad51c7804200341e851c582b6053c0fa51c38b2a00ec24383c887ab15fc2b683d48e97207c3a551c18bee185a8dfc1e503c60af437c831c8c3717e415e45e98d4e13e22f2c095017d15762f4855d0bc9185630a86ef0c3546f62e685e6822315842e2410f8222043c0fa51bb8c0610b28cac3a505751b5e30184308dab1b5437586d68edb086c8ca47358e6a1db23d8c7f50f6146e6374860d1096213441047a9907e1ee2392c7250f5112be1dc84ae8ee720fc3b947d5828607d2396c72d0fa9203e2d083e08e531ca440747ab8e521eaa8dbc3b9094a0f3a8dac7bd105e1f4a8d9c40d0e621dda8d8c5e70f831ee441f88128ed321043b444af8b3612bc1e942b7874a0ada398c7310f8146be1dc83d28ecf20fc3b351ad87720f428d5c82f0ee946a608a8491026d469e3fe91a5904e1d128d1c149028a009a8d0c13f027a009a8cfc6a7233b05fc27c519b819a03a257cc069047d0eb61cc83ac8cbb044c16846578cba15b432b4a2595f20cc4191832f14492be68cd8af9064a290a8cdc3270666285a8ccce4f052e40828cbce311f060a447af4b13842e0abc13d4a93852e39ba544ca9306e60d7c5448a8b0a022a1a549cb1116260d9c549850115292c4e58a850116252c46548836716214656089862b05a1464e0bd817f082946462c4867d0c8506c60d281b103e9462e0f281eb038d440e24084752205087e107821ea30f085c2ba82c9048142ee85d918723163ed416c90c2a17742ec17782d705d63e5a8c4d18905de0bac7c2518f91d2113c472518d8de21bac0be8356a3170b741798f88a30f461c85dd0bb05c60be47c350bb9f4e0b7c85d51899ee20be483051879f3242d417390e4a30b2d9421d8962a307018403281f4a303011c1ea517f808a04da8bed17d22fe00ac0178e10a2ff45f46ac80351a8545f60168033007235128bdc28f052a3d7a8bcc2010755) (ReplayFast.packedGroup 6 0x40e301923301be0af4081822b045a0fb421853619dae06e4734535f81b608d415e535d825604cc01341df83be039a9a8d35103060b329adc053044d4d6609881c4a67b180c99e5351a3d64d4416753578bb20a029aac2e71b7d4d4e5d2851113bd4d4631984f8a69f051418b534d862e19c4169534b82f204b40e15349858247ba9a3c1130599486694a92190d7d4d1623884b0a68749f415e5341877e0ef427b533f858240fa99ec0df05794cbe136921b265e0d1299dc66706094ce68dd922b24654cde0c181f4a66b01b407453338dd61bbc27d933183d610b2993c6ed0dde4c9a997c7890ef94cb602985a323d9179602285e4a657011405f47518a221d42994c27323294c9e11482bd03de0c72992c2712467037c91953238e821e9a990c72f0eed4c7e2e3931d8e521e7a98dc6f70da54b8e10392e2a63301048f98026a62f07ac080531580860f3a989c37926110f8e10083e2a623033c07f530f8ad615ec32c530384ee4c0a986c7df0ff54c2e3f287f8a6130eb40cf87530f2d4aae38d92aaa60f080c0e0530582861312981c2c7004d4c0613592e582e64b9297fc17902f6009a972c37125c9077e8d281de8e9316f40398748a5fb05f491752f38be203343fb87fd2406469440f921b25e6039a97dc6ed0de61b4a97cc74110394bde38d92f58d521b4a317c62f0dfd4bce148860aa5e31ca43ae52efa32610c2976c037015d4bae2ec8282a5d31a9c29086d2a5cf033407352e58d3e0d12971c7210ab14b862cd91aea5bf080438a854a8f6b1ed43fe52dd825e04a401352db8fbe12da969c0a725a54b6602383cea5af0adc15e85fd05014b563b287a6a5a7033413680e72436480c3a152d183de05ba967c4d50cb14b3613a85dca597468c18e52c984161562963c6b109f94b1605c80b3004d4b0e333813b096d4b0610480faa57f050418d52bd8ada0b4295dc0cd256d4ae602280c0a56f0eb495080e6909309c48ca47558eaa212295ac0d50201395614b8e54a56705dc3508344a5630a0c14f52af84d60a7a956c05d04794aae103852d0ab14aa60bf84faa4c716b41f64821a3be179a382c2030262070a36dc69f0e0a17c4136882124061e1c93182aa8c1f062435884fa8c13183c36d8608a54f07e495152a5a53e1ffe3cb87ff0a954a8e38983aca5431d1c3cb529f8e2a0eb294ec1951db10f8e38a83ad23ea0f8a94dc81f0c194a6604b80c6a4ff1a9c27d48298f3220a2933c15703e9498e0eb8344a47b47cc04444e182ea1a7422784e0a46b17e48ca52338c0646523a4c0e90e92183290fc72d0f45486640587f8a42f469c074520f849e3e02904c7970ffe49e28fbc7790eb147ce02c805b03e947b639787328e931d2441451db88f63b328e8cd5908fe36528dfc787068545e608f863505a52be60058017026d00ae1d0802a909f0e9493f484d8762474215dc2170575212e3309266908f0e8c919484587f248d22a3c70d0a8d1c1638292189083163c8ed4399873247da41fc53d24c520de148920e905f00c490f482b8d4a47b2413c295247920961cc9216901f0ec457c480187624822081c3bd02051fd60f391be8fcf0ecc40743af8e2a47ca1cfc399075d0aae1cf82aa8a9307f48cd43e38a7615221eec3b307b90e761d983e2860f0e7418342278422089a156c39f05590aa61cf82a8881b0ed4206479b873245e21d5c39907550ea61cc83a8874f0e641d343c587620f121e1c3b107850f261d883c888af0edc22b43df87660f7a1f0c3b307c10f961d983e488a70edc229445b876e116a22ac3b708a91e663cd87988ee31e6c3b847498f361d223a9c8010ea51ede40087e68e8f20043a3478d90021eda004c78d00111d963c687648e831e343a0473b8f1a1cea397c7f50e5d1fc63fa87f08f9b1fd43e6473f8fea1cfa3ebc7f50fad207e41388248f6b209c3da4781906e1e023efc8370fbd202e42388448fcb211c3f247db908e1f6a3c4c8470f11201e42688068fc721343f14787909a1e1a3c1c84d0f05202640f882a8fdf207c3f747ed905e1fb23e4c82f0f911ef641787bc8f8f21043e34805907e2012391c83f0e451f3e41f87ce8dd3213c374480790961ba22b3c8070acd201640285668eb3202c2b347339012159a0efc75903bd002639980088e5f1cbc004472b8e560022393c72700111c8e39180088ea307ec29d85490ff2211c3a88173033a211434f86bf0fee21343c382e906854a5e02484ab235d0d0e1cd8342868b0e6c1a244e18a7a138225ac53f096912de29f84b688170ed4205440f876a103a204c3b5081111661db8458a52b14ec2a345438a76150a2a2c53b0a8949e6100927887a70ee41e95243842e490a8c0c3b9230148e61d09238a48b0efc92252078b5a481a90ac1ff242947c638a91f09c07174470151f9877a47e28e1c3b1238547be1cd91ee87a30ee41e8461b874a186a949c0472359467e294919ea36f01248db42b9874a0ae213dc21904f509fe10c827e84fb086413e5291877a46021e7c3b9079d0f361dc83cc8cbb086c32e431987460c6218ec3a306390c7e1d1831e88d30efc234435b87420d6a11fc217047d08ee10b823a8483085c120428184320a02589c09916250b3610d82cc85a3086c1684471877e11c2235c3bf08d508e610b823887db0eec1f6431787460c5a18dc3a30635)) (q (ReplayFast.packedGroup 6 0x188c22c4d3f98ba2f6469f8cc3186b0b9461a4d3f98ba2f6416f82f7185d34262e785e699f31a5432c4c818d2a195a63ec70f0d06319e1cf8c578f3220f2621c70f073d307e2b5857b0ca52f666218bd918ce0e841d183a5059a4d1c167801d183e18742bd862b0506320462b8c7d0b9e33e41d882c304221ccc2d18c7899f31e948e14bd997b216542c78d0897b30e841d18bd90b2232246a04c4399f2310c62582fd279634fa9fbc5cf0bc54fd600a80c2a7df003c00e80c0a79b0f248e785e299cf087c6738762a7970e841d18c88a3cf00741664bd9857e2f6267cc3a107464d1a621c3a107464d1c8f393cd07420e8c9e58c4319f211ec9f74cf9807a0ec4161824919f22f4402983ff27f533e61d083a319f24fbe6448c5299f305b467c53e78af60b3a9e5c3a107460bf4167862b197d479e15f83a107464d1c5ec82fd186d477e14b821e9083173c42051cb89be103a701c05507c134768ef85e29a330fe48f14d0d8b421712682c629246d33e617982fd18651cde39b83c699df1d8c3d283c899cf1ce403a4cd780620f1c39b80789957123c91b4c238ba247dc7014bdd97ba20421d9c3a107460e9413e93e704f50b0e1d982c3184616342c58c66984734142cc8c7885870ecc1618c22994f0ca45834c6b8aea08ea61dc57b0ca9304e04593ee981f18a408a849b246d2fe61d083a3074a08e411d801727e90b0e1618c9d07420e8c1d28beb859e0b342ba8be7802e09025ecc3a1074634346448cc485870b0c65b4aed812a0a0a203c1bf05390b1607a854d08950b0e6078c5d05862f9c9db825d05b2335a161c2c317f24edc12e82d919cd0b0e1618cab007a4fac2038243276e0b145f5872507e21e741e24407a7ee00f49f5840717d62f641f8828b0eb3087c3b187a50789101e01e93eb07460e9402e82410ae6304c10f87630f4a329c1f883c4858b4fac1d183a504724edc0268beb07e21f9a161c03d07622bb410a84070b9a0b1416187330eb2159c3d28765102e472c1e24aeda7d60e8c1d2859f0b42090402e8bea858b1bdc1d086fd07460e941428c130ae61774120801504f50b0e1d083a3058a0b0c5764c1387420e94142828b04fa322a607d3eb07460e94607824304aa08e46338c6b009a0ffc3f387250f3a2002607d3eb0742303c67c8c6b1a3200f41ff83c50f4e1d9410f82e505be0a1414b8c3b19de4f2c6094c0f981e319c0188d1c9a6f15cc1204bdd80aa2f72675c03123cd303e1fc8055005e34dc6848c0f0eb61c943f34c0f8742087c17282df050a30dc675838f052e06e460753fb98c220ba8f3c3f900aa479a9fbc3a1074a4e5e2ed80a1050534de01e8d1d87fe0154664c80118c31e9c39d807a97fb479c10f4bdd8e7201ea1d9cc2327d64fdc2c2859b074a0e8c2b4823b0486090402e83a10ad600542b6801705aa2f7400583cf17fa0ecc6358cc905ce34725fecc791a7e129417e8c4a87670e841d282830766315c64d82e719190ece1d98c8118c212941748c1e8767084c2d083b3005e2ff466a8d41091a173c1458d37043e188c9cb4bfd85ce129417e8c2e97bb2ff45ea82e717b94fe600791aea7ef308c9f586fd03e60e8c1d291ad079a002c00693ed048215cc20a8430a7eb15d416a53f38e5a1eba8f3d1e700f54fc63eb8762a7df1cbc3b153ed8dee07b4246849d09f14fae1d183a527d316b40348240a7cf15cc00a8240a7cb005406044ab809212ac1e753e389720fb29f0c08d0ec61cfc05753df8b420f729eec4e323f14f6e0718078a7b312e49ebc05f07d9023e04785d1081d4f5604680aea7a7166c1e653d189520f329e7c6290ca54f361d083a3023e18d416a52af81464aba62ac3a1074a4f12611cc2318a94f2e0dc838ea79307c40f3816e991318ac1674c85a5f202ba641c08b015d308e6448c8305ca308c16c8c84a78f06ec8bf53c5812a09ea2e1c5e30ac2170a1cec3f90b4201541ce53c3897248ea9e0c623021a115a9dfc59b09460f4a644c3a107460b3c9a3862b18460bf464453bd808646b29ddc62924894ee68d39398990b059464253b787460e949dac05d04714ece1bb8824a7630e6c34f8806a75f1c4c95bc1fd256d4b5696a821ea75b086410b82b888cb119426253ab8e3a184a317c6330c5d4ca6013927d26514ea62cd9292a74f465415e8275045a160a9d2c6610cfd4e8e37686f90c254e860c486b109f148663839218819f033c0688026a73f05ec0bc939d810601fc01352a1a5420e7a917c389245d4e6e38a939983fe10dc2a5478b8f0a1e2a9cbc7650eb14e5684683f320fd4e4e1288f80a72336ac82e82551ee12ede2858509176d0c1e3318306a71f39ac14b8f80a71b397414b8f70a71716e453749a393462b0428289a69347140c28889a2a713053426253878cc21a0a9c2c1790381046608e811903e94e0e0e3922d02f60a029c0c00b002a031a9bfc3a102fa07d29bec17d06b14dee3758616a5b704ec33392db0f254de630180df085d4dde7b98e5f0512405299dc13b26754ace1b0826d25654dd69a390baa6e70d149b883aca53f09b41b086a102ee4a7c1a293718f121e4298fd31f07894dbe2198614a5fb0e2c97e536d84024a7a9b5c17d247125461918950a6d318ac32c53678a5a081c916521b83fa486c38992030f1e0e7a9b2c1750a1204e29b1c6a1265d) (ReplayFast.packedGroup 6 0x158c3ad87a916be1004799840b09ba137c7a0854d0fce0be47854563843e0a4c1448f0b1d8a11461a382d287c315b42b585850ad20edc66183e108a23aec758861f184e3ab41f6841709663abc2e68d3f16be23843df873110121cb439984530b66137426f8643171e3ad435a84cd0a6111466618255052e087c3ad87250ef23cd42288f2b082e380c791445184aa0a5c10f875f102e1d8c39f875b0f52083c1db808d0b9a158c2d88451081d1de612a8297043e1d7c40b875b041e0edc30f87791da216c62e688050bc616c45af47e78a6214cc1c582d28ef3187c12a8297043e1d8c3f8875b0f9e1c94661841509ba1164229800509660fb43f38f1b0ef215042a68f1d19df1adc28a477989b60bcc16883391ded0f862b585850ad21de43ad83e104aa477a1f0ccc31d763ac4752861f021a33bc7578415082e13747568d410b420fe402a87d10f560f82677c08d0b9a2d7c1fc8ead07da12cc20691b508ad1de62b58569076e1f3c3bc8ebb1d4a187c10a810d1a82115c26e84b3082a0fb47578ead011a015439147798f9e15ac2c283b7041e095414b821f0ec61cfc3bc8ef1021a35042b184dd082a3caa3bcc7a919860b9c7748779184e3b923bcc4171a7e3b9a39ac4dd08a51c9e1db83d99aea35646bb8d430c3e083c2b6858505ce0be41798d611aca358c16882d306120cfc1a38d5b1aba168c2e791f719a500262b6856b0b0a15a4014800f001a002c08480090c3e1c9c17e8d931a8a0bec6c183d90fb21de41748d7f05a60cfc1a38cd31af50f661db845708b212cc26e83ed082a361c6c485a1011a17345af88e107b247b2393c56d0b0a1c9c39a82fd0c3e042466a82e90ad233bc3e987bd1c4d380e2d083f91c05389e6618f9116be0fe47c684171f1e34fe04685cd081933be22b84b307da309c7c64cd585d23e5239ac2fd0e6a187c084856d0ad616142b482fb257a0b4c1278257184e0edc66a87770fae115c22c84b309ba0fb420a8cee99ab335418493908e6b15a42c282fd0c3e04242b6856b076e0bec17a82d105a61cd43ec845708b212cc26e83ed082a309c677c33f1f3a3ea47e38fc306120d1c7aa8f6511c2168c1488c228e6b0cfc18087790e6a331466a83091f4a3e6466983471ec1335619f8f5b19a63d4c1a38f4a99a7173c148826e984f0fe45af47278c3e0edc613872699a30c2411f4cc58b464d6a613c2fd05f60bd416882d31c8e38dc71a830106120d1c7168e2f0422168c12780530b9e48c2393c2e905fa38ca004c56d0b0a00a400780091c92355c393876985ca39c2393ce4905e239f474f822784aa0bdc16882d31cfe0c0418483471c9a39642d180530516089c613821e801304242b68029001e0edc0048feb1c1e083c12a82f122160b9486a82f705a20b4c895830106120d1c808903b0b46014c04582270ed21c9a004c56d0b0a00a400780091b2a323614b82e505ee371c6ef883705a6368419f8347049232346d3483785e20b441848dd28ac7023439180ad00e22d7a004c56d0ad616142b48029001e002c2b18cc31fb204241db8b5f11c20fe47e483ed082e12cc7e7808d0b9a10343e187bf00121cb402984571eba188c41b8f96998710045af483785a20b4c184833f1f4e0bb47da83471eda20dc8d98fd9082e3f3a2b1c1090052003c006800b041e0a5c12a821f05e21d6c3d487cf05ca0bdc2b1800300a6015466283ed0966115c22a856509ba10542068cc2998b43e48668c95200d330e87d90cf2012325618482d08ac71f3c3b387250052003c006800b076e1c8c045808d192a0b44169830116be0fe466183ed0966115c22a856309ba089c20a9009061243ea661d02f068e447264ac00d0016433c20a84dd08aa12cc1f690cd0fcf0fe43f34c4f8ada1614014800f076e314c0848c95182745dc7f48e9d1c1a0a5c1078029001e0b9417b82f1189e434c894910906120b4c8078347048e014c81c8c13043d3256014800f192a0bf47f34c958ada325417e8e44992b04241db82fd1b220ba417d82f51f263ecc7d182d105a60c2419f83471eb23dac10880530b9e0a44045932104dd314e7a28f471d6e35cc713829705ce0be41798c531dda3c2477e82d306120cfc1a38ebf1d86091c646c5cf043e48341374c5385ce0b447764c4f85ca0b448694c4b8cee4e2261ac08d0b9a46c42064c3387164d9a617c01d018d309e3b4875c97ff138c922484d98ba2f644268bff05be30d25ffcc2f05ee330a426cc5d17b22ffc62e8c33109a2f646134c378756315c3414c27a7fa11cc6698599007a0f243d38765186e309c14593fe986f0b94646828b19a130ce62e8bd91865213662e8bd9109a30ce66282e5186d302e00e80c2909b34fc62e8bd9109a2ffe60582e517fd2f4634a877a909b33bc4268c2f0906121c66693fb19a921366778c95109a2f442418c4a97a30b945e8484d85ca21345e8cc4705ce4fec629484d8902314c42682d9186521362cc803d0d2a195c0b686b5189e2f4414585cf07fe213264dc1f9261132569fe8c270906121c64a93fb193533be9fe8cef184e4ff41728c8ca7fb0a6c62a4cef99de334e62782e519a533be2cc803d05164ff467793fe9a8304346a053ff8b3200f4161821f0492312a9fec28b05ca33462cc803d05860f243d38765043e092466853fb874206fc36683929a83))) (q (q (ReplayFast.packedGroup 6 0x339a7a4c2c3048e2f6a7a2c1ed1e8318bc1694f3381aa07d2795c50525293ca63f687d29e433cbc7e982fd22d53c6e2fd85829e1715640f081e509f61bd42164eef83f61c5498943998e2a0e62773c09f09d61052761c09505013a7e37786f50d9d3a761049269266e4e72748d1a102dd151641f930b0a893a3638693869d170fc49454c138c5632523ecc7d913cd20de26f8c13106d1ec670187b10ec539f608981369ce3166c8c04e5986120cf2726c1b9265538de32683969c6709a411f4e2f812a09fa716c1130372129c8bf4e2b837245fa2b1c4750ac538a618482ce8c871adc3214e27861208e270ec3c9264602ba70cc3ff1001384e2c691dc9c1f163410f4df98cc6201a6d3c2010e2a48241cf4da5a6460f126c4c58b07fe09542e34d7f8c5635d608982d28f7b320c991880e8e571cac3de8d3e9ad749743434d658f72203a6b1c5cd09be10226aec56d27f1355e007846a9a8712741e64d418aea0b42420c2911081330e31582d29957127c3684c53906a1a1a627c347071d309e01e92d50791308e1c686d293d323841cf49e58e260ea2470d29b0f291f9e08a846a8fb327a428189e48faf1ac40c483588eef1734397c59127991c8e10b82608acf01a493143db866e0c721ecd31d0b89089608c8caa80af010c0248029001a1cd423983d90c3e015c1128d59021212746c781950ace362420a84dd07b611622b3c0430092356424e8d8f032a042430f847300521f5c1edc7d90e9a049a137c309230e0b42112c3d905fa01240218d5e80af010c02480570212357a02bc73507b2015c2bd85cb0c3e11cc02180490052003c00583b70ace35646b5820f0b2e02341ed875b04260be417982d305a235946b1833f068e0c246ae8d5b051209bc10f8c230eee089439743db8ae6172c1db87cf100a1c8c22b84b307b61f9a2b3c73507b20bf402180570b96187c6c487d70fa61ef42b38837811a472a3ebc4730086116426f85668c3b0a246d240578016003c0148049008611cc02b4567893a363a02bc0570427084c17382e91ab1084e6b082fd1afd015e2ed857b0ae6187c1db82d305a20cfc2b38d591b2635ec08482f50426022c6698d810eee0c243eb872f1af2115c02b84b307da361a2b3c5db0b96083c17e859705e635d46ae8d6319a60c248d58d5b0ace168c6b943d980860124014800f001635dc6ca8e0f052e18743ad83d88c3b010c0248d770212365439a84731c1e0bdc6ef88e11bf2003c00687730f9e0b946e38c27082a137422c861d106d309e2bd85db05a6369c19f8cd29827159422c48e18086383c0468043009235dc6ca87350052003c005829711c202bc0ca849d1c15238614b873f0ec60f661ec8e0c906f0b4c19f834719a6369a3f3c3ed1ad11de637c86108ed34fcc229473580120f322e8c6a709e9158e26f8b8887b3163410f82e505e2090c1248dc71ba636841848837044f15d411f407984fe15cc11e40758bb61052004c04700860124014800f001a002c2c2856d0b360f2c004807908fe0f6403a8e0f23a232346ab407580160034007802900f211fc1ec8075044e3a7a1f0c38d0549089e23f858508f239242b585690ada0f843118e7105e2089c73e43e19d3209542b1821f0eb61c947018e8b07da12cc3af88170f9e042422d84dd05ca39c41f082f71cfd0f8620a87e71d1a15341f08e908ac70a1414582951cb239fc14083470ed101d6005800d001e00a403c847f00ea3e12054c0e301fa258a03ac00b001a003c014807900ea11fc859407580160034007802900f211fc1ec82550b0a0a5c10f875b0ec61c943d487390e7e11fc2b18e030ba2049403a8003015117462e8841721211746071909e8ac734fc84a43d9821215b42c283b7182501e62b6858518a60edc03c83d8888305ac0ac81f480f315b42b585850ad238542e880790ac63aec7958255052e087c3ad87630e4a1f347018f23082e110479a45638ad616142b48ea30ac63b42399c53102fe14e2393c5310a72170e0bf84fc8ac7095414b821f0eba1ca43b1873f0eb61f3c39284770c3e105426e8e030ac6000c002805323b2116c16184b307da3c7478d84e90832153426d867b0b8614e40c680a901c201c422586050b91170e38b86ff05e61a3c77b456384aa0a5c10f875b0e4a380c26e87630e721f3c23b861f0ac6116c25983ed1e3a170c78d840127b5170e12a8297043e1d74394875f102e1d8c39c854d09b619ec03a80e1089618142e1456384aa0a5c10f875b0e4a380c0038ecf04aa0a5c10f87630e7e476420b8ed280f33d2475c8f290c3e09542b184150eb61d8c26e87250f9e1ce47018f2107da105c2598f3308b61004071800500f117463938f491d721ccc2e88ec50e623ae47a482f905a60d1c78547338ac61d6c3d4808d0819158e12a85630e630b9c77747279d46095414b821f0eb616ce3d48d3e8b63001403d43e18b9a181c2f140098ad616142b48029001e003400583b7189e002439383e11c523844715820f0c3e16c43ad87250f521f3c2d98e1f0b9a20142d08e1d07da12cc22b8007081916ce20a84dd08a6380c25983ed1c3916c612a856d0b0a0be4173821f1c32385c14584511c250f862b6856b0b0a15a41f08f491d7216c46138f208b63095430f83ed09660b9c77785630b621d6c79487cf0e6a10522d8c08d04aa) (ReplayFast.packedGroup 6 0x3bce77990b505ca3e62a29c2010a9551460368268a89f112c87f528784d20984040824080cb1bf40329287048135ae3868d6aa89b047c2374acf8a421b3a4afc331064e2bc24a8c323159d252e4a8894b12bd25461988950a897198c19591f692fb18f431f897ca89307fc3868437230d24961bb83751249511e1f4806aa88b004400f80c0a7cb002c9f25443a7de0b4a9d8c6f50dde4ec2a02c6f50df25012a20c3f11a1950fe1f88eaca87b0fc477a543b823e312a611c6f50dde14b46115439841a035422380fe8f6b0274a1844038f6a100aa1bc5b91e454d4e9a98bac9d7350dc27e4cd599aa3ae2a09d4131e452c5e31582d0938b035421549b7936e2c5c1b489c496ab1c343878b54a3ef1c3c8fb543789f6117c29c543581a201aa8f4c02f23d101960329424a8670e0c5ae54318baa0a0a8e8c1e323a12d4e4e4850516a526e61af837506ee26e2a08c1e3282150be14f82a5070e0a0aa16c219053d50ae1988afca853142c5ce54278ca23a7a4fac37506ee27d24dbc37506be26daa12c6fd0dea1bbca0d5423a28a45d41f8915aa2b345641f99142a843024c04881f4856f1bf415882b3056d474e37e93db280e474aa0fc11b06920b32a0ec09d03e9506e9208240a83310cc95a514b8cc2452aa0bc1a1018d5056169831ea62f078498b54138c721a129edc5d504f935ae9ff86611ad54d961ba93649ec33d849ed4fc5842e097a412c1f906fa209462b8fc493330dd41af899886330c6c18c8149047950460f781008eab144c3aa52958e064a52a07c14309b54a560fd9294827305cc1b48138a763192436753a7842e086c18c52958706144431e86df2529452e9d8869f06e2210e42186be9e3717fc78d4fc58e0618ec341499b8706266a455c323274d22a645488ab0b051b667e283f31f791a262dc85bf14151a1634486d90d0944b633086869bdb37b48a583ff225950360bf81c2a81718ec35f540983f624720e7c66322fe0b048c38831039e1e0c7c752278c7e18f4535480b8a1a2aca36fc7fb0ff220d440586830dbe489aa03c09904fd2e165c2863f16ed501627e81e909891d5635f87550339500e41a9386a1eb43fc87a83f121d13d867b0914907ea44da202c5bf08094a3e956928ea36719448d954018a524aa29ffc70d0a954ff60a6831ea7f73c8c75683f904254b5e09d84b481af035c96b520d845209827aac70d14e93c8e7aa8f2327f63fa27adcf5b1fb23ac41748f908427084c90653fb85d20bf47c953f98a220df43cd53f382da1a629edcf6122754f3627d84f5030648da9e1c80b10654eee388854a9e473d5475b4ead9e463ab29d3c37523693ede1ff83f91f6d0ade15b81f4a72700f41e4538986a607d29bdc11b03e93a462b8856f1d214d9e0298ce6a6b706240c0846ea6534c841315323829a0c72990c16d04c14c763b2821e8eb300f43ac52bb837e3a7a6e3c11b2575084e1098d7705ca371a989d1c9081d499609292648ea347bc50347078e0e1d42985c60323bd3f26911931d0785252e193894a944729041958a229f1b12741e74ead9f923ab41748f8ca61306241ad51df80d208f206bc0d723bd48361098d94a3671bd437791b2856f07ac90682b6a5cf37dc70683f11bd54af603384c107d94aee1a482d2a5373c5c6f18f46a4d31c0c31e8682a3db47b45408323152d3d3e1a38ec29d433a841748f4ea4c706e4062525d893a4b62918c05519ad1ed63da854aa43b00b46c2520d869a027496b5209869a0a028fbc3ab18a7314c3c951ed864e0cc453c51df812a0ada8dac201236947761988a8ea3a307bc07d51cb81aa4a0a3cdd27923ea1e6a8dac7150ffe1e6a8d9c52b0d9d46c600e80bea357046423851879ad6152a1edc22907b545fe3318686a2af49742a54823906a208a8a8ca0b141a16e44ff513593fa283c1b289faa25f0254061512b83c207ac07d512995660dac542511d822e0b4287dc0f5007e030a87cca0f06ee27f203ec0310f4e1cec03e43d987b20f1229ac54d0a6943560bc812099cf00bc67350d3a75a4ca2868d221274d433e37a937a8a8b14042a246438b1e190a866d38f215d1b6e1b786daa07707f495d475186d61d427a2c11b1e893cae0fd8f2aa07300d48ef4e8b8b163a2a817c03707912ede2828bb6a01307f497344e18a1213822a3c53b0a8d384e2cc9008998b00bc709466f849e33121edc14107b511963378464892312449e1501187624872417c3b1105d1e6e38a879a8937126c9dd5009807a0f12803c1e103d603fa7e7c391072e05f41ad4e198b1638627e1c04725313ea627184149f3b4b5c13d4f95821e04da7c7c66306093db604a809123293d2e00e800f01ee06d40604df19e9610041fa8df09e97455c1fb8e049beb07a40f181c29bdf018c0fa49739bde10dc21a89729bdf25c421c8ba29bd3095c9c94de38902121c79f4de19bc2378c7a583f91be9378e6f08def1bc60fd46f44de19bc23d2c7b68df49bc337bc6f04f6d9e9610048974df59bea44e27a5c3fd1e953d867b083f107de45b27b0d15d07f6454a7adcf5b05ca0bf48684f5b9e6a0b9c7744f239eb60b9c1728f229eb73b9417e90cc9eab3d5486982fd1dd93d5617382e51e8d3d2e1ff83f322a137d620083f7226937be6fa8dff07e237ba6fac3fb07de37d2671c2c3049209146714ce7848e)) (q (ReplayFast.packedGroup 6 0x319e386833118ce3a32a6fc4130861537638b86cea9b71c2c21d94d70ff61ff441a881f0cfe5366371860ca9af07fc21d854aa9ab1c6430b54d383863fbe051884c88cf119c27e4f679fde3d9c129824d1e99489e2d486fe94ef489c53b54d188ea12048b954cf825e04a41d2927d03ea05ec96e54cda72a223aa65d3ad004e49f402e82bc94ef29a43208a76a993004400c8088a93b07f4a4e5459a8b22952a63c1fd0759208e2dc85f110464e92a3ac70b28e95316283844f22e1530e95080e6a98305040b7546383fa518aa5fd14308f244faa5ec62908d152ee83c909909063b4a588cb1106e60d7c54354b98b721a1aa5bc7a10a393d1e7a39148a29b453483e90ad090e3b5aa5ac48320f552ce044805900be10ba7f7d05d1fde3dc2a2cca4b14a624b4a2c8a34a82716e438594131047208c30654b180be0222a57d07d07fe36e29b9d0a320fe11f476c4c5398a60e7a951d07d214211f476b430580920f3a0eac7930f1e1e143c381d506091e2629786d48efb1bd43758612868b1c3c136c2010ffd075e0a0831e839b0d8413687130be2073415581d103ae4dca0e6c77d24061e243c78345039a4a8aa52c71d0c3106660ca81991d954a7694e8e6aa1ef42a484583f120f943d6411867ea1cf43d487390ef07de43da94fc201253d212e280884aa9171664a45452b8e3614aa5aac70b16a940e62c99038a8031a9ca0053238cee4c8a8efc5ad23bd11960a38464a6d70e2c9b54c8d806a32323a4c4390e914c2e82e905107e2414a7b3cff5048a3e0257ecf6715fa0cb419a8aeea333312c8cbc5a726152bf657e8329167940c652b8dd916bd3fbe1248fee9fff08342ac4fd79ffe44141248fa09ec7465ca529199051239b2747c0431f1938fe71f90311d1e0a247eb4e5181ea0a9271cce39052e0a447b14e399ca20a2c71c476f84b21dbc3c94d559fce355474d54ad8e2a290aa55c05d291152a61e494858a2a1e863f687a0a49f027c277818a9e8f45cc23e8f46a3b7476ca428ebaa3b711ec2438eb29ea73d4c8ed924ea29b453476e84811d9945362428483210537c66f89165229a0fe46fd50319c7e40c2a4dc32b1439523ea4d8329066a2c2a806c0d301f536766ce948f04aa091c80650278b4e08ea7b3ca3514a60cac50c4829905251c272ac5cd0b9e409a71fce3f0516395271fce3f05223d9aa53c9fd141a0cac4fc54a5a32e0a2c8cc4d7ba15e36f412a8f829a8b35ec6a254a3946e0e6452e4d7b85220a5c6bd54a1947e26441bc8a08a93f28d44ff83791315527641492a2a9372d5c1968af6a93328fc510832b14e1525e10081fb1311354e82e905107fe36aa6a7cd4f07e2354aa4ac3ff07e64572414c8290c15524e54889a106c62a1aa48c48108ea381a6cecd9d1b1e0924704548f9fc6093c7ab548d9fb63ad423f8fe4a90f46849304f5980621dda7a8c335065a29e26c0c58d22ed35e67a88d9f1b2235e41268d809b3f3d6412982451b3d3d66a438dd09ea33d4412b824b04a23d627a8d0011ea2093c7d1500184aa091c8005275a4ea27eaa45c5910b163f9a8a3c58d0b2616648a354898b4e08f2a43c2491b3135dea438d671ade11ec6bb5487a90e121c23e8e06a90f37ac23f8de4a90b11f47f0520f8c0e36f26cbd20f1b76365c6be520fa90a483c7a6548584aa091c7fa54839b76094c6be4f539ea6493a802ced11dae3b342b18ed49ea711fc243907a985f003c6174d9784aa09246cb4d9b9ea637746c182491b353d4e8028fb3049e3d4a802c24704aa4012a40cfb91d5611fc7e04da39b7a35f41458da2a8ff42741459018a8fb51f46da909b07fe41e2a3ed47d07f610046d7547d9b760ff483f5395a60a36ec6d883f11b5d4c169ca83f907fe41d264dd30509b529d61b18c9a9447288c53a547b91d610d4477486991262254446886924ea222a88fd0ff1ffa093c6e6510f8bf647e44e25037a1d237341ff90fe8a5714ac2ac4dd98b7e16f45d44d939e2e0ff46b94d479a8e37746ea83fb1bb1351e6a3840107fe443a6a3d11507fa447a6a2cd47051635126aac289206d18766aa861d1b2501f603e880090430a5c410544d8c6a5132a3cc0391acd51b6828905307e636aa953cf7b052e39928bdc60716cd407e81092a6961b3e0480f828b215d26c680b828b1ee90db64d889bb151a0db4586508da2f651b483f83ef211945ee83c908707e2426a810d17b20420a1c7c152a7a02a41c41458f7291c31c4c47092a6950714145c449b193620de41b18a82936326741b089b0993705cc64d540fa81e05ba873d0f507f60fd487354638e1e518c1cf5477823211aaa3ac5b90c1951ce79b847b1e2951c6389839ea8df16643ac460b8e26182a8edd1db1da951b61fa83fb20e91ffe3ff91f09d0f0fcc743546b84024a9638a92a4a8d309c41c4829c96670d7c5994eb983063ae2a30c08504d14ece1c691faa2af51849d94f8f8e1a455c74647b58dfa175414187b5013207d21a1cf8f03ab07541a15467853e0d1c15245258a4a1b3a90cc63b0a1a4862a32c36b161d518e62b8684a8c3315c934496187062582a2fcaed053951761b4836b1391516e29192a896330ddc1b58b18a76300fc06051b38a5646cc9d885f2a8b318f438181fd06624ecca2bcc57270d3cd617b8f34a8ab20c493453ff83fe4ffa4e0c5031381) (ReplayFast.packedGroup 6 0x1204400853b27e21d646488d308eb312e43ac853d0a7e138c5c953f1aa162fb29f1c3f527bd4f6678d8429085e025c06e8026a43f1c943e793df19ce344a8fec2fd18ed2f3660082fd18050f469f88ce680df01bc0048cc107a2314421fc2fd18fd102e0048d4280df01bc66085890a7a14fc685840b006e2f3c79483c51a4e34d43ce843f0e4a34ec9ef84e31a3612e45c9440b80de342c6608589081630745e685891a6a10fc69d848b16be121c6288045037605940b1815f02a633a45fd942104ae0304070807c887f1624240843f07852f3e01b80ad0f720f122e4cc19243e30545e7857527b1110e5f78163187d023e29e808e87970a9c9f4406f80120fec2008d0b235a4a4c9de83cd179e015ca834009998215a403791fd001234f41fa84011a362fec9eb84cb262900261e5856d088634cc0048bc51f1a34e2221c48d079e4c540078bf7246e0fdc25c8d1687970fd420084430b920f2a40ac5cd08121f042f043cb8ad24f8c23983cb091a34842048f8d0f7e544c6984811881253e467744438c0e10041fa85850ad220442e4881527c60f2ca8384430f9b1234689444388e6017c9eb848d18320a5c01a8f8d08861f34a89c7ef19dd541e2468bf2a7c70f3c98a800b17da4f8c5f9481597ae31b49ec8c728f9b12e469845c980120f3c3e685c8902310041fa804725b2172440887cd9f1a1f32408d2d9091a11cc2b48bf31a26017c9eb8425257a541a3e6cbc505fa129462445c99f1a123463b8bc518e5171612a86070a7610f43e387cd102a20442e485c50c7a15842f0550d8a76102421e87c70f7547f60378cc1197247f465e84330c2a181c29f853b16f22dfc26392d8a3fb10cca868c7f0c0e14ec8fe550daa1a544c1e7804905fa3002a89cc1d0a7a14fc23995130f9e339c60c8b6108ba2d8aa89c6070a7654463e2843caa1b161465e85c18a76181c14b843d0f8e1f3440a88110bc615742b0863d0b8146a617c8cec99232d945b384230a9e184262fc641186901be0378ca4887f1e743cf87250f8e4f7c5ff8d35087e346a5ffc53b0c0e10f23acce130786120463b443f897214fc5b0440b88f6339c39687a3078502b629e840a80df3304056856d18be54443ce950d0f5201bc5fd8bd7081200f4a808bef17e6138ca8182fd17a501be3cf87c70f3a1ea42b585850a7600c47948cbd081210fc071806f180631cc9ee8c6e80df03843ce87a9081216140188f290ada15ac8d4806f0eb20a1414582fd192230645ff8c009923324461f93dd188946a68d4879c9923544c04b8095192146a629f872507be00c417991a897ff2ffc60b551383764caa90fcc192a2630028d4c5851e5215b490f91a91832544e2488c14a35301140dd81652352337aa88c58510022fec5eb803d242554363d187ef2a1a2fec5fa848119dd54363ce87250ada161429f80311e52543424084871a62312424893bb1a2954363d187ef197a33bc65a4c5f98be3302a82c1631899540e24b924498bf058c62f4bff892e2ffa62fd21f18bd33be29e853b19dd487e17e8c2c9e5311ec1e3921f19cf14f429f861f08a502b6a8180ad19f60fdc5f48c6905fa321e0b18c38978b14f429f861f08ee2f147948452978b14f429d86b708ee1452056d50318d25414a81950d1a02342c634856b0b0a15a40b18be9005e4af40568c11178a01a4643824719ce1d6c17c821f19da0a1414582e7191e3d3c6634ce7809a011430f853d0a7e1ea43e7840908a633f423b8d0303764a649f2828501c2339a056c02f0c3e14f429f80e3052e54443ad87630f9e1cfc22d80070159544681c82f305ce090c1238cd9198e481c6434bc5978a15c42b780452a22009c0af9420aa23044c1738cc6aa1f025c013550daa0631a42b684912a0b0bf461c550387fa0fbca81856d0ad214f429d950517ae2fb401e950117e6124425c8bd307da121c8e180170f4648dc3f7848b19de2fd2a80c53d0a7e5402a82d5052a1a31b2a80c47b0c3e5404407550d85fa5422a85c4872a13058c61e55058ad24f5c25c950518e615a49eb84b905fa058c6225507978e15c42b7853d0a7600fc04b80270996133c0b49337176154162c2853d0a7e11ec30f84530e5a1e8c1e491c3007a058c61055038b0a15a429e853f1a3631fc5fd93d7007a12e469a847b0c3e0f24a80d21f08a5102629e85cd08114f7e29f93de881702342054761a43e53f2221c53b0ec21f2c10f84430486038404454ff832a145aa7ec53d0a7e042422a54fb881653e63d487eaa9ef045401351fd96ce47f45b253bb80aa0f7a986c5cd081d12de9dd930d096d4f6e9ed9397085953d6322864b1e3553ce1d1866d0dfd01d605080749f6f1c842fb855903ca10ba605c00f18153e2e008801f0185361e8c182409b0b3e2c17e82e71dc51b666c28fb70db136166c88d8507e2361a9abc4cf0cf10d3e1a793569f173aac1748f8aa9e318bc1674b85970a190431e8b74a9df0a6c062462d8c6218b437f4fb988ee3ee2a76c47b1fb553ae5c8863d171d189e31386250dfd53a632a84d30cb5515e0fe870f28ae0e7aa73c6a906b50d668fc86af0bb60d623ffc713040210d43ff46698cd619a42c154e58bf24eaa950c1fd2541538e19c8846a5434a8407454e1867609821edc66d07b5535e22291fd8bee1c8430c419ba3fa066a746c71129ad)))) (q (q (q (ReplayFast.packedGroup 6 0x130629d88150866002421186ed0dd61bbc31b86910a7e2e5426588eb11da1bc42b2855d028610949e98b6509823a7448889728c6f102c230c53d0a7e133c5c943d38846118438d871f001218e431583d30c6e131c32b46378dda1b9429e81d30dba14fc5de8b51177618dc61b853f0a7a2d44190832b257e2c2231bc53d0a7e0d741be836513d6463459644618a7611841e9c81508461bac004862907a613e40f4863703d61bc429d869127a62d9441289118e32195a412c5810afe25cc74e84c0902b108c00486370e3e1c6c32b463789aa14fc29d84cb17290f4e004849f0a7e14ec1e98b950a9e108a2b2c4290b8210b21e9c423001218a437786eb0dda10cc2ae85c1085a13ac36386f10a9e0f4c29c455d80de10ba1e9c20307a5108e31b855d0846159231bc5510abb00242ae849f099e108c29f8b868abb10cc9644423886618dc964855d0c6e108c29e853f0a422e4a3e5c32b10491d3e29f89d68abb157433d87ca8c6f14ec29f863686af062435883568abb14ec29f855d0c6f108c5ca46119a6a11f4685455d884614fc26c8b988847108c3a744c1902a157468344238846079423980090866130426685590a42195a260c4c10846035429d84330c2217221f7c3ef16c9130621180d5099e17dc29d85c88847133c3a7843308e6002429d8637097212fc211842d16ca4f4c2608d070c22342c3038ba289830fec6998bcb08ea1bfc2748d38884711cc3a784cf0c6e130425c83bb001214ec21986f50dfa17dc21185c3179a2f245b288eb27a6276c29c8b2712e61b3474e83691a8d20561fd840117d118de004853b086610ac2178b6527a618da33fd3c30cfd1f2e239865700111d3e267840a8c6f108c1f7c3ef07f60fd467d45c58306009a2e0c1eb084a13f2004c53b00122054230c53d173901be0f784c4801301bc40a85c10c6e17dc1df80090a7615442e284608c6f14fc29d8433085212e45ca45c197fe205403780090a7610cc2a885c1077618dc21687cb03d6244435384fc8c6f01bc37a85c3086620542a885c1097e0eec5e68bc90bee1bd427f8bc3102a002437081d903a614ec2e289db164e3c6c31b82bf02720da48df874e97ff2f0c3208cc0979b13d427b86f526612f260c492c697872f0c40a8564978f132c5d8446188c23c6a5e1c53f0a762e5440ac4d9099e330429f8815175a148428f8b99173618ec5c34bad8a7a14fc5c94815899e14f429f8b9300de10cc9998f0a8f9b18fc3208bac8f9710a421684b907ce07ac21e84fc8b835014214443d8d561ab42c144138bee10b2037c06f099e01bc004841309960f32209c009077a01bc29d843d198210cc65287cd0b8214ec29e8b9d082623ac037843d077a002466084330972118c277845d08c22e2c78d87cb090210bc6248bc91836079406a921126322fd23e6c53b0a7a2e7447587cd0972118c22e846117164f643e58481008a31223e6c53b0b83132c5c5847b090234c2037c53b0a7e2e54037853f09aa2e1a037c43d00de002466084730b811f2e24384851a050fbe68b83ef1a0d1f2606a842e8f8f12e461e45c19a7212042428d07189a110e02491ae887b10f429e853f0aa2110c5c945518a7e14ec5ca4443887a330428f85210a7e2e1c3208b9a887b01bc004843d0886154420a800d235a341a2a8c443087a15442e087ad813e10522a8c4430a7a14ec2a88b9c8b83170425c84330f5a07cc3e2c6fd085d1eb62e084bd087a07d404d8fa88b83110c660853d0b8212843d6847b17111eb629e8bc707a6344c1f78b6287a713041e945c19982110c21e853d0a7647e420a809b0b8231142438b9d098e2e222e0c59508f6339c39687a3205e16546008bc3007607d479484c107de3052221c4cf088515761fe8bf68887132c660806f0b82138c221855c8eb3035491245c992e62d922e2d47b11ad17062e0847300de00241e68d068b83133c2b2c4cb0abb14ec5c5443d8822174c2eb8009087a0f340378cc10a7a10f4205854f1796341c37f84bb1712110e23d8d32887b14f429d84c71739102e29e853b17390f4e21281f480df0f4c660806f088632921e9c40b0f5a01bc3038cc10a7615741e98473094a12346248d3119ce1f443e3843d05ea1004670816d17e90f4e3d6855d00de33042c4800907a62fd420087588abb01bc3038cc10b12002429d855d0802171421e87cb0fde33bc2398485235e0124610455d801233042ae8473090a0f4c8d7804917a51576660858900de181c35b8815178a17041eb800919de1fbc3f88819105a15742f0856523221f14a838bef17ae4a4417e82970b911f161e9848d02da337a3d6c5c1198201bc22186070b1214fc29d84331a062f1435b8d01102a12e467e842317362e545cb871b0c211706660806f0886181c29d85c10f8a1eb467d47c580de181c2e08cc10b12002429d87c907a610f43e2872527c62fb42e28c6c8f9317040378607198214ec239848d243e54422e0c5c1198201bc221800907ea100467d8d1517da2f143e683d28b8333040378443001217041fa840119f62fb424e83d28b83330403784430b1200243e48cfb093a2f342e08c6c8f9301bc303853b0f5b4f7c3d687c908792f3694b918117991e7e023809701811d662e28c768887181c2c4843307f62ffca8687c50f8e1c943cf93e32386200422183c308f6) (ReplayFast.packedGroup 6 0x473c2db80e901ce30d403683f91bd9008648c889d10ce1a7426a890f11ba22ec38a945310061e649b6835d0afa15bc2bf8577178622a43fe91a500423c74458900901460a84141890106ea21fa44ec91911ba0ee41dd91872a3622728c3c91909aa243c38a88dd1176514c401879904020cbc1cf4bc39232135448788dd11761c54a2988030f3208041b983ac923716fc1969448920314bc1c589009233246c5e188d3123210dc42e4f8f8bee184a5e1c3bb077a2f0c77bc43313892f0e48c891b89aa23b248cc8c90e1a514c401879904020cc41cf49138a5e12c20cec3690a0a0672482c3bb077a543a480c71925e9237e385882291830fc47664881a0263dc4145905e8d3b1a74440891a913f07fc5e1488191920cc438784cb120219841dc83bb09aa244c46f8201120a46d4a298f8f230e0dd43fd82fb05c616fc44087852676227c09888c1066e50f477b4905aa1610d448c48bb87760ef42198437138a219a34ec69d06ee232234ec69d119121e616990ba8d3b15fc2b7865509aa00941de83bf0d3a2f249a082d3072642ec43c84ff249a23b243cc3b9077e0594258469d8afe15bc32a83b9077e1a7427f8879026212c234ed24d121e241445d83310c7a1a749e19268aa37021c9ca550b8866542aa8cc08724c14d06293934091770eec1df86610cc622ea8e7c867019a473a6f6c3b907760ef46f655179ee251bc828550f81aa10c2384c0cd2a1d1afe5e485368d3b1a7438486bea3cb06fc8f2445b8a7e14f422d4c278b32309aa8ac5911001544e2cc821eaa2317c4a87cf1d115d54362f891cf9e3a22c22f1c5910522178c8e78800aa170eec1de94e2920f0eec1de85f7088a10a243cc879120e2202778c52110f93b867708ef0a9f305847915371817e3d8a47fc311047d22ee45d8c4b11fd455662588b69217242c4878711122d242e385870d1215241e4898505120d451682390ad05ce3dfa43ec3bd077e174243cc8790a161444482487990fa140c43c513d8a464d02464c0250036008400988c89e3b180c1dd83bd01be10c278acf150ed63c749b8847b07e6455278ec3b90776451278ac3b90776508c0b183b9077e3c7489e847f1e293c761dd83bf22b60fc48aa847d1e39456e8b7847d1e7d45168ad83f3228953de38c94eb8da61bd430954e38bee10a2a6cc6f3193552e626788e4a68305fc9a0537187720eec8a18de71e570fe489946d781be1b5a421d37123dd17a66619179023617a23f1c5690aea17ca0cec17303f61c3479587fb0fee1fe441a8787240247bc0ce82db05d24e1a270c69d09c21c0c31d87e31085522e3188468a8f74b6418281c2a44b489452e54558cca4cf2a0ec721250950364fe833114194ff6101937ea7e3193c8ca53e3807e0a929edc20328194f6628989daa7130d9490c53338ace4cf2998c973148d3e5e7cb82f91de13e5e7cb8ebb05c63a927cbc2e105f63e5a979c62d08dd4b562658538a5a70cc48da52c7870e4a0294bd3f9131548964c693f914c5487e2d4867727ad48467b1888288071c442dc8402a3eb132c9eb4449889218526c2c71d23812cb66c28b2ca38f330c18f51bf8b3246fa189c313271130ee2b58c3aa28f18a42374fbfa28e522c7df85871f79470e322864b0b0546fe01e92d5078d083610680fe96370e0c58d4f939d6e0b847c9519180760f128c6c0372303162c2d183d8a2ef0a9404a829c8ef31bb43bc47358e6a0f3a864c7192509209e4138f83052639b2861c67727f942d682682e51db92cb65968fc0a057138ca2641cf8b72073a357c6af06b51e2e1b582c126921e2c99d47698ed20e72794c075246513ae27581a50a653c36271846e9dc30b9c17c82fd1dc13bc677882e505ee430a778cf0d05be3bc215ec22905793c2e33694e29d0b143c1cc4e398cc252e271ac4d70cb5067e0b98371033d351e13d80d927b534d62b5857b0cb534764dc945d135d337e240902e99af0b0485a445f8306117c27b434986920b520e8c205038903ae02094f681cb03940e880ea92f71c2c3c98795106a207ca6c8686839f1c4421a81ce87a70f4c66b8437086a25ea66bc96508762dca648c2e91f090c6613d827d003a0c6261bc58b07fe335a60ac5690aea196a1a1c36b06852ffe13d8bcd813250725e5c33523e12f0e3888e8d08764bca5dec1f725a52eee2728468863315cc2bd82d306311f363e694ea9197513462548c9919623240134bb58df252ac18e4ba3853238d2559cba315660d945424ba386f60d845954b51837a0a92596cd8521920b9478c4b098b22162c2ca917693d715a41f64145874605149bd866d063525e697f81c08be717cc30941939c7240ac7df82891d0902be0198193015d24462c98d1d207120960208f95034a47120ccc1991c2a065c72f481593aa2e442888b8a8fcb4be464147dd8ad6471a3c1c10908fe187c22c471f808e03021a1c3270582198c34f94550f061e1c1a1464f81be477a323c4cb0cad18de74691f528e118060bf82070a4607122e4c507107d171651b871514ba1364530870f146d15963f287dc8abb193c323858289830e9430086fe8847061c2e243ef807e543a1e9cb71176a10e44bc40098012108c348881507a61bbc29f853b08662e5426584c1097210bc06a83ef0ca61c642e443ef8a7e14ec40a8b95098212e4004859b07dd)) (q (ReplayFast.packedGroup 6 0x31060048c40996300246584cd7801233fa5f8c00917e1332e0048d2c991b00246954c718012332a5e1c00919b92efe0048c7094d7002469749e98012347a4e2c0091a51256e0048d109233004c153889d24f9245e2c68c8c8dbf1c0c36f490fa21e1f22485c5d523a508963148224920f094480045a786be5172032c5a700c924160fc9364920751fc7bd490185ca411a47dc5910bc123e610c901f04320a74451417782ee4d8a47bc0d5085923d622292aa851f0a3c72748f1842e23b67b3816d1b2d23a638d92e891cb4db490282ac91c70d7c1918cd691bb002467948d382fe080c9ac48c9806e320a461d3b901d122ee92f8888803f0a1400f821900224dc21a0d0430682406245bd4e7071d21ee7c88f9f05b63ac243bc877120621ec28488fa90ef22dc43b850110e922de282850f11f122c62dc88e0915f0cd42dd83b8915b16042b894e891530c7c19e489d915a225e10b933c89c3199c270488784323e2c7b1487f84323d8a43ec43706891e469008791074d21ce2c0857109b24b3a433c0a3285915be0c4856e90bb1c3c95040d180260824068807f273a4b1498840d1802603f494180d12589212e386917e907f004c0439486904712e42b348078d161a4437f47e9812e4ae23dbc567243e211a384c48308fa4402374c38b03891a7684f8ed305fa3dea335c43b1279187633585ae8c1b07940f581c3038a02f41c8460b808602222e4c37713c116de28485130a1e2efa0ccc19924ed15fe0fd81f903ee256a2b7c21b04321ac41ad43bd89fa13dc3538538877729944c78a3927f229aa1dcc71313d100860108dd507f24452010c3f307e23772009c02111a615bc00983b9077605b487340218042136447688c908660ef22becb2d287e3c8a2b7c3b9077637821dec01304db1c54136417385360d3a00dc4d90895004e46983b90776423421980131e3a232400d871528a61ff48d288c911a60ee41dd885d115e4c142a4401b8042136447640138042136447688d307720eec00980f52729004e21988c904024a941ae82a502e62324009832f110d004e2b781730afa004c1de88d307720eec00d908c8afb23241978896803715f407a8826802705cc469801b0772004c1dd808927290ef646483bb077a080477b92a482e705cc46983b90776546c42e41738ade15f403681728afb234c1dc83bb272905ce46481fd11a623b43848173242e4e6a2b7c4d9004113d62fb93aa873717c41cd43bf9a8a18721cdc221055905d6336831c82e710dc46941398c7e0cc4a2b402580623322010c57d027200841dd83bd077e00944618873179214cc0b98143098a1bb40ba40258ade04e4461936b0afa00842bf802507760efc27a41758c1605d42b7813911861aa42be88ed0042238c1cd86d282e705cc2bec4cf0b6e15f41dd83bd120e2714478885d11a623d41df85b9087245922dbc8f500420ee41df84330afa238c4728f1d120e22bc47888d30e1616e4411913f090215348b7457d804215f4471456f900e23d42db85c911da23dc2b7860b82720ef41df88c3179223a22b7c8070a1a172426e857f0ade008432983b90776234c29894228b93201c2bf856f0042194c47a83b90776234c2e488f70c763d822e4c8d3100e15fc2b780210ca604e447a83b907760ef41df88c311ee2f2431d88e90a0e1534a11457d8afa463a2dbc63b11ed15f609c83bd077e2f2446144f589ea0b422b2c66306561a0a27acc4b09b50e6e47a835d24c905ce01084da827323d42be87030d3e15fc2b780210272194c1cd83bb077e13d40b9913d11c623a431d853d0aca312c4728661298a17243db854d0a9e1a7437488f10bd618620b9c17310e513d601088f50afa238c47684f51191159647a857d068622da27ac69f04024e22270c60b0aca17220b9c021027223d427a81730afa1a7c1b888e911c616dc27094b88afb04e447b4173827205cc34f88f689eb23dc28988e282e715f41dd83bd077e13d40b986f30df215de27e81eb086113d61de83bf0dd6153c27a4173877a0efc2bb84fd0dea24140b9857f0ade008409c865311ea0ee41df88f711c6217438183710c7607dc3aa81231ea515de1dd83bf03d213140f6857709fe13b437f85eb027223d401088f711c62394381863b0a7e452a2bbc57f0ade008409c865311ee238c46985130aed15f609c802107760efc2be45b791ea008447688f711c607ec90c41398b6e0efc8cf88730b6e21f427f8ef111ea201c476870d03f6496c3fc9201027116de3f4843311d21a8429e85b7073623d41dd83bf1e3a241c45788f111a617c438585b90c1a46e23f4c5b70e364b242db92ab11d223d427f880710e623240fc836329721c3c41f87e90f320eb2403c02111c51a7638583bb077e5444374860d8cc2198c8aa88e48b6f23a42db88ed1192008434e86a10a7a1c641cd88f507760efc471884b11ca312c30688b68d3b1404471460d8cc61c3493c87f7100e17ac309460b889e4b5a2dbc90b073623d401083bb077e16dc47188ed11e25444474885d109614ec28086a1242a239462587f71bf222da2dbc02107760efc48286f9193515f6a6c83bd077e13f439984f48aef0ee41dd83bf1e290a866f38df307e23822010c8c90042246444e886717861a7426a890f11ba22ec38a94530ffa207c8d282010d6a245ca86860b0c1a) (ReplayFast.packedGroup 6 0x22ce23a84771e3122c6a398f42862703e40788141067249ec0fa8e9d028a0c4c77b809d031522b67c290b104aa36fa453c2b1286122966f4948291471c0ca05479183f20dd43c8890481af02dc0588d2d0176080c1d280d303ea4ff4800822b01ad1d7631691aa88a318ac22847298eba1ca468648a18aea196244ec49d0e69224614b946e911300bc029824700f5221e00e828090ef127c32d47bd85221ef241bc7a90f9e20da43ac28b1a1121ce2dc85bd132921b626b833c90d7162c01d83c887570cd465342c18a1a140456041d58cce0c8c16081d50755219e4bb850312dd21965a285031699218e531850314b5218600a808890b7216c5ce8ba70a0e2e2a42dc85b0a1a14045d0485b9722140c5c4485790ae2e9c5ce850b13b5215e42a89e10a06276242ac5050a222e82429c8530a1e2a0a429c9d90a022752414c00b27e91cc61d0871b0d521692126cce30499186633392d68adf05b498542ff99aa0bf439840a5821211f422b4023a3d62f2200cc21705fe17dc01180192992186200cc0a50046006410d82170dda075c41440a58046006410d94c924f615bc05288531122227411180731169214e44e88530446215230ccd970c3210cc22288950046085c6cb88f906ba51ac44640238032215c01180190436216c0b2816d0425216e10b806d04c5216610d8217066e497a42bc3210e4520761f68de08f030bf476f43038436085c45d42ff80320bfc431830310ca1e0440e885710a520763c082ff10c60c0c43280190436085c1318161286e21623c0c2ff0e46085c7b3885286070bfc00c889d043649ec42a856f0606088c011833b10a50bfe10d82170f020bfc40e88bf24be0cdc478889a903b23e41ae889d0436085c40e925f06420cdc478888d113207f41d385f10f2a223c40f843928e9215e10d82170b7653e46cb481d80321e0440e8828860715bc10d830290a3410c84f82e71ef50bfe00c8301113a15bc11182fe90530cf4512802285ff00642b7881d111e0bfc21c8898903b15e444e82a7042e098c0b692868f03085ca70878086070c0c82682f31edd1e0600c856f043649ec44e82ff09b2470c11188b911790bfe44e80cd11f20d743c08223116622f40fe82ff0be2219c90d8829275e0a444504781913a033447c835d111a22640fe82ff0be2219c90d8829275e0a44441456f8436085c7f642ff865e0c8c44440a58436468a011c21b003f41847b882e72079006600c85f711f2160400f80230ae2195436486128047228c011401f91e2224200cc01911f20d7444e8219003e23c444c8853111a1c4c81d88670146484200fc0190b02086c2b8801f0cb60294456813108960bfa052c01f01490bfe8218f7b05ca3b4a052c8ef11f1008e10b8262803f23e417f801f0d9a0064011801110e6029432681370f0221dc2b79445285a216c435850f114d1e0610d8ed712023dfa052c87305fe007c12180190c7222742c0821b0ae2085c32c826304c2058419088610f02215c2f880a511a2504c463478190ea233a17fc8f9071a221a0e7c327039d029635a88f906ba227443a85f10e26214442c886d11b65274a63903b11c202940ca83310b6a1e4c90d8d090f02207498e82fe90a322742f888f906ba229443288b110a12296389889d0be223e41ae94c70f2a207ca3a88f290eb23e41ae891525a61354430485791f20d741f188d1118e233c42b85b929b5218644e8861121a242446b88cd0b7217c48c7485f83fe039a42dc89d11fa217c4628875177a229200cc4330b0215c442d8019259d23bea22942d072d006600c82170af2134c266869511464f4c1f68d790e464234447485b886646cc477885b087623aa45cc43b1171470e44c8853087622528d9c5f7294a16042b894d50ca9468e6be93551b513fb67f68f4d05ce3fe2433c89d019a23e41ae8866a3433b7476382e71d45219e43393ae9147085ca7094c8910f221c4514def83da079ca69406780ce37ba8c7c33103fa0ee28c3c0a7256d45fe6f381c2a2cb40040e140a18142176c13f46e982fa1ba28abc36128d5455620a85d70da5452e101924b03813ed67da82e91f1144f606e8026a22b02c405b8d2c91a7149c469510fa376477a305c05f0c150d461a88392a1a7024ca0b48338df21bbc34c47db871a07222d2c5a5244d122634284890fb620ca868c33122ad004e00991c28fc7004c3f1501980264d0a075c01301d51576009855c87df004c1f7443d802610f22f9c0130be5108e009842292f3004c4bc50098026532a800c01325fd19a600986689f6f004ca674f9780264b2a7c8c01329e93e2e00994869e93004c8d94f1d80264c0a78dc0131e353a760098e9c9e2b004c9ce4ef780264e7a778c01321a5033e00980ce9c73004c8684df980264b726f9c01326b937b600992209bcf004c98c4dd580264b126cfc0132415072e00981ca9a8b004c8ff4d2f8026468a696c0132341009e00980268b07004c2c14c918b724e9263ccc911edd09361618c79049a318a695c1ed0dfd34a60fe839e9a3f00fc8f2491b8cc6246a688c35d1f2d242e3858e388a4b1a9c2924637840218da483c9071b3d0ade15b890a977700f4a8946318c622eea67fcf4918b90af62fc82bc8693046c1a44cdf8b2a337a679c4a327a533760fe947088cf11147db41838306119a0b9c09502e5))) (q (q (ReplayFast.packedGroup 6 0x3e607c80f103e94c6654693552631276611082c300ba4c5c8c149a7824627624cdc9a713362a629c4c9071ee14dde36c8d6905ee008254fca9f04da2a329b8cab1066a2a3a9b2c34b059d4d8e8c1823ca6bb02c405b8026921324247d6480b90162ae2468c39711a20e429acc4e50a614d561ba899ca68710cc136534184da2b12888c6f50da537de1fa8df69bbb2a941be899c934f0ddc1ba89a69b0744446c18fb304a237726c1c25304ae360a888d0e11f3209546e44f51890e11fc88843a98e1e0ea2631c11908dd2f86556946b151d2f560c08f14916f22dc1cb424b85862f84125824517a92a0646b809f1e290ca67a88a9706522a020adc3a102b52f861618be1048e318a99dd3a108da499298ec221047649061619240a6332a348da8a9ea62715cc8fc53118b4a48622aec55d27a5202e4058aa69e0700fc781802682b7056c723530991f2071c0e480412001441621184f69f430d5408d82d48f5b108c3d6489391e2224a6e7cdcf220a09547d0508ba11642a2982cb4128d62e2a981c7d52431214e4298b9d171614244ed52ff8a1e295a53aca3f14e228bc4c8870f14e9489645293908ca7189c329508b9b720fe48454223948e088c56c4e1180763842811cf850512408a877d225146d40de7ba908305ce41027cac3a103e927be0228f948a0314044f74e57a06e395c20083fd21dd395e6e583fb1ba10a2e14582971cad2bee25186568bb315a42ba86528447088c57d427d8bb209f2149c2931cf50a5614a82971ce54bd651a946b149d4ba651a826d149d28a651a8a4f22ae28a250cca35064628627b5c59b2359391672282911ed54b7600a823899772974a358a36980f301c65d829718b91f7613e87dd04f54b5e5b28b6b139614441f1cb6507c62cd2969c3ff1b79328e8378dad07fe418a4d8c9b12101322e7b9906f04aa36b2559cc8b19760a2c62e436f850a2acc587836f16992f6e6518bdb07fe32da968ce6b1cc20fc473152cb9d960bf48394f5f9f023ddc1f88f74850f322c1438c5c851f0dcc1bf838113910a369bb828f05260a347af52c5904e3dcc72f829720e1230676c88c11d9d4a9e2c5858721014a9601d8ea2a5432cd41368b649c9b50847265209813a482294bd18f063d4a2e26586792387189c8e1527d813a0a0293cc847144949de0679282a4d3025c21852678126375a897cead165a084c9188ead165a0fcc10950d3808a434a781cd2d1e0503ce07680f3007e3bdc058912e938314444e052658d624c2292dd421018d49365848b2ca44f47342b352218c5a48da90fc16b02ca070a90cc06707d9485e31386590ad219e290ad1830471484610281c2a34749046c34be797ce0b423e5c6630f951b1636291a29f4f0ecc0f28fa681ef03dc07781f4a4174f342344fa7a80e15cc6c34ea7a31e1bfa743c6f306960c6a6a7cfa71f0e0ba47534d4d9a9a353c1ff8e86a40b3bdc72351ff8a7214dc2458bc8a3cb28d452a9297149d3a0e51a91b5149d3a06920823e9a9b3a0474183f91a99474e24188b0a39f22c4243925896af118c2984af795ee2d5a899c57b050144c61ff83f9226244dc23b9132a38718b425850b78ae642da8d9c62d2357046491b51a38d961bfa8cbc20303853c7e78f8483090a43ca78fd0ed090e441a787c4811df535a66b48f171ae60fcc78f4d699e1e0ffc1f88d689e1f359c1fc8f0ea31f19d43388582a25f34b40fa5121884613ea88dc2810af60b52886c5d70dfd42de2bd8678a05b2cb410983ff1e453fb61a6838e9f8f1a3c34b86fe95df2bbc1938b3c83cf079c0f981009f6b1bc437e86128cd319a434c4f65814e26ea6ebc15302be07d2010c0211bae44327a1c833275523fe2d588fe9e7b0ef42994f1984420b0c0fa8d2f1b0d3c4e38b86d09e0706040fa4ef983d607940e249d3897e1bfa1c2c9d3070a26ea4e9c37b06f2274a774c1b5035207d2770c37f137525f64be89749baf446c1ff8dd69a1b080c3ea4909921244825eec03d0b1a2f746864b3f808e030a1c2c385167d0f662c583d882cf059c0aa94209dbf0cdc9f44ea986124fa274dc03f225d3a260ab8e53a842030a723c16924cd38ee38c86129bd340040fa4c798226009a4ecc9d918f1377e6ef8e470b0e39126efc58d0b263a6a671c20502fa070a66acd450d9d329e17882f51f092ef61788f7a95ef0c9c57b4a939f0a2a4c8594ba1a54e4272560c1e703e603fa541c29f069a0a924ecc2fd216927569c6905e90371fc440d4995852e173448849158b9a4c4a486cf2505fa3f2a484c2fd1e05241631782d09147228c4828e89051240b2482c28b052e394a278c4f11a551dbe3b7839e887b10f427d4901830a009a47ec2f705f23b72479c8f305e20b6477448f39df20b9485b48ef85d60b6481f48a39c763f1c1488f6482b706140c08026829f01140a7815b2842228c06081a123e5238621b826c81af081406980d701f5236e0f292d091af0e8c0a081f491a308149bf48cf874a050c1018fb70faa05bc0429000919b377c0719120918f082406981f48f933b847da8ea88d5b1f24a59457788221ab42bb48c5868e45e2451c019284201146fc80c08a27144c45148bf8b324e4a45ec11f0c6a3252052c61f014922ee2ca928a9173465c9f891de916b3e540d081f4916712b49e348b1916222cc79e84811e25) (ReplayFast.packedGroup 6 0x46c26eed4212655254e0898f40929b49940508bc8870b0e146ee44e192ee25ac4a9894d12da13844b74e798d86201a1c0c38121f139de7b2895695332a641368ac6926f24dc495836512510d5e1ab85309c97181487090d71b920ffc7fd4dd1941209b44fe4dcb931a029c497492594ce47e20a5c14b1249366626491c32689352e73583ff1a91258604892688bc736ac72e85e32025249606e9446923b24944b0891c94c73c7c77a8f0f1dfd0f6622486051cae0f622d1ca63146d0f6673b892f0b460f640718dcb231a36621eccd4b1cea00c41ec8e4a8b4737440718e7887b3168c73c83d91ce90e061c0837314893ff68849003049e374a73bd11f21fe43a47fe918d1ced44a6250853886df0dbc8944ffba1c2372486b8ffb00624602a73c9fd28d62822a70ca391b4e299297fca3706be28aa4c7c6490ca2160a1ccc98f1472299497f83989d0b295c52e8a371d0a2632a6dd421018153663168468a9ab17e4a0b54a7a4ca14da529c5f920310cce1998a350662294a7ccd0d728de3e62194c329294d2b262de8ac880af352402b8db6925b24b4053898aa93f49049b144c3898646aaa4ec1bb018946268a082d091c727f44fc88e313f5287650e832314713f7ea4f92f49ed306e447c911486670cbc1998b3c85233da472082911fbd438e8c490e3293a41ca18ed18f06394f4630182b89ce7038c49645a58dfe169433c42959b7a35f414b8d4880ef00c403b4293852a39cc1498fa485ab450416a4f9f8316019a5d1c35303150a5673982951745373687f8dcd04aa3e7a304c59b27a1177e2ef8608a93b0bcc7b9549ba2820b4a871d189209d39ce7398f99052e438aa40cf1b0851143624f85388a0316dc2868500a8cb51945a64b2b86be0ddc59542378cda37b411b545596d62cd41be89caa7172cf42dd8b3a96b34e2c5384b1596ca369c59a46b38d660fb21b5cb1506d62d6279ac2f91e69476e8ed9480846f08dc6cf47c99a221f22a11c5c9169a0e0c4de45c986ea17227d9cf091f651ace35985a4a30f07a48c341b7836e06ac0fa5415843640029bdc1b3034e07d29a7c3a322824d3a944c5692511473ea4d8ea2a283045c9bd48b1a39e22c42429140a6ab5054a2a4aa193fe2a8c2dd8aa0a1733bf47d182e5217108de11b861c9f533b3423a8ed49e1b3ea42bd8f0c89e313c49aa4f959d9e5274848411b8236045c7ca82cea817329ca054dd9a846376452f85b914c1534e5338414a07f0bdc81f54cf9ec60d1c962503f85ca40fa9d6cf73237e418a94dc7170d31378e94d8de327594436315865aa07b3dc476482e52079299e2e9910c94932924533843514c9532e5238a5f086a2972a64ca6514ce10ec4985433850a50ca2ebc5d30bae3f1aa62c6950ee9329e6538ea329730bcc76e549d85fa3ddaa4dc2fb1f09081610292c6977b2ef476954879ea611b44d351a1a3423e02a41d3d70bfe23da965d2cb1ee551ce3258d9ea8e3519c169543d9da60bf484f493fa87a24fa8d0ced905fa42c24d3c9a7234151769bc80a09c3700f470d54158b7e50545ad5455a82a29026f1d29b1bc6120c8ba54538e2e19a26eecddd15193a9e1d18ea6a89351549bc54459a8e3d8aa1fd23324561b5a0bac1f5055e05d2a15c03d2855384601b8e109c3700d401c8e1aa4b305f492c4aaf9da6121484f466b955e19ac556543d957210ec55d543780ea0d5c9cb543381423d8a82cc365145d27ce8288ec908fa4162439c87313e616fc4c9542b806e38c2a11ca4716d216ec5b350d9a1b243841f890d6a82f4d7c77854158b7a16e452153ada29212148a150c18d66490215dd3b700ba4ed406982ba9e133c2417b82df1dd93c2686082e51e114d9676c8f8105ca41228c3c1e303810de61bc91869f6f0504a0a497991f225e24cdc2031f6d26661b98998851f0a3c4cd4fa7855e3e9a06bc08701ad21d62c988748acb1c3c2b24c918e16324280cd3ad20311ef601b87bc9c73225c71c4fa18c664d922bbc5fb0aed231e1d288c68d5718cc7d041838d56060aa09c4e3092615ac20a801d0ada11ba920c2212481245e17e89168bc7173c2f146df8c7a1b7a201c4350805244614b891098cf08046334f1d84363c72a05cec91ee20bf483053f996962d3431d8b40a7eb3dd484082971cc141067518edb052e38521d5cecd1eea0b94820432d87562bcc1968b4ea7e3026404e91c4a79b420c7ba82fd1d9921860068860a74f3d4c5af4d2f86364e9c69753c3a7860cc41978a60a78728dc1998b4aa3a70a7ca338282938f50cc4e3514188f2474c8a046358c6a4d6c8bc4f97a74e3e5a577caef064650aa582d3a512be2c145a588ab13bd4e965d28331168d29a6534949b14714e7e1c48282a73b2d2c31e8b4ca72729748da8a368303060407b4ad195a22d1a52ac98b14aa0df451a4a6386ee298a9c8ca25144246d450bca43142e289c1a18a44a1df289487749b5936a0dd41b48b14936b270c1af89b4a3ef4e545b24aeb83f2512c8fb8661143d28865108a7314e20d0c5174ad186ee0dd44f84acd95d62b34574834315a14e369ca92a0963750c400a94248b4f169c58d526d8a1a2d3292cc09d0505473e92c91cf24da22c2287c5410a1d4d5608c92f28a1f2054286850f13c147768ee8ab08fc72a341988aa28e471c8c38c8fb527461f8c7a1882b0025)) (q (ReplayFast.packedGroup 6 0x236244cc01908922262749c6ed25152f761d08f02958f1bb490b431386263c2a540c209150126be10b8f18916b09545ee4805808a22d22b7c56f27291f6604b91548bdf523ca4c45078e2e4fca280c7d90a02141a2f6c5ed0bde20124d2c70b237126665638abf0a16269221ec43d0ada48ea32ecb310cba42ea1b3ce251d3211fc749413586fe26641b389ae825b04d40968026a1e7440c8794ff9a2323fe2a14c2b3280d503619b94c0978335d432e814127f90d061a0906896b72f041368b5aa81307fca044b31a85250323b5cb310ed501ae119806aa85350a476e82ed20e550a617782f51d955036827906105f63b229ecd14105994f26a148ba6a71307cc37e842ca29f07949ec4e7f87f2453a466c8cd1cfd4dc6216842b0bfe0fb29a2c2fd1af91afe35f8392a687093c75e50038cca1b5c8014aaf955e4262885d1bb23be442a892cd5f1db20fe476751199d7a0bf47a65113a1423b5c23f90ac887b1f9c0bf843c9f8308ac7784cd1992a15d46684fbd835e068c8f947b58f6a10c2725d119224a0fc48894b099c962c247e085891f793f262c58fc8a6570c341a586fea5cf3ff42175253a4a63b4c84b847d20f14b5e21c8b5ea4d73dfc613907ca4a741e46138f7aa49f0e84166435187260e841a84fff80324fbc1f74d4b9a9639827aed1ff0b4d06061d0818089931c6c7ff43bd89920ef2798d23327d13c4617e8d689b870fc46e1435183ea0d4437f49b99eba0ff64dc83fb07fa38326b6cf111e620ffc6b6524da95e42a289bd1371efd008e01182cea45b03bc21850e9a1d2009a4c1c075086126066cb8309134d255612a8f7a86870d0c4c0494f9c52119416643439306253c1a18954a3631c343414235846a0cf28c7c54d1161088e1118dd91fe946362678102a30b41ec841847720f9452691980750dad450e951847929693566018803b1ab144fe7ba907f04aa36ba89ec0b5017a009a5f5c30917d544ee170903f1edd3b7e76f8262930f0d7c4c3512fa49a44ba89bd1bf20f9442e215842901ba522221ed23b0fce15d421e5109897211b2877c22904c543060f581e50381416611082c2a01f46d459b4deb9ef6426c12a8db493eb24648ca43559efe42a412a8db886170c2c18683551a5607d24e3c9f5138d36867068247201d347612a82491b4126e66f584012291169e68e89b90b4d400e8ef8239204e01842184ffd81b244f27ecc061085d3eee4de8369161d3ee609887da9f6b25cc8c28b669ebb45b489d83ff1c012c7658e8b3483af075c19e46318c624f6498884e728ed3d1e0b293068307060c1664b1d93960d8c58e435583ea0d54a4d4f358d4e522a725cb090b2e16348a44dd3a18208f2514cdd31452392a787c01719a1395e316923a9bb7376c88983ff22493796a688de49c973ee47e04de5a27e11dc8a44dd39fca53b47dd4bf9a2ea450c23d916e966352446f284771bd50dae1b5837706be2cc21b2cb9116820d945914a5b8406296a539ca7320b228fa4f6c17f09ed141e4f8850713d908ee5fc823a99931aa4a784b4f94ca09b451c47d78fae513252dc1c9245a35d23ebc7d722f108ee11d92150d56490252cc11d249d28ae6ca8fe9049e3d72514c48108ea3f8208dc11b05a124264848f351fb20bec7584a21a8aa4b5a50dd3712819285e0db853892d306b472947d584a2095c7f146a19e1e452a0eac4f503a9178e7a3926b1e7211ec78b45c5a5ce525489b83f922910f6651489fe83ab099c8d881d485271df492941d583aa0a4c87783e11ff90a4e87782930252112400c812f03aa02d401381b9034206ec098820329ee3ed4033946d19910a4e9c481d521de112400c8f0f22960e341ae896909fe080ca6092c704ce285c3cd83d9144107566e990ef169e07542e2812f0252080c14981a3071618148c78c9f02a624645ff8d5320be178c8284293969e1c64a7590ef169e07542e2852d1af20994149861513fa4d0c50445c58e3206ec0dc94ea83ab43bc10194c12656112487793c90406492c46d87d529822d3c38c8d7904ca392c1ae838b1cae50042e28a3714b224bc52d8a2b143607f435081d49caf463430a4e4ba1de2d3c38c82651af24f24101924b11b61f5492491fb09fe14b429794e128ee27ca6e9c26723612d3e13391b121de400c6e982031cae51b40a98b4f0722107c9bf4b4f84ce35e41c08e4a960f2d3c1988323160d400e877820329824cac7fecd531ba74d1487794470262332632b87cd1ffa442c87991092006374c2c3803100a63322a23c44921de080c92593c911b61f546bc826528b12d3e5798327169d43be8778a698e323e3a196c32d14d14f660f581f326214d1659a833116d14cae1338a24a1df099c93c8a25265649e413393891cae1114877532ba4f2099c57e82672712291a93cd3a3108d49a6497843714b93e7e3598015002e3e7a287c50f27b22e9a1ecc54d07b124b649689fea387024421851b1a74649e28c7cfb51bad463620c861292d3080c9258f0f0385255e4b4833112ad460682f90511ee2224472e511f9162295a87fd25f272143e610594c0961702640134af795ee0c8c1988b0aa1d334b40354ffba31e211a7b2ca25193d2aa6558893d15522a3c09c8aa69e3f2cd45af896316d204e45b04f0f817a02d477fcd2d247d257e4af8b4a9c7f38fc5f04ef5801e) (q (ReplayFast.packedGroup 6 0x212e06388f9132204cc09580cf041204044c8816509ae1354265884b02ca09a24c8c4d709aa132c4c88bd524c25044425c44908664894512884a97ab21b44c8c269033a135426580c704120c8439b899095930dcc4f14991848611cc07082630ace506498c8fbf06e6418c6d6923120c90dce1b98ee08e6f098c15dc56726ed031e15d816309ae135406384cb06ba112439b922513211cde063826885771cdc0638a0d016602e415d888a956742347b3888e8577021c506829b0576031c1ae84490996135426b8f67132129669eb94830ae615e43d64991a9962642445c19d24c23e2c2bc8fc511e24af4a664737941a0e3c1d0873701da391c39b8087141a03b4041807f018e3fb426b8a251102222a39bc0c724c2504421980c709ae132c26a835d089209a49128990818f0594063407780ee00c439b4a4394b248b2063c16d10da472c0638a0d033a028c426815901ee507c14d84d52466090c142832108e63b7c52183932142062442b856f226d290e5068263042e0674051884d02b203dc19d84cb15661b2436186510c92490478d8a429567283414d92331dbe0674051884d02b203dca0f824308e6038489740c781aa2834051819d0412031c0b0815501062a86426925a818f031c50680950126067445b8bd90881031e436838f074208242208fed0312040450680c7001648cc76f8263284a0904989922c941b03545508a0d05492a8622484d72582021c506816319424b143448a1b1dfa438417b8fa291e70c5c18d85ab251d21ee479887a941b2d5450682091542055c1d18f3295432d54506815704122a840f98f3295432d540438a0d09ae32847b28e46882310442c14a0d89aa2832344d15115421a245644a0d89ae401c219912b010e01fc0f681eb06ba32841048449141a29341c7829f1b9a027478a91412786376485c4a0d843223c4a168f6329cd222e1c78a3b02b51b66a3686d905e617123e2cf091f263eca281c57b1f6d073e2b393d0833b06740e780b1016e04c4281820909964a4c2b485711d224f5c07980ed01ea1f120e7c2090a0606745068087010601fc098849d09aa135c671916511e2225444788990606226c0e7888a941b04c4559849d1be906765ea819d01ea03b426593bd0ad215c49eb8cff121d0676104819d0fbb035407f419d97aa067414f80f1277a15c42b4808300fe0824265815702b633fc9eb807522921ed20cecbd501e24ef42b88569010e020c03f85030996135426b815b19fe4f5ca1f823d0fba3d9c7b18a05140e27ec4c28a09033a283267fc15727da3a725d1c3a311ae45045d14991944a26425eaccff17aa08242818ab3027e04f46ea8571252533fe5ea82090a062acc67f84d528223f0c24e81e9091a13dc2199293244a15a495e922d284e215c8458fde99ff140c1344bd58412140c8e88ab3894a05ba1dfc28b077e0fe4451450382da140a51dc8f11105140e51d8131041235ac281821b222a1274949856d01aa26be9fe89af038a07b4a4d49af834e235c1674503947635ac09884a302b2123494985710a061f2405b81a7024249da281ca3b1ad64a4c2b5856902b2135405d80b1016e04c4251820901de4ff476192330f9212749bd81a70de21bdc9f68cff17aa2acc4d786cf04c6140a6b5ca3b093a44ac90f4a3b82ca28ea666c5891fce163c7f445898b1a16242c38fea974702745d14aeb8ada46b251dca3b02da472a51dca3b048605b4251898110d9287e1218a1f04da2baa51dc4a30996135426b8ca1252615b4077843302da08242248321199a4ba48d08a3b1aab4d541ba8872999b0cdc1318221058646244d34ca182da2d5263ad46727ce474a5bfce83147728ec5adca71147e29bc1d4897b8b7225ea4c8c9911d052d5610480fb81aa03ea4c8c9911477525c8da8a3a948719e4695484b90963f7ca50949704da28ee51d8a4326aa35aa4c8c991149d2bae9aa938a943f2bac50f8b5a95d716fc2dd8b7e90973f7c425899116aa52b2425cfdf1322525c8da93551096290a4c8ca71132228fc53785b915d52d661368b5885173554722828b1aa9311e7068d7305fa36425eacc75199a0b9462349a3810e4ed492182bb118e15cc93e499993462662526c18517a9287e2de8b808a0b2934282898a9097152c6b587fb143e20d442542ff85fe42ca595c17b232642dca694a33a0da42b4171904684f309e414e4a0fa22e42f41748f0086f72caca32436186c20dec5194503940e28242818a0e96a725646d38970938327045a941b5818a06d47294287850e328290bc2df1d8d46e6114933ca233357c9a28dbea07f2d049368b4693cf18eca2b49e39d9640fc7b949bf8032009c88c80be920b493c4824969818a01144b449ad890211d485343af935a26fc4f189e725b60eba260c6750981455654891b5157142fe6cb8398a17711e487550a1a94e0e4a704d09b1ef6094c82b49778a2225da6ffcf7b20d20bdc769486790ce25c26f2d0a108f642b26e6d3f11be52fe66f28bf89b1737347048dff04a6362a704c25704a23f523eac7d51c12094c6c74f999b063e627ffcfff0cba42ec1d0862e9e0f3c1c7d882e5217d2c961b88b24a233400409048b587e222d27ffd37516613ee69f28ffe90ab21549e44fa78a5e3ee2102c0bb04093c660f58fa69e071754a144c79843631e246cc0190892) (ReplayFast.packedGroup 6 0x42a2194c4490d1201dc36d832920b90dce064815701ea301c07c807709b603c40b6820906e6085c5268e9d134614cc42991cd1cd23dfc5d1828920390dce03b80c901ea055c60380f901e205b404384491ece0dcc29988531bb242a21b9c08700ee3a740c48868826b232c8e64121a35e3d8c962856b241103268e58135024248945008121244a04d403b8b5525b210cc06484d909a208247ef8bdb272a4ccc1b992bd2432434c0b743738ae638bc4d88da307fe2c3209ac269024301dc5aa92d901de10cc06484d909a2028c190816506760ce434a884d0882048409a93190cca4e52090c1211b2e19942b7821d134e0dcca0f8f728243521c5a740c982422d5410480c90202079ca0888db008a496a064c121244a01dc5aa92d9019210cc0908209088e503c7ef804502a62f6c92d41218412048495a4635a29a089495141359b2e3742090c16516aa01dc0648321026a111c224868925b210cc26d931902424e5425c9372826b111c03b863501920cf45aa815902ca028c96c884d01ee03bc1908209026a01e431586728c6b2d540b2807701920564223833d01464b6442680f708660c8409a863506123d4c85f413589b6028c96c884d01ee112421990c316fe04d49ca8fed117119ce6e3901e8193032413444c9a0d641b4831856320cd04868aa8a9106ea2682064c33702ca2d5403b820904c608841618121099e159c4ce8673020203246f089d91e320904a1285ab06da1f2c264871b185e1b1448287c88f970e5c80f87ca8ce7111c090c15904122d54131822105860cdc0b28077133a19cc06980c9118e10cc91981211fda04d45568a7d133e22ac54741359592328c09a81890a66214c926467396aa0cdc131807709b60884161815902ca3b7c9c08241284a15cc2ba867306da38bc26288bd141a4c5c45b87c8941b01dc26d84c501ee4d6c521499d80ee4b62487c6c70d8234aa3e5ca9d14f62a34551899d0f962a92480c21700d2009a478ca6f148249c44c948d3958e1bfa450d0ed0e123bea445c1530432043c6eb890117fd1f5611082c32982492c6c347598faa373a39bd49303391b6e9918f0b09b51416197832514f10f66458930487032a7456d8b1f16e61b6c5bb436d8ad222821a9c4f329a507467c88e78833b2ae4a358a90824302748a08353223501e604e83532266526a03bc07902421d6403b808709ae055c26a8079024201fc1048131010602ec4bc835d040a3e9c1b6843301e2067477b9415042e23c487f419d91ae3d940fa4121870201dc03f8079026206740ab83d911f23bdc079935d03a22f6409043d980ee055c1c080ed00f204c40ce81bf1bde4dea1c0c20907021f721c2d33322910e0603b8087070208647b18a3a870301dc26b80f1041201e41b680871dee391c46b8f6486db05b403b41218916048213dc0bb037e4dec46886f10dee1b3a03bc07916aa02c405b81311116082495a807916aa02dc1b688f902b206740518131109a03dc800804d01de4ff426a84490866135c13d8321017611cc070838107b23efc50f913f00ee36ea1c0c07916aa02dc1b688f902b206740518131109a03dc800838100d24e521c0c27b10da01e45aa8159033a028c098884d01ee05e407793fd1dd20db405d847301c2365c61b8381070a471c36a427b80f20db447c80d711a62d5476f890f00f20db447c80d71dbe0564190819d16aa04c426a80bb016210cc07793fd04f6407c9bb8a9e86db01e40ac819d16aa028c098884d0412069c79940c7810e27fc447898b149e28d474e85051ddd01e6506807901ea03b4043808300fe031c0a0820907465084265816d0f6e0db410b802722824de4479436d810e0c04104934f1ece0c0c78a407986da01e439b9225148d1cde03c84d706da06749e18d5280f3059403c42bba0c601dc6d6407980f2031c26b836d033a0824a6084cb09aa4ad4224843305760c845238d9706121cda5eec32106ba3a0c6cb83091bb24d9215dc43306420a145ee8fbf0576365c9c9844901c235547fa8dbb26ce3e025eec32106ba4e4c6cb884b8ace4e521c2c6ed0de632ac97d4079818e05041d18a0d041201e4099925a80f328341b680c70412050426a94c106720c8426583a328420674224938110960c242b3939516fe10cc064931700f222dc1c289e296ff1cdc974484b9b2e291c6cb8449272a51f41f6933d086615cc5bf8e2f2042280239bca1f26c90db60638141041228341d19421066e546442c8df3045e097a063ca0d0e6e03d40768087010601fc06388f901460674104884b06da02cc5ee8df31a5a132c26b8d1115fa2c748274d11909a07d452c8a2521cd0db60638a0d0e6e212c04380f501da020c03f88f9033a132c26b815b19fe423457e836d209d33fe07a92992905212e0b68737941a212c05c80b3018e23e40ce847301c2135c39b8f8b0942129c6f9804d1a2228946a98cfe9a231cdc1344cff99fe1b54a2a4cff9b92435c872859500ed1cde43682090e6e4ad261bcdad1fe2014c8318dad186e41ba39bca0d109603bc39b819d02ca02cc06388f9017234b40518209053a21340fa8cff1ad6515468886510c9238e478d94371dbe48b26b5c243050a11cc9d64cff86a64f6239bc73710d9338e378931a97ab3b641ff8d5e8e6f06740b284cb018e1cda1c2c36d24720e124c8c41d2729)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e1608aac818f164c41090388173084c7918255049e3a8451540b3824202cc05c81f101aa079c0b18fef158102e605980b909a2031c064d33326f1031e05c84d909a202cc09080c908920e1403f8083018e03b47238a59019e532c35694ab1ecd033e05981211c1202e426c80c906a5031e1c281570166082407d40b98166031c10480b901a6225c08080d102ae4cdc79491ba8173112406480b30242031c03b820902b602e496c838500fe055c0768e47019e133c52c822311e6086c1d74223a76a423411140cf870a055c09080b3060601dc26d80cf1ecd0c0e03b815b25b2031c05c8449019202cc0908209070a01fc0ab816301da07d41cc84cf14b20c0c1968a2521ce223c4f98e9d28ed0c0e104830111e60c0c1d7d14101a10e660648449299601dc090838502ae02cc26d80cf0db613c21c2c0b32395056ea1c80b300ee082426d814301f7401c79940d580ee0c1498a9260816704840648433075e1364059824d06a502ce1d780b301e2055c26880d5112e3a741c240d5875e13640598157041201dc98a80f101ea058c041807f09a2048406480c7285a056c74e853310a6035434880fb0732374c7b3439988660e6434880fb1f3e43da07dcf911cf2394206ad05b215a0bd476b40b3875e136409080c900ee082407d92d9016610cc1258bdb073102ce1d784d901aa03240908433018e082407d80b3017201dc96c89ef24c23e2c2bc821711f24af47b3835d272a4bd21d7c447075e03c42f781410746048406480770412136c36d91cd042e3a7409a8ba3117117be22380c9075e01fc063815701e2112431a823900ee03d409085ef285a1aac74e8dd9196d1aae2998853144a3f5a31ac3a5112e48cc99e8e9d00ea400a2f7c43309e3032403b8a251d090ebe0909225088e0324523807702420824a0791b701aa03ec5ed89ee865b40c4196905c873328d44c5837525e90d4e65d898d06ea28da192c32f064a2bca0a2ca5525e90486104816d256a048434a833909b213440ac816502da032403b820901f6035405192d90bde0514104884d03e9051634a869703da05140c093950dea180c52386d1263a51546cd414583da10cc34a86970d1e0c841eb8567083a13c47e38f530d5605141cc83af14660d4c0cb8d9a8bdf028c42680f709db507c4d343539db24d0c6af41818d2e1a3c2188fc7013e0d4a0a2c4ed0a6504860b68209256a111c0908433019201dc2248165064205140c08f8105ee3b62090cca1024233cc064844900ee195c36486c3088e0cf40b280a3109a10cc0b6832109b62f7433b86ff083a15ba2a2c08d26190ca69aa8a1f16b1048603b8ca125b2028c0ac812102ca08244268f32847f21cc4c589d10b76273a0a2c14520dd060650f8d5525d105168188a1f25d223c49aa87ff16b504860f5820903da03fc8a080c9018e048410d816d041240346ea8077028a136c0a583e924660c24138894e828b086c0b68209201a37540ac84cf26663964a1a412183d608240f680ff2282086c0b680c9018e01dc89593171baa111c26d814b061231ac64a40ff82ca269a07cd00f16e1032606a80c7010e4b0405c80b300ee0824064833b1f8a099c41f905913dd03260439283088e031c04392c1250609a40ac807725b2028c0b2884d01ee098c10b833708920c8421980b90486082407080c91baa108c0c09141023a14cc42980f90c720db41209233053603fc58e8f0681ff376c4da89b70e22150c3fd8835165216e434240f991621f2414d8f31225d03260439283258209a403b92d904c610cc03483212719031e06a80f9041203fc09084d1019205b4043899d018e15e410b93d71565031e064816301f2082407f80a3024226744268e4702e2055ca1084d909a205b4041807f02b63c540a289a31ece031c67f908c824303240b68087089204843448a1b20b9083610b823e82430324043812101da43342248dd88243048407c820d014603240b18157010608241948aa086e73b2c835847d20c50ca609080f9133a0832090c0c9010e03e40ab816d00ee136c0678121065108fe7b38882819f021c0418209042e08fc06980cf0c9e4ed4a1d88f2847f021c9db821700fe3a742a2823f0cca15d42d583730989151604393b7042e01dc10491cd026a4504540910e82431124064808702da3d9c03b86db01f204846578c9f15fa17bc21a8a2282430354064808702da3d9c07c8157041203fc72380a302e2031c090889906062254446889b06561ffa090c0c91c8e05c40ab8449010e05b47b380f9041203fc05180c7284201dc36d8163010601fc0ad8f15023a502c9df812126e627cc9aa887324e617ba090ca4902410dce03b82091d3a318a090c32d0ce6287c82e40f9819203c4219816302ae05b4043808300fe01dc104837309a2136407c8121042e4edc0ad8e9d0e6e4c5431a431393fa280c5048a0513f6281c1008544824303c47b3888313fa280c4c28a0902b649d207cc0c906e603d40ab8c0701f2048410b8a4d13460c4c1c7828c824301dc064808301ea055c60380f902420dcc0b68f6710fe055c07c84d909a203c42198163010e01dc1048a4d1d3a19cc31ac53310a618d2339ca651472455c5164373819203d4a1c80c902da021c1b98673276e0ca2339c0c90892021c1b9868902ae05b419480f100ee085c74e853310a6) (ReplayFast.packedGroup 6 0x48843d083af233e1ef48fc94c1281a093c19081211b2e4e5451a876b14a11f2e25f93108a4b03bc9558447042a1c6c29686d51d3e0e341c585ed18163d044d340efa556111c38d852d0f9633cc96c8047071a3a7c92b86cf098e149406188290dee03bc49291c28faf135496c47cb842a14b40e493a90da91ef610a92ab0aae14b41c685ce8f4315cc2b5930f19a9173e76185ce8ed71c4c4f287930f1e20d43c3868315462c845be92b315b91aae2ab803f01ea3a22310c03f01ea48f22f6c2150a5a37ba2e7d20903850cb619683c8849f1b5c9e8860313a6159a10ad1b7049e085438d807523f64ecc1c5922a8787126c92286a30d9d085610a83c3099e303a1e1c24f0e3614b48cf83c303721f621e1d19f049e4aac2ab871b0a5a0f0c0e38ce325f605eca6943c3824614b42a086b51f7e3d8c0c685cf0bda50ac1e186aa8bdf1e841e445ed9ec6398484090171eea3424045803519090f0e7b184751efa399c80d90a5078621d22e7c18d20fa42ac80e85ef26c10f0e97c88c8842b4bf426a8123255610cc38d852d0a821ad436a8e9f0d9e06e434d86f70d4e1a8c4a99245042a0ec68c289ad1bc908560c6876b0a3a1fac3f787f10f46206441682150762420c8408841202d0ec68088cdf216508563e78e6f180a398472d8c091cce393c73685950762085431093c10b9e23ec1e186430cc217b42dc89a48ed7063483e90ab203a1ef49b047379ffa375a127d2ab049e1dac8db80b50342011426c8165071a50042ab871b0a5a308c67186d50da64bec253849b06da189c3548d751a5e058c39b91831c651cde1328d79144a1cda3b5c3e1049d1cde97f853284cf4e5478f424f82ca136413384d5034606e495591b70aae01340978163099e04a439b8567049e2aa41df8f1e8e6f07541328d791bb243345004267a8021c6c29686d50da64bec1818ce3094e126c35486a512a646dc026815304ce4afc4b4828d23da2a3c542835f0a651c8e04683528dfb00d49f082868de300d40178d488d5b0d3c78186fe8d5752dc1e445ef8bde232234cc69526d118d664185efa5f234222c0c28d0332267a185c30b023515c62b685691e1e32522b1d1eb27424d42299d0db21ba437c2b190d689f71b541a794dc8037013400d42c382a2461a10bc08500ba08841618217058e009c7fe81851c8d13c611082c3042e51ca25ecbbd20ad0fde19d8722876725ec66e43af8cae1b0c469439987321c447aa439994de1c2c53843859ec6533c44382cc86af0b34167801d22650d4e01b8da525d90cb670d8e10865341446138f7086071bbc88840e5a34e0392160c449125d005600a800d0113013404442bb8dfe0c34a784287806a087a13dc02f17f9097610c8d2d04b9099e0a9812f0252080c10c825d002a02644cd888a84bb0a0413f891927f9093e02680190766460c5858dd6849b4fa47ec82408497097499e4235801e005c0444223a09236a412a8f6e841b452496e8414841338c46a482551cd508163b5913117f107c68c188fe83cf420c6df83ff2161056e969908082431bfc188941a82032aec2dc8abc81a71c5c0698cc91e2503ce35384fb09f202843eb40f193ba10d44ed40ef93d646b2076c5690ada2f9a06bc0d7080237da06bd15d07ee383205dce0122da0fe48a940b79e221712059d341152d02c64cf8aa70a122aaa043d08907f2428a041c4bd235501fe5ea8ecc80ef163c2c390b0809b01fc0b1807f010e01341d083a301664d1c09480770106092c5aa80bb18aa38ac14388e2810f021c02682c30442099c041c16500ff02cc02681ed00fe4c1c051807725b2213203fc04d00ee020c03f80a3262a213203fc0b3009a07b4908808302da021c1ae81f103e601fc4688ac1049a301c296843329cd01fe059838d009a07b4908808300ee02c43bd8c151a6a136426893d7016601340f692110dfa07cc1d2807700fe035a058c08301660e3402681ed24220d740b68087009a0e8437883a30df62b0412684330a9a1a649c84083809a02cc03b8b55014602dc041804d03e207cc13d80b281074b84426407fa9be14c2026c0b3009a01fc07680f311f2069c723407f84121f74026807f016601dc10480f10106471441281a32611020e026808300ee4c52041c04d016603c405880870106481410c8f630419020e026807f041202cc041897901660e3402680f1010e01dc0ab8e47036e3bdc2b885810cb6453444940d7840a4ac2058c16d009b082495a8b5501de02cc03b82090202035c5aa80ef016602c405b8209009a3e2c92585792605013606b804d16aa03bc05980b1016e01dc0ac869508824ff49bd8ee90cae05e4661815b25f6240445440d796aa03bc05980770412040406b807716aa4b6405980b1016e09a491294cd1f15035e02680b316aa02ec03b92d901de056434a844127fa4dec0bc88f926ba50d409080d7046904869e2901f272a2a6a026c12116aa03bc0598159088201349bd8ee9016602c4077815927fa02ec0bc80b71202059403b92d91b2e03848a68b11186d056e0598179016e02c4480826282432d5405980ef00ee0824a0581019ed22012026c15916aa02cc077844102f24dec47c935d1dd24ff40b280b316aa02ec03b92d91612013403b80e1229a4e5458882ba81f74dac1ab40d5943e0ca497440d38dde1bd436840d19016)) (q (ReplayFast.packedGroup 6 0x10a475d84791fc110a623b84851d650fee84f8f7b05e6415a1c1c383148a0dd44cb42a9a4060aa21f3c20322c90d4e6b983fb1acd0c7618e870d0e1e2ce218ecb810e2a2cf2122c5ff085209146c285730ad216b421681ef0af205b418e81e503d623dc9c4857509b23ed41f3923d046a01041a943e78bfe2234214435385a221ea122c16d006746ec1a98033111617fc21681e503d610a41f385ad11ee4e2413082448c1710dc9dc885e848b16b491e860b007e136c23986151ec609121a9c88b0bfe10b40f7842907ce16b447b85790ae615a40b6831d06a6182c26d85ad08e60a147b38329944a0ca2340cb4917520cac58142459f6a376434091391faa402c1228c2691270a949cf829e911f10e44b5488d8b5a4c82445c5750ad205b426a81630cb2502a1a9c5ad04c100ce2ff85730142501c216400780660f143d3874d06a6001c0934119a7ba138c2bd841b08de3d2c08c48878a9a21fe026844a8a1713547da40c7811a40e448a85cd052e1bf428580c690c716343e187a90eca204c70785bd23a91e2e20081108e53025c00c803f1f7234b4774427b84aa09ea368c05d011104462c68607022224422e1c58d07fe07420c1c2d92099008e8f580231792060a037d4050b8610c4379806e8d6307ac8c993708d5f132c23846ada16239bc8488f851b7e408c394458183921602334caad127a10dc54d465d83d607940e146018392267a2fec6290105170609880c4862f15dc2e08045018505260a4831688f711ec879910688f717f4880847b21d917f6881847721d5175e0dd86d48ba717f4300414f8aee053a2e0c09124cd15de8db8c5d17b2059464e82d9193d10ae02680c4884f183c97592a887df34dc14143e39efe39a414b90aa8743129498a435b8b0608c47fd4359806e38720e0cec324fa0702165cb9117122c8c57f878b170d0ace159829e8517533c335424d81321ab210bc86314b9046e5b58377166903ee0468c84819305f41d0804d00320324094812f0e6d032606484d9009a13d422540c989ae134426c8203009a03ec1ad824d02364dac29880c91299046e02684d902361a5c38e86910515046e26b84d9049a080c07d83ef059614c4358804d09a20d6c5e4857726f205f41d0835902363c2c19c8141298253cc10b8bb486b3013400c856d0c5618bc33484270881046e26b84d9049a080c07d83ef059614c4358804d09a20d6c5e4945d26fa0d7427f811b05a2109c00783cf0c263ed484683e2859705f41c5852925fa07041ac82ca87df093426b84d109b205f41d0820307de14c438b86a926210fbe268817d04060e8490c85750ace3c2c02684d909ae03ec1ad86b10b82046a126c04d0406136426884d701f60d6c0be83a103860714a3d817127420d741c5842b068e09342b392191e163502126c04d1052080c0b884d709a2136400c865d23f20fbc2b985d70ba634d4a60824d11151976a718fb5120652ec0ce442ba74210ac32e8075059519767e786af0dea47e4214442b874248642ff887f134d0d6e0be83a108da4dac1ad817108d648dc3589265255215d490c945c86b711b41d093590a62138c1ad91bb059648640338573280e4dc2165c4291e0610aa07dc04d0032080c1c39255258e02f469693fd09a2135c0be81c509b203ec23683a11ffa0b1c16586d1110e14c43588fc7100e1972443c17d0e2e14a43548359110d1b4637786f5084e1c9c7c886d0911701340ea828b9f6a3b4c82b82f5213d064e14588a307e2064a443d14f08510c2e317830a9107330c598487f9cf230521b0c361226921d62008e72904310dc41048738e1e0cd46294869832e369a426c04d0c6e248241fc335068920b67dd837506be26ca410c70d00e6230a405c0a304d60a8a126c56726f209323ffc04d02be054ca6d47f1890e22ea3eec04d29611f6602e87cb807e0222394c58d04aa33141fc87288f8b163412a83f904f7015413d47bd8cda4a6a39fc73f23b1027e04f8e468f43107c9bd4789837205740a88ddc87070e0c1bb89888ed74b2c47e91ce8d571bfc403930f03951a067da944e8c031a9496645258a4a0f842cd84a3049d17b66f694308a5b18ac5e04525871a0a941c6878925b113ee09490d489a7112c7da8908864b0c9450e424f817a46ba10ac70f0d0107b64b5843717150746029824704f503be47a80ee82e30064007801718164592077c2152556155c38d852d01de070c619817119e63a7c7a289a682e3085429692ab0aae03bc0e1817902fe05ec0f6817103920d743ed8c33088e006438d852509a613340e8846b24ae13ec45894d3039e093c5534525899e135410a852d255603bc0e487db1866111c00c871b0f422aa43de8f62849f1b3c458869b171a2c8c56f932f12d5073e0e786d681df4aac2238019042a155c38d852d01de14942f6824f27660e3461180bd248e071436987d90c4e07ac80086a508620fac1f4806927ae004c4d787c504c63762127c4d52556111c6058215049e1804296871b0da61a8c23787d901de085495585570a5a07140be8601200a13248a18b10849f4aac2238c0b0a4a03bc00c82150716069c0e88cc30d56093c20e84210bfe180c9bd9395028211049438afd2079093e26a85250d861c6c37f84cf2556155c0d387cb0cbe111c00c81d10d560e2c1ae8c0b105218e407782150a5a) (ReplayFast.packedGroup 6 0x15dc362495d8aee48621d1c577074503de2bb80f692ab15dc6eb494f8aee391a4a6c577234525162bb8e80927f15dc90a493d8aee343249ac5772305019e2bb8066926715dc8bf48078aee201a497c57729e124b62bb92f2888315dc22048e38aee2ffa412c5771049232e2bb9476916f15dca10462d8aee18b2313c5770c4d21162bb923c905715dc8e242258aee0892317c5770c5d1fe62bb8de68dff15dc8f946918aee20aa30ec5771b3d043e2bb810e8b7b15dc37f41f58aee07d22dbc5772365160621d946a8a23017c3e545018a022edc2db8bb30a222ec2283c05500490b2631f8edc84f70b641788eed1dc60fc4772410182022a7211dd1251d463b3c76c8d5f11ea09ea07cc577179a0a0a079c71700ee08cc94d85070676059426c84d109ae1dac026816502d60d7407988ed01f210cc4d39449047503e647688ad06420b2407c9487134e22dc45e847f153e08747be42c9809a0b242de858100e6112c6da458192ba51ac4bf42c98896426a079d33106ba0c8497a8b4f08962abc84d80f324ba23e2119c695046509f680f89fd13f627e41af933e846715dc325871700ee013400c84d1046608dc37f8d9f1cf21aa430e8c89266609f44768261059108de02680191f2108ce02680191f2215dc026801900ee1c5c3258645046e13442b3864d09e21bfc73c88cb1e6a1aa4a1f827d046608e4a308577009a09a40b4816302ae1604a1089be846708cc02e92250593407c47142378aee0b3c58b86a9002e1bfc6f6941a80ef0134785801900ee0ce4336929b0c9649ec315823704621fe41ad42378d2201347858077067219b494d864b24f618ac00c84d10ace08dc38b82c900261fe62fd84f08593013400c924111961aa413e8d7f19861604007801d046a3bfc77a407780ee1a441b78339117101de16480770d220ce40b18b3080ef0b2434880c9051e3c2c93d83390cf6134426b9071209e41bc8398dad0ace01dc12b906505ea211476580291cf90b2693d82c91c6a166c2c2869101920a3c78583390cf613442b387f91b0641bc8318f7320ca36b401e88448ff3058c3dececb209e0bc47b946918f7a49ec315804d0ff21a440a08339009a00640648e87072e3e44a7947f987220e3c1698d750d9a1fe23dec3390f7a23fe1cb80c907211fe61018170833b24fc0ce47f785c6413417d8ee31ac20ffc77642e385c20b8c76e47378aee04a409781a50e6d059e2bb8167276109c6138829c833f1fe490087f70f0e23fc0cf492783ee07e448ac04d12b124462bb82031bd1243e7e0901892131c84309490189b22d1a47fd2af25c9180696281990c0123ee2bb85d51cf10f0e36786a7078522ce2bb84b90449221601f87b490e71cac21847b58aee01340b4923c8f174e5c3da42c7858e032419e464f8aee394a31ac20312f1001e0ca800686c7044c459436194b639f21a0c78b25e240e216bd3bd262a15a48fa423f85d60b5c1768ea4841f02040b742078b7e21ca0a6c4d5171903f601a85930c6903ce47d80fd01e6240410740f391f603f407985bd1b2e08fc6da8d7d07ea36c4327856723be19940a693391b7a4dfc14b82071212251211fc40112a903ce11f840107f2421c5d0868909b2135c26880c913fa539c99989fb06260d741b08d47068205fc29480f2847f08fc47d8db51afa10e450582971b7908fe07e892e841f36d47bd825511f603f411f820f1b96249a107cf7b04aa083c1fc908711fe2e844cf888509b213444fe8a0929ce4ccc1b1871327320d744fb802b13f524061fa84011b6235f448085bd1b2e159c6de82970d1225142668909886e2b0a480c92f087223fe4c980a7141523ee73284011a9108fe732909b1ef636d411f868904aa029c49989350b7224b247cc16d28f923de2bb804729b523d62c9858d215d23c6026892e8e5717dc2254443888615b424843b5876a023439545778aee23c2331c663236123ce0408085004d23c661588f1279632fc17e8c5c91e332741728c5c91df162c98f48d1809a252a3aec62909211cce0f5817f0eb91bde2a6849f083a1bdc26d86910c26006a37bc49f0a9a105c25c841d097e1ccc79e841f19e601342258d0d0dee4fac39386cd11a207540b28fef1e8d23460b18fef260d1cce487873291971b043639240919312e468246b98d2a2bea1acc49f0d31022e045835885331c6422540af8532173404686b925f202ba463cf5124a10d4e6b68d931ada10041a948c38892258a45dc0210b8a0bec6b448b9a09e438c7b988ef05e235fc76548b79d4622dc76c40a9814601b421980a88a1b15340df850c916f090c12a82491abe3af4021c0430da122ae6a286d29153005c00780888927504c24991af001a003c78648a3818245dc062480581ea053a3c4c52f0a5251322a9c5530d8e14e2286c6cd0a1909362bb8804818f164c06341f383e609322f6c5770f11086610c85ec913716448ea46fb8b1651020f8c6fb03e1130e0f184c291171c6c44544fb827a13ea44cc2b116350e9606c94de8403080402694088747135c7494237874608da0bac3a502e922561ae913a911b15dc72644c383de130a445c6a7159d217e1c488e88e2b1df422480190e321b3c32485f28b5b012424c928c81af372c50040bb81ae02ea1b3c3670b5a3b7423c8e968b5b11dc2428e228af311dc6b74429a91a))) (q (q (ReplayFast.packedGroup 6 0x9461288bd704ae31ea128c25304a22fda1dfc481090e31221d9c3f127bd0e0620d894e813f027c20443679a7e027e3e0889a80ab14fc02a83f307bd026e04d809e85134dfc4c9406788e600cc02680670292267c1e693d30ada0a243658367086647047da436788e60f341e780670292267c9e9856d001e0a241c582d3006601347ad86cb06971cac309844a8513080c86092810406264c3e44171859a357416741498106019c23980330406267c1e783cd27a651ec0e4800d0ad615b474f81eb02fa0d7420a927d08de0a24216843317c1033e86791e08107080c026812902e1019e23980330a62080c0c6804d133e0f3c1e6873527a64c54a3d8171001a16142b5856d02fa11bc20a927d08520d9c2bc8289019e45bc8af82550df900ce10180ef09aa133c0a4803300ce10cc2a6855501060ecc222834b25b24c5467983cf079a51ec6fa800d0ad607ac0be84150dae281c234873307020efc5534469840600cc26a80670a9a0d2ca3d81eb02fa052496c8df501060f3c00683cd0ad61054503829e869703bc0a4803300ce080c26a84cf0aaa020c1d9834b09b20fae32b940a8697133c26c84d5009a0c840b68657231e4e545c2834a8767232c21089a48107019c2a68033099e136426a80ef040601340bf947b010605b432b87cd0b8a3c7a1a5c96516d9020e26a80ef09b2195c0a4940a80cf020c26a93150066133c26c80ef009a019a041c033099e136426a8203009a020c291817f28f62832165cd57079d020e30a80330292133c26c84d5010633cca5e8de116ce2d7c5b08b6316d24dcc22785b50b7641ec6db85072111020e30a8149099e1354041846d08d611a400780170aea0f3c40e82ff1e4645ec7ad40838066052426c84d501de020c133cde10e6a37c2041cb85214e1cd49d340678cae3c7c3e68f6080c7253c0ea4033899e080c019854d0a9e018c4ae85ff0c2e135410184cf00c625742b483cd09b203bc2ec80330a9e18c40a48f5300ce0c840a640678406133c031895d00661534077854f09aa15a41e684d90bb217fc2d486310ace05244238f530c2e2c1c0a640638066133c291820301de153c26a814909b207a40be81ab0d66017c0b780631dce26dc4bd8c1f061a1f22031c14903d2080c019854f099e03bc291817d0d66017c0b7800b1f1a15340f584d50c62104c19084d909aa053432b8f52806700cc20f84cf0066105c2aa814909b21354077820300c607d44ae8067038a25a409e841d0bb2265c27b86b30696269a031c14903d2080c0198555099e03bc0be817f0d66017c0b7832109aa002c1e788cb09b2111413380330aaa133c077817d02fe1acc1f5841d029207a4101805f02de0c8426a800b079e232c2b384d9009a006403185830ca618bc45892970595018e019841d088a05240f482030aaa133c077817d02fe1acc02f816f0642135400583cf119610cc26c804d0ada1d142d283370cae22c481889f68067133c26a82030066018ca3d83cf079a07ac0bd817f001615ac20a93708067133c26c82030106055c02f93d70ae61ac40fa84250065018e19082030ab21bbc97184cf0292136426a80ef0766019c031817f119610b48c98267983e099a1d9c4cf07da15cc35884d909aa03bc26783ed0bb215d40ac83210406156437592e3029207d4212945b08d2099e458814d89b2135402683b316be223c0a64083840615643758149099e13540b788db249604fc95e8df50ae615d49b8808309f247e20a4c4cf09b213540778203009a00640b18165025e267c32b8a1703d606940d0817d02f6068c0bf90011196099c2b381490ab21bb43e6837b1f2e233427041498ace068c0bf817d034a03bc32b8555082e10744a981490f9a0dec29991272246445c23a8b06942f04bc094804d00323ff44aa4a0d9bc23c7a133c4d509b2267c0b184cf009a099a505c1fd298522ae0268019123209cc4554a078dae1e2a502c03f03522112203c407053d27de32b8de3076527ce0268019010a020448843b396be2d045c78b8d076625aa4f7c04d0032107c02f8910933f04c418248ab9a5a07d2103c1fd040d08c6118822f1a8a04822d7d2fb0b5e22aa4b2cb3712ca515c5ba4733a2261ccc76a84771db91f167ed81951d651d5e6a7875721691e06172904c8eaf0b9c3c045798eae3b742bc8d70820329fc0808abd28962a42144c42906ce0a2414b89ee83f3267c0fc81f71275084e79182130f8a3ab21a7c9d9069d27be762903508f240ca399d11308f212148534245a7ae15cc1228ee7084a253a2bbc5770e6504662bb811885ab15dc16a45fd8aee17f2394c5770e511ffe2bb87fe93d715dc7de47a18aee1e8204fc577013d27662bb8bcc875f15dc1d746ab8aee1aaa310c5770c41034e2bb80d2857715dc15d430b8aee0c2a090c577024106062bb818091a715dc46940798aee01e2041c5770105274e2bb93d8939f15dc99541b58aee06d24dfc57726c526de2bb8b2a936b15dca6d46318aee18c24d9c5771cad26c62bb8a16836315dc0d849538aee254a4d6c5771cf126962bb94d8934715dc6cc49258aee24924d0c5771dd1130e2bb84c2933b15dca4f46b38aee1aca2d2c5770b49265e2bb9220932715dca4d498b8aee534a4c2c577228106de2bb81b692ff15dc9bd497b8aee299a329c5770ca525a62bb93108d8b) (ReplayFast.packedGroup 6 0x4b6492e81ad01ea0b1404792d9091a4974660853d0a7631cc63f8c7719ce1adc40887d318de0e763f6879f031a1462162c2fd198106b60478cc12a0e2fec5e28bf482a346dc04740eb818205440ae88b6813f14fc9dd408f9982027c04780eb1a06121461c8c6905e61ac2075c08f013e330424083bf18ee0bcc0b28ce0811f03ac026809f198206b4018845d058a0e741e48443085a0bcc047442d99821fa40dc82f919ed0f2604f81ad01d600c422e804d058a0e74660851f1a75023e660859507921e8c3f7879d0f5214f429d84430a2a349c67486bb011e33dc64c829b0bd90b1604f81ad01d600c466082c508d210b46608493088632f2249ccb11a760f4420b8d22885b330468a84431a350e766608c77088631fa162ccc11892110c62841ad9982342c04f8d03102233f40ee8c11009a06b43f481b9092506b60d68cc081d7013400c809f03ba33042168c111a16340c5f486b7092e204467e8fb901d606b61628c3881d714f429d818d034206b428c86ff0fd61ea43e7839d19ce03ac6804497885a2fa404f8d0319821214643442d813e330424b8481085a0efa24bc497009a027c66084991a7613ac6248c77007a147e1e88d230fd206e417c8cf489d7027c8fe8cc08933330424c803b08862fec660803b088605b417a8ce88933125c24c84e19842058c5eb44999962330401e844318a220145fd44979982027c0ee8c1b0902117401e8c02892746a463444438b2a110a234c3f300aa475c3f8445d998216540ee8c1d1836110e2f78cee873b025c04a8532813f027c65242c585fa31a204fc39d013e06ee02281ba813f0e746588497013e0b1420b844317a60fcc61e4443996211a42a68cc1090e110c22e83f317f654045f9445d9962105c6608d1b2a02124a162c39d013e11a424b8cb10a9a33042ec82c517de30fc1f984871a1e1174a808d2088bb14fc29d848b09722eba162c4690a7e14ec20483d12a022e543dd84870f562f4c62280550f8d027e658803f01ea0b1422e860502ae06d41428cad013e32f224bccb10a9a14ec5b24493996215346608c3d1a26346c243844307a2343a234c03100762f4a22ec0f508361ca21cec1dd18220e7460081dd183a00ec660848707a2305c658854d0886540460c44438a7a14ec24584e317610f466b28408873b077460181dd198205941798c0c853311cc96c41bb83761ffa0eec1dd198229ac1ce8c8d177e0a6417e8c4085331adc2708cd70532271424c83d10886256a1e8c1631996185c5f8439d83ba33045358299138a122c5df839d19ae0f444f4902b05ce31c21e8c58f08fe11a21cec299138a124c4f48d3f0f861d0414c89c5006a0a5c17e93d509d6310214cc29919ae2f1444e8c8c853300dca8041dd998232f40ee80372a0232cc14c81dd198232f42c784690a760e741e8854f187e125c31643d1806e163c1e487a30fde33bc3ce877308d2348c1e882f905ce33d46679179118a0cfc6698c96873b330465e829903ba00dc2c783c905fa1e8c3f78cef073a0f462a78c76873b00dc2c783c90f461fbc67784690a7618c469141dd83ba32942d68299197a33041e8851f073a30846248cef0fde206417c884105ce3b2c61488c518610e7666085ad194a077428f839d089a117417e85ba88bb0a6465e8cc10a7e14ec35b8cef0fde206417e884118b201d422e888b0ca5147e24c830487a3113427f84ab092616ec17e8c3e83bb32942d68299197a33040ee8d2119ce1f4c3f68cef1a4612ac1cecc3f05fa31ba0eecca50b5a0a6465e8cc10a7e14ec20b86d90d660e740ee8b9509960e720eec4c703b90e7629f93150e6a34cc1ce8bf283bb222c14c8cbd198214fc222844716c225b437381d303ba1b7429f8b9b170e2e5c35b851f0e9234c463b83d120711ace5d680750d661d1464987371082206c6774745898e1cd239bc54d1a611b663d7872d0fde339c67785bb1a620bf42558c448d6714f429d8bc688bb2e4422e8b9a8ca7194c5c546b182ca33622d6c299198232f42d68ca48ca714f429f853b172a11745ce4631891618b62a68b8a8b5b34fc3df87ef19de1cb4673853b0c5a34c42d68c768c5b153424e8b8a8b5b34fc3e18741006a0a5c17e93d5189213ae0c685ac88ff163c14b8c5e853311fc14c8ca488ef106c27589548533330465e80372a02121c6598c2d08ee11fc2a681630c5a013400c87370a9a0a64894462d8942107421081650a7a14ec4aa84e70db22dea23bc477196911fe660864108e611dc6608cbd236e11fc3168c7705fa3122316c58f236e350c2a684931f1a3a3c2b6800f246e12e4316829705fa194a316c53b18f631b45eb83f916c911fe6608473236e18b423f862f85fa31ca1cec39d1a2518b639a8c4488ef11cc660848108ee12143168d01236e3112316ccbd19821adc2c7862f0c6246dc61e8c21082e18b2329cc35187d18c629f853b19f630e425c87e7172a222c5cd462f994a46dc98a8c21189a185c5e9462d987e0a5c61a46178f6216d2283c08d0a7a53ec28345d998a210fe21f8cc08b7731bc63b849318e516d614b8cc48af3094c909454f8a7a14ec271854d173914ce647808f19f91286250862d1366540c25d84e50b79148e68383f917d1141e29e853b29fd138629e853b19be1204a424469815a1ee4817442d82c62fd2129d1d727bd)) (q (ReplayFast.packedGroup 6 0x136c007801d088e00cc06041ad8002023c29e853b035a0d2c0b68bed17e22f5c0a8816517ea2f4c24188bf0f3a1e8c3e787ef03a614545f986b5091e32021a5c001000a0d2c5f18bc304a2336a1a5c34b17ae001404782f105b20bac5e98bdf1c5a2f921a5c34b177e058c1b1c2f118810d2e000834b2a1200041a582f118d90d2e1288004835b023c1a593bf03590d2e002808f27522fa2129c147018509460a380f4821b11f43b0882e81eb03d400c803f1a5a27bc9d84105aa2a1ee420440ad811e14f429f882f0f3a1d9c3e78455021a04146188b1706020c240564037809a053a000c001006e09441f883f317ed09460ee8522806f077401b81ad82c605b40d68c38806f00041f88cb88003000401b8cb2813f10243dc8e12806f07746528cb1000a00dc0a390fb050a027a0a3c0910126253a04fc253006e32c4002805518f6023c247853d0a7e2eec8df875b0e4a1ea41ef83dd2a0a000c2b08483081e051a01bc253006e023c24786290cb21a54672809f17ee1ecc018873b04a2478a129c037011e123c314858b0b420ecc392880d04a6196433d86950b8e09446328d8917c5094e1d98725101a168401b808f091e18a465883d7000a00fc07a805500321bec91186050cf6112c9e780ef1e3607664b080c0828f00140a38d24806f16140ec83b3013e31eca82816d006d0766392879d1c2620048c884e0828f046469c405584861f644764001800a00040238f6b011d0006000808f00aa30e4253814680ab015400094fd0fa21eac6838e0317d205b40d6ccd905e231a202ac00108e6051c02a808f19ae001423c8d030a1a33b417b8c68828f000422683d7000a06ec0a3816519b20b646344147800a0114047853d0a7e14ec663876d1afe39f462593a100662ee2056c66f18490156002808f1ce230e2000c00108ea11f423980ad021a1f443d58054815b30b4002808f008a06ec667821b02263ff41e4406f800a023c638836319190006000879d0e4a1f3ca7e8054800314f429f806f29fa115422980010abe0f1c1f883f317ee058c4078c5080df1f443d5806f00ab0ecca82805517ee0fc404f406f8fa21eac02a81ad17ee06b40b68c7b006f0bc467240059962051c2a6834b18120b1429e853b073a001401b81950a2e1fbc3d19011015a32c420b8d1a806f01bc1298c3c800b01bc0ec8c4d18120b1401b853d0a7e14ec0ca85170fd61fcc3f787250e9a1e8c817855b07ca0014093434b858a0d2c241839d84a634540ec8d38869701bc1298c3d03b23132129c0ad082e32c20ecc2c50b16302401b83f104a60f12056c1d900de3024162853d0a7602b46918c3f032a120c28b87ef0f46404469340ad83b201bc60482c5006e02b41e8839c815b32c40a385571812076405687a90f3a01bc162808f077a312423a8c45189a162c5e783f1069630f21dec1d9058a120c23e8d311a7232c40a3855703b20b14047858b23220fc468a834b883e22ca0ecc45b028d074e23e94fc828f14f429d8b9d03b232c404786f703b2051c658808f03a612542728553088614ec29f834b1729074e1df853b0a7e2e540a39405086207ac1de81d2877f0764658808f09c613a420c8417100e074e29d8ba50a7e2e546258b01011e18e437281d3168e0cac63e434b897616f20ecc1470a76276c0378c09196a0654616414780de14f429d814727b62e720a3ccb1011e051c37b8ca8828f102c29385510a762e2c5b28147077e32e20a3c06f058a0f040478c510c22118c4648d1b07e234f2037c06f08ba0d2c0a38cb108c2076493f843f08870134395443f83d6023c3148491086107661a5853b08ba051c230860f164e10fc5c58123011e18e437081d903a61b745d38443011e01bc314843f069614ec4758115247611740bf846688c3023c0378629087e48ec08a834b0a7623ac22e84e708c214e4233c93d025e3ff2230c06f08ba139c0478cb10d8e1284210895480df10fc22e834b028e048c658808f0a7615445c5846100de1b0427e81eb0dee5014218406f8246051c1a5845d0a7610fc5c584610aa232c404785390dee01ba230cbc90a762c9c04786390dc207640e986dd0ba227b45d384438886276a22ec53d0a762e741a5c08f094e11846588033028e023c2a684cf181e1744091808f0c721b840ec81d30dba14fc6078b870e9e2e6c5e48b250ea9051e22e81471962105c233808f0c72002437386e50dba14fc26784d916c22e5c5cc85b921ea51d20f4c03315f1051e658841b011e051c24d84ef12a9051e65884170832154420583a5028e1314376804d0695051e29d88eb0aa20b141e081e903c6051c3fc91f688bb32c42a68cb1011e12b423b445b8a9a32c2221c3710ea910fe253808e885b34f41ff8bfa86c335fc3158e7d06c20e2c0648656879314b473e43bf98120b1401b83f10af10e766288d3b0a0e349a162c08f19e6329204fd3df013e2fda086c623021a116a14cc53d0a76120c01d859129510776679808e835b0fc41298e8a82a31bdc047c1dd1812023c14c808f1982497496c848d02a218bc660843f23fa2f146604151835a023c65892d9091a49740a88cc10a7a14fc6288c4d188a312430f88110ed230fc20b8c3c835b023c65892d9091a49740a88cc10a7a14ec0d68bd318a2311462480f519ce1adc40887d3073a30fa0d6c08f1962) (q (ReplayFast.packedGroup 6 0x90c0a8925901f207149b58789023a1494142804d01de29a42258fb524a505460268019071a080c08e92551a5a054448882af26510546115808104c5036e06a804d00320e34101811d24aa02f4696815102e6005c06d89a1060640249af833d0d4105ce00c8d2d01be24420a8c0d5009a00641c68203023a4954696925901f24dac0a880271e3a0b1c5128f7102bf3b2417b87bc82a3080c1c6811d009a006492a8d2d01ba07d208ec203009a0064094812f07c202d40d08d2d022b3ff40fa40d5803e1a5400f86450e2e013400c864b0be6006c00f86450e2e013400c864b0be60e340778fb520ae41a41758f7a803f007c08a81bd01aa438a00fc01f022b0354a05401f8daa007c4f581a3009a006408a882a803f007c06a8268823331e4697411581b237e2082c16304d103fe10181c31bea07ac4f9924a81f7021432740d581f60e341c580d501fe4ce206aca6901f603540b2801f009a0cdc0829229040613b40e14105809a29a407d838d07160354077810502ca1a72082d4450cd503fe0268a690229035607d838b01fe45e408281bf071a03540b2801f009a03bc08c8913023a024406f8beb21f6098a08ed1790e660f4c34e411981222cfa082c0fb02b225fa07dc1650ed5035638c82932576184a047c05318c1019e50d80770a0a27f419189f8806b213c4ce401f80ce05948718067011e041435a818d0716035400f871714363dc4830905f1cba00d42cb80fd202648ac82a80fb2379007e06a8067037a3a7c92b81a30716023c082804d01de254c36786a7003e286c95f87050efa134428293310625007e033838b037a3a7c4a9801e81ab019c0de9257034606bc1c5808f020a013400c8f6313aa035438b81f312a90356512814111ae0c6406d899a80cf019c4d34079823a2202033d40b009a1dac03381190dde1c6438b838b00f2054458680ef06422fac476933101a9054615c8e59281501e63b58079036604141c593c51d8615ec4d380df1325047695f8a2480f31dac08c8067020a1b2c7b18203038607ac03c89a68233047408c876b071604141018141069e238c0a8933c823b04747b1806682a30abc0db86ce823b03bc02680670ed606fc08c838b0366047408fc9a70612502a08ec0a306ba23b474f86cf0c261a6c35381730572269ca058ca7057e0c2c065811d1256289c5208a3d02ee284208ec11d14da29bc518929f142904764f2878f0f0e0474517892908764eba08ec1cd23de284a08cc11900ce1dac0828e9f037e269c7b185d5070904663b5838b125e269a033c9a70ed60e2c0829179233e019c08c8105023a135c548411d81de0134082876b06ba0e2c15f9179233e057c0fe81ad0f1e1e1c08f811d2816054443641ad874e4db41978a0882bf24ec4a189391282210c9b641198ed60e2c1ae8105009a286c08c8947127624e41d489a70f1e0afc8bc8787233e47bc4a041198ed60e2c1ae810501de046454a8a8b158a07f438783ad134e1e3c15f91790f0e467c8f78abe80cf3d4c39981bf00cd0466082811913fa502c19e8151934e0c24476411f87162a1c1ae82bf22f247bc8cf8ab6823b1d444fd4119820a286c4708a9a821b53040a0803f036904160868104822b03bc2254105820a0e34149804d01de3ed4834909f02ca0bbc82b410d809a0e3436a8293245104161c6876a815b450c7d492a2813f3d8c5f0408f8372175a037c8511ef635d4a1e403183da2d7a004c6eb0e323f3a002c09101261102000c001000a023c0048031275233ea018c001001200c40378165187901be01880010012345c0d6808f021a344c247806f1a2a320435a82991a3501be0008009011e123c68b81ad07fe31b44ad80050232346c04f8d0e806300040048c6d000a336c0188d15037601ba018c0010012336c636803100df0bc461e4031800200240478031091e336c08a8001001231b400282eb1c5633c2018c0010012345c0d6825718d900260d6806d000a00240568031177e332c6c58bc303ba335c1ff806f020a27140868475188246fc175804d02a6057c142888d11b90416047875d06c501be0188ccb035a077466b8bbf015a2f0c004808f191a127c03789c509721d74236887a80df043462082d900dd00c608f811d02a2041469c8d3303a600c420b8d24806306b423a803100da0f4421641d3811e041408f8d33023a074c0568ce505e2313425381511a7211d45af410583a6054408f811d035a0ffc20b82571a46041469d425784aa0ffc018853d0a7e32cc23a882f0f3a1e9c3e7873b0b6211520e9c151023e04740d68005011e14f429f8c7b18e631dc1ff810d08ea308402284a711aa2db45b783e9082e441208fc11d015a06b4036853f023e31ec63284b910460ffc12b81d2823f06b403680ad023e208c483411f823a02b40d6806d0a7e047c67284b910460ffc0e9c2651495047e047811f091e232208fc115023e0bc416c8c30823b077463480ad19b20bc461c811d02260b64663411d811e077461c84a7015a3364634800505d638ac67640ad858a06b404780ad177e332c0b28c41021a271424784b908da0b9463840ad811e05440b280ad1a7231340e98d33091e232408e834b883e11020e9c483035a00c40e9872d0f46203c69e40ad811e05940a88695035a0d2c659810d189211d4056434b800a023c24784b91192) (ReplayFast.packedGroup 6 0x1ae31582d119120e2436691eb0eda01e403286c306ba004c0358095088a155c4c28421299e02b440381f90201025603586cd0d924b22035cc89068e0e248f5876d00f20194364835d00d638fc8e0828a80d71b341ae843300d501e6315807905a6003c7b540798c56025400783890b36004c03c8e3725c102561c4862b05a201dc31580838b3601e6251865880cb004c0328389018901963158013288500d6920823c803f51bc7c14013803e080c009852f0262192437480350d863be44c98172806b080c009852f02621ba400984cb01aa00d4999943e806b004c098820301aa007c01a93c501b6238a01ac0130a5e007c3288715009a03bc22580130a5e007c32887150c9a080c03280d5009a03bc01a8f63203e240c0d386c92662267447640358d1219ac84d4013822a035400f804d002600d497e8c0b198500d608a80fd0406035400f804d012a00d49878ec30d5205f41c581c50d8e302c58b88d7021a3c0c18685bc806b007c31580d50e2e192c03b80c9043224ba009c11501aa007c026801926d6020c0098ec30ae615ac2ea861d261d004e07e8173010600d43488719022a03f41018065003e013400c86c3034e04742fc85f5133a004c0eb8847144a40f201ac083022a03f4101806501aa007c0b986c90d86069c03c8035207901e6190806701e601e201ac15502b200d2041c0fd02e6007c9b5811501aa020c0d78ec281071be43798115003e013400c80830292166c94885dd0395052608a81bf003e18940a480fd0406035402680ad098606a40b74083822a069c0df801f0c4a052407e820300ca03540aa81f1067a1964861859b015a020c6824149a6d6045407e820300ca035400f804d01de05240aa833d028205cc36486c3034e00d418893a311da280ca648672806b00d40eb41558d1a08ca0a4c0fd00ca0524192903c8293052408a80fd0406019495f91cd29821bb437c85771109052606a936b022a03f41018065003e13ec0a4903d064a01dc95f94c124be19d498786f9007e4ab476189f48293007c34a80d526d62c4408a80a301fa080c032801f009a03bc19e81410292032c0f5815503e21bb437c861311da53244988a3907324ada0aac1eb06da075c4df82b5023a278a0a4c97f02e5045607e820300ca035400f863901de036c08a93fd03ea05fc0bc914702aa330c0b9835d023a0adc7b18067207a05245438ab715222ae48f8878f0f0e4d2453f8339063e2af463391991569052600f80fd01b6080c08a81f502f24ff466180d502e61b340bf9147029202b20aac01f01fa036c101811527fa18944c98173003e1b3407e80db040604549fe80d502aa3d8c2e781af91f64c3a0aac01f0406189407e80db022a4ff44c9806501aa1bb437c861300ce40f49b2868d0d1104560f590c10d9a070a07ec20300ca035400f8129025e054c07e86cd0d8e1b040d281b1278e4b1448c899d11da280207ec0d502a604bc0948203003e03bc0c681af06c24dac0da81150606462c0e3817f02f603f49c18f9d0ae613c498740fda58a1ad40aa8a8920e23dcc72f80fd202904560268019022906d609781530252080c026801925f604560d18114835f054c0dc92fb034206e409781290406019406a801f009a006445b824d1bf2246449a81af25fa03249878160835f4f14661831f11da09f20d6c04d062d06a601f864e82ab3dfc83682df208d054692492471df227ca090d04b1f060b9476d40018002077a08ec6c90d8616f207dcf630372407a06dd1870d9a37d2035c0ad2609019607d80db066e01ac08e81a701aa080c026860300ca054413140fb840601ac08e81a7003e035406d86c90c4e1b0c2de815503ea013407d8263126a037c09040fb840603ea0aac33b066e05540a186790b56098a0cec19d254a3dd20cec03d00723b3206dc0db00d50476035804d003204740d0819d035220ac13441a9834204a410180910ff209a20cec165023b080c08e81c502f2007c0be8cc302e501ae08e820301aa007c0bb80ff03920cec1c5806b261e06742e78f6280d704740bb80ff02da080c0e181eb003e072436186c906760cdc6fa804d0032192426584a300960f9c0d48d2b0b4a01ac1d141a98c92194400c8f1a833b04740bb80ff02da007c0ce93d3009506760bb811d01aa0724101801f01fe0cec0e186c30d920cdc190804d003203bc0ce83af1a561aac25f859b1c7619ac2b78a9e833b013408e817701aa0724101801f27b6070c0bc914706ba03bc2fb819d25c202b20bbc1650209058610189d904b90476101804d003214bc0bb8129034a0474134882501b21fe208ec177034a04bc00f8129023a1b3436386c104060cdc161816103ea24644a6826282ef047400f86cd0406461c860938513e6503458b817393c6225490b8ea2823b14bc00f804d01aa302c0d4949d0d821b1c366820301b60cdc19d930f162e4dac0e0811d02a302140aa864e823b098c919894c81b7036c01f826881b7013406a80c3028e09a206ac38d054a0e3414e80bd01aa007c06d85d5023a14bc987411d871a09e42bd80d5003e4c3c101838d023a07140bc804d003249546968ef912224bec71d80d50a4a0a1400f80ef08e6330c0a8805d00d21a849ca83211f6a4a820a8c8ed1f6e05440eb832882a327cc13140db809a00641c68203023a495405e8d2d01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c2d99160815739047f08eb31fa23ebc20b80af1f9501c667980ab1f0a127405580f7094a3ad403882fb1f6101c624e80ab00ae3f4c03892930ad24af407040f780e202ac9498569257a129402b810b082e109407b897f009a1e7a085c0ab00ae3dec03892930ad24af4070848d00e202ac7be92930b0a1294239805707ae042c75782fb1f5503de75882fb1f5902ae6798057094a01c49498569257a50f405580e181ee1e8407040f7a57a1e8407b93e509960fb2070c1e1009a23da055ccf3094a02ac17e82f91d9502ae76e82f720e5023617e82f91e0901c6252805719e61a7407084a522fa1274246847300ae33cc20b821103f608cc76e8109032a033c4f69095011a137c0d7883711ce2d8c14b873d076a365403880aa846711cc1eb858f02163de417e8ed083f70f5c6ef81fb1c7a042c72441fb9cde377c1eb810b05fa08f2085c6b70c3e173426f8d630f7e1ea4404872d0fde204c321845908a6145428d85e10cc2042c0fd84b6842345f411983b7049a33347f18eb51b1e3f947e681090c3e17340468d3f0f7e1cb422b84b30ace3d5c108932c849b0934705916322ea34fc8e485b4849b093481c82fd05ce090c6ce8759240e3baa126c75b0f5234fc17e8f2681c31274252848d19e6038479b917105fa3f6a070ccf3091a129402b80e101c6105c7e5916105fa3c92071cf2d1fa20bf48b340e199e6015c24684a501c605540708fd11bf6095406340e199e611cc24684a5093a038c0aa808d0b9a16248be824d1fc21f1435b840d0f861efc3d487410fde204c055851d01c2150422586050bc1093606382551b6d08f671084171c3d08ce7128e9905fa390a02bc057009a086e9b78fb480af135402b4111809a259a071c21b1fb9015e67992d9079a0f3c39a8305262a15a400583ed097208cc07180570221038e7208d8d1fba038c30388c316cd044611e824d1aa240e49788110849b0d0474b82fd1c4508f674a8e0500070a5c0014057a146095402b42338e6a4c541e7800b079a15a41f684b90466003c2b6830525b233cc85184011aa2245c6b742339b1a10047ee421b9e720bf48b9418385e6060a10cc82d20d9083602388a283f33b7c13441f393b227d20f8c7e527ed077e2c982970df907760ee93bf20c1077676482fd1ee1074e10690028007038c2c9828723d21d8c001873e839742cc33e90ae8277153439340f18d821b1c2de40cf839a00ac067898d01e2275c3308449124226f410389ca819f072c4de813b13b6033c42689dc819f26f40e5802b01e2275c330813b13b6080463e826d086618e46d384ff21a2033c4f0413b805626f438781cb01e2275c330804d124207f41cf87930f2e1f7c41a8747039a272c343813b00da074c4d592c3088a0f5c1fa93790a9226a20e9c4d5027603c419b87b7010a072c4e583cf0add04ee01580f1137a07344e581cb0e1e013449081fd073e1e4c3ef820b03a626ac19b940d09aa04ec182856728d9074e07889d713964b0c30c844507ae113426a8266839b072c4de802b0e1e013449081fd073e1e4c41a80f113ae277448589ca839726f4198802a827743e418281d481e326f40e5802b1396133c4ed89bd068a23840788449124100ae0e989dd039a277c4378871009a24840ee8243027601dc78583db137a0a1411089a90be20334472835d105a00ac746413b937a26ac0ee8243039a074c4ee804d124210ec0ff854113be21bc43884d113ae04ec33389cb08964e6c2c084b706ba20b41eb93791352227c01541dd937a263419781d313ba073442689bc83a717dc9d589de839b277c26c89da8397134419889de838f415c1788ed281cb03949ff411586f6132202dd3e500b604520e0c5a31975052e034805f029506f602c843083770e4ca33839681d7011407541b585e2417a0d8c02f28f1012e05e804a835f20dc39e93d483533b6c0c9d0b305fa3e0a0aace231c820bf474b4149924225dc4b8411795de252c21b8af6822b01644bf410d85e252e2080c28501fb112403c40d5850a220474d89d480f300fc129406b89f6009a032c06513120da4513406586ea261a031c04d00d6019403186c30d9218ac6e3838902020b4c06a8985021a253c00b801d00f2086c14f8893286215cc2b5811d0d5619dc18a80fd04be35e440e8a46821b18ac1c482d3003a1fd418a829f114e047206ac6c30d9218ac6e3806b00ca018c1c4810105a6045c36685e922f235fc03c821b03ca04342608f2901aa174c056898f11da483452b410d80c60e246bf86c30d9218ac6e380650202236c0f282d3001e2114035806500c60e2431582d3003a1b0c3648dc70202043408e831504c10436a18829e820318ac169801d0576110414f82b3286103f6031838900f201ac36486c309aa1cac225811d05760c540ea40db80ce064c19940d5862a213a04fc955129e012a031c06500260e3c04f806b00ee313c03194cf0ca210cc1ae8aa9099e2f82031c07900d618ac6e386c90d86086c32c84d50e56112c08e8ea7139e177418a841b00c5027e009838f00ca1b34364835d068e4b2471f86cd0d924b2430a8fb480d701340354095809a0192035c62b05a2007436685630eda01e436486c3043601ac328864d1e36047404a809f290210542b983a2813f12fc2d2409580d632241a3838900ca0d7421984d5013d) (ReplayFast.packedGroup 6 0x6e414f40f980ce04a4097820301f222ac0d081a3054903e60b081150346004c07d81310406050c69a80f8828703ec10181430af603e20a1c0fb272e04a409880330406013400c8d75034a10f4237814313b2109a0d2c4f710b6451208ac0fb272e05840338131034a02d45768427002615ac2bd9245049e04520d2c2a500cd03e60a980f882c3019c0948131278e2d4207dc16500ce0e1c14e81310192004c32b806702fa05dc09480330406013400c82771bf21fe449a8d7914ee418436d8a2480cf04a4097804d0032054c0338ffd27f9019e0338013072103469a6884680cf05dc0a98203025204bc06881f51232238c009816506de413c07d806681a305fc0d181a5002605940bb813100660dbc0b0806701a2437a0b0c1a30342004c0b28153025204c4097828d02c215ec69a8878856b013415a42bb809a0ae622582b59f6a013a157c2af08810a4601980c4841f07fc410406f886601ba09fc13f041d059e026816683632164148405b809a016a01ec03d03610a2e247828a85332604912429387820cb20c0c1eb03010a4619b835a851707bc2fe428785ba0bd475242819dba413416d875684fb135426c865684f309e479f8f1708ea3ce213cd4bf0906456a133d269148d086e026821a84cb4f5c2b381d48437150410d425f9e76181c79c425d8f5a253a0e0c7190381094e2878814839b3d0c22540e1a36e03820ccc19903920732126c39100260e3a11ec59b0d3108ce0668713298e1e3c901839b04c90846108833112a10846565832715ad027e5a4843912b101167c290b3210639bc45688908023059402082690082489402280490022027c1999180813f01240208045001e354c103809f28e218ac17981e6813f01040249395013e489c92f409f808201246a98a25002301040248045002251f49ca84d1053e0034005933307da107c2b982831506027a008c00f008a0124152801123022864097927b28e218ac0dd857b0ada514a106c99128f9081e7ba8d7d07fe3e020fdc30f055e07d20f9c6f31d0e254c18d41338c52482a095c897026637cc09581f2838f0b946af41bd823e3fe2091d1df204e10ba04acecb1de60bc416d8f8880a3017c0de404f80a2013c7698f7b05e2415c6ff943d1da611cc1198bd1297501467bd816520ae081c83c80490129013e0278ed304a601247bd805120ae02561798f6b213d01460fd804f82463deca1e8f7b009e048c028848f038e166c84e90791bd6093412b82e5190237fc73280952085071e028848f04210146027823d00a2427c25384a308e63dec0e386951bd60832028c6390d3a3dec1798050847b08f47bd943d047a05941fd4257852e309a11ec23d04ae3b4c10384af20f1095e7bd823d0246071a11ec23d212e0594769847d08f241e484c859b17a20d6444a9068847b013c6f5823d1da612bc129c165049b081c83c423d824608cc83c82070d2a0832119c59b0423048c7bd8bbd05ca415c34c9042841b41e47bd8ed31bfe0b9482180631876309c1428ba11e9e51fa027c163009d081e25e816320ae38241e084bd28fa3deca3782d905e60bac821909f20d2044c2538e2b174107ee0b28ed280a3059482b404f82da12f2000c04f00a200020f0c473229a49141d841d9828244720d9c2010afe270a0d7c2d9209506a632b86411db9060e2c990f082ab228438490ba821711ec0c18a2881ef00f46ac4039807600e490e40e199e6502a05dc2a50c0102be17e810d20c101be037931500ae33cc1e78267079a02ec007856d246e11bc30a8973099a222c05780e10c7625f4071c439175103864b58439171902be4be8439175502ae330820680df1854026850a800b00141d080471ed6502c0b680058fae49740268005236e4b64246806f0156492c27b40ab8032011c04b8eff0f3d01be02b80471ed6001402691b704d2489403792930ad647e410b80ab0c2a1cac46d843081573ed4225808c80df011c0098e9f03b101ae0098530800b013496c84a5091a011c00280c3018201bc131925d015600647b58057252615b405781a703660e1c49a8e2900d502be14e8ef909a618543be872b233a260a055c04700660014060406fa5b21354949856d25b2123492e91b70032011c7b58057015601bca77879f27de030406293e5012644140578f8f0dde2582057c44b1f6a37ac057922f148e0b4c9fd40af842e291c6fe8e7f22d101be949856d0ad615a400980af08963ed46f5806f042e3c82037d3a100dd02be0d981a700260d7419080a30efa3e3c30a919d0e021bbc38e843323f21b5c21889bf019623b474182c114c202bc95b8a3e815f46d49cc8a4510ca1b7a055d2930ada49748db80471ed6083477c9247040626bc3e4408d9e5e43f417a916a80af46dc02b807199e606a202bc2d700ae33cc03883cd079e15a400583ed0972038418292d90e6a02ac04680ae81c333cc02b807125b21cd41e68569079e002c1f684b9015e12fc95e800d0ad6161418280e11c823f4420b841f083a3f2c07b84290f8a3f6c06786b7186a2e44142829107160a02070ccf300ae01c439a83cd0ad20f3c00583ed09720c140718cf300ae01c496c8735079a15a41e7800b07da12e4057830522fa105c0aa80e1121903de2a686c51361038614b8d3f08fe2d7c43182fd1e7102be7f0917322ce3a5c70385b5082e)) (q (ReplayFast.packedGroup 6 0x18842fb843300b605f40f592a105ae0dec86c40918892006406d803f1052030c0489001129d036e4ea8a0129ae112427a8669026d035627a80db022e289406a40db81b6098208bc0db24f1040602794a5022d036e0808615050a3d8c9d180db16263c64a6792be81b70a140ab92c502d20adc71d816301aa535c0fa834d072a06dc0bf83e301b6216a06ac44901a904b622494d70bee258471d93a30c2a053c27a80191a3e23cc0968c9b16ae136a096c49f166103fe0b190c10cba13d41c68775281501e607084f529ae112400c803f029e01e40a38031025a07dc30a872b04a21df471d8051224223cc07f865709b604d423281e1160d07de01f94b1011207dc02c8872825b1124018803f014601b409694b102ae02243ec81f702d2016402d84330e561ed49bf817f03d60b5c4768a61042e392c53980e5126d04b630a841b02ae27ca07fc031050a11243958961007e028c239801900a210c43e5802701963be4121845f071a3e3c380926b274a182c43340dba9ae112439584f5003204b406d8431099603fc3db8a2481b7535c224872b01c213d420b84cb02d21c149ed80ff269607ac03a857b08e212c406d87db187508ce5318d0502a907de01f94b1211904de5478ab1107e2ab2024c049026d0736267813916f1046e34f851281cf07f40668233075900c65778321066600c40fb9327250900c60e6811b063a2bbc0a0833308920c84066823d050a4dbc07381fd06f208fc0368085233646943fe8795075a0d7412e82030c9e00c212ed2df139908fe0e6811b063a08f49b780cd06421124577814101ce0de4143833113a1039e18e8b3903fe152c3fe91a501d2039c03682871ced08f69b78b35039a033408d831d15de0ccc19087e32746211c110823d06ba09a40368549053a1d0c13582a8847b07f406694c70f2e1d1ca2880e88237073408d8721250a07de569833115b90736224895682370c8457783330066046c06680330416050430a946108664e8c4848847257e17ac11082ad0efe1d1c074806d02de135473e41718ace0fb42d48846826b132c09a412380ce4f6a08dc1f703fa26ea07ccb65166a046ca3540f1810a0972069c2a122b20ffc7954095812a08fc76482f705c23e1a046c4d9009a112c069833b011a49ec26c804d01e2013c998812311d903c6069833b011a49eca2440d3811a034c0248cf30345034e26b83ce811b023405cc4d70609023605c84d90036135c069808d067205b434b81590ac603c40b88501019203e430683d5059d05c63678fa10da903c619d80b909b2013479083552661023626b931509ae02e4925947b0172134426b846d11b6492ca6080f101a6006c26c804d02e209a40468759266105c626b84d910a503c627c93a10c660b52069c4d7047a18ac9df81d902dd02be0578ec88173073419c80b901a6032426b817081a7136407880b9039a135c92e85390d1e1a5419c80d301e61b14a0f838908820b3416782b3003a15ec44940f181e2003c7c640f18e3a02e40e683390bee241205cc04d0032073418980f1275602e2078c68d0d2612a42cd80f10c4e34d460a85828373165c0dc40b9839a0cec19c804d09a213640b2816d003602e42b3937902450c4e0e6833b0672013437786f50bee0c4c26c816502da3e3400589450e5602e67ad80b926610c4e34a81cc84ef31d414f827723cd073626c804d062618240e643139d1e013400c91b711b60c4c02b842e862717ec2ff855d10650c3e0b48984861b231c765430b8dda12ec4cb42fba0c24154828905f1cba163c39142f98ad650ba147c28f02fa0dba17ac221267a2b82177c00527290b961d48793106a159210dc04d04350b8e056802a85bf065496840ff80ce03fa16eca0f05c6413417d8ee2850303346948a0b05021e3a10ac21518ae310a0aac1551d9100e601c8eaa85af4bec34841838b32060a168c4cf1e3d0b1e02693e4858b003c00e80c1809a0302161c6af12590b0602b93fa85573e4408e428780ce48fa096c0dd0cba0364096422d845a4cf2133c0671cf907b675182551db106a6251862719f105361338449299504fe35a81a88063019c101813f229602144bc402b96be00c401581ed171e2d04198814c83db1364018c02b171a0aac5c5402b88920a1c01884d903da00aa018c28707ee00c2143cb41089225ac5c794d717160cc443e42398a72094c6dc403184720a1c16084490062013c3958e3b00572e445a0867b260a0d941be80c900550b065c58b5f171a0aae21a82aa850f136411cca57171e08e4143804f058211145c542c1889225ac38681ff0a96200c3cc8bcb16810a1e11c94d700631124018423984722e3402692d712d508e65a0804d12d608e401980cf03ee2e3c5c6870b2062295c14388af0be22b7c99e8b5f044201cc3b74239971a2e2c026896b16820a1c31b41eb83d64bba091c23900c2048a148c04d05210afe15f8dc31b890afe1f983ff21950aae43f804e851b483c6dd428794ae0cd45c742338f2e08cc3a393348503480c40582aa849f02744a7421b80ce4ae20dcc5931b01069610d946a826f044c2528067026d068e3ab828105e60a1a0d0cda11455058631f8b688287019c10181c4826333cc445412f80662d1a094cb1916662d7207dc04d0b8103e69bf89d280cf03e407d8066822b00140ea40fb853a) (ReplayFast.packedGroup 6 0x3140e181790cba0e340b680850bf2539419e935f0c36505c66880c300962bec160408586ba0c840198123010a0c2430a843311da4e4a042c1230366019c10180c50cba02146fa817d0f160a7a042c33900ce03146fa91df0109048e0338203018a070c091865d06ba00cc19e886d0e3a1a5426888cb0bee47040c08433034d06ce0be824c834f015c1ec417d80ce080c0be81a70389053e0a7835d051e050a0a7c14f00ce0e44101817d034f03140e1414f82da019c0e4906f1b5a030c1ff800520c500261318f19001104060a78201020206ca068caef1ad20b6c068419f86560b920b5d3e30da102360b5808c833b0b341678017044d046643f9378803b0044778801d0231047612f8f2c820307f408040f7860607c201ec5f1050100e607b803d0071031608e80c3023a001406281a7028f1854190834b0add047606280fd80660aea062c005006a0cdc0b3803501fa06740a380c504c6090c07582c7048250942b485750b3e16ac08e865b0caa11cc33d83ab1f924d920cec03502ce098c16282c7018a023a0a3c0eb134d03f62158fbf02ce00d413180eb033a090c142814705de51f410682071e62159c411821f06220c24259875b0f9e067c08e86f7190203f492684c710ad067e03f81e7206e0ba40529044818b051c919408f84de2faa00fc01f210100d601a816701d610ac142819f011e23d4002819d043e03145e893cd223246846758f94818b067c215808f01d6001401a835d047e13fc21580a311f2105c2a6888714d213d48ff8a61018a29d211fc28517a251bc9e642359abe3af42e18ed8811f059c0758ea3033e00d416282c7000a35f47ba8207011e121c11f408f9eea3e04016882f17a23e141748f6f19a2023c7a6419f806a067c11a823f97a23e1211ac0eb033e3a8c16282c711da0ba46688f6e833f03ac01a8bd102ce446412a91a0818b0c84100879b0a8e29144c4819f144d00d600280eb006a031411a8697058a0e4c74f94dd0d4e268c496823c846b031401a80eb000a059c162835d07260cf45348299064208d438d94cb272508d674f86cf0d4e1a8c16184b1223d031601a80eb000a059c2158147058a0e240628235099e4cec235823d916200aa11ac32104a60d548a683ba8037136427a801b0569006600c82aa81e30064078404d809a1c7a04fc04d013d08c600c90e8842f013493141f7809a0d0a0d9c04d036501be026806e81d7013407541f5803244f20f8c0190b5d078600c823081af013406b41cd80323bfa0dbc04d16a506660268874829301340a4418780324b9a0c2c04d1e3d060e026891c82d301342f241578032233a0a8c04d2571053e026857e828f0134a77413780323c6a09ac0190c3904b600c8d2c817f013405f4127809a252208bc04d12e1044602689748203013449140ff809a247a07ac04d12dd0316026886d01d600d40b3835d09aa0a640a68cba806b01340028167018a4f941908695006a0e2432b9289091e132c26a93a110ae0fb41aa80d323c900d602686950c7203ac00294ef27de4f941ae8321198603d432b8a690d861b24919803511da075c5308a5f0cbe1be4185870b0d0602b441e893114721e64a6340f5809a0e4c53480f481fb00649d0826307261a9c36485d10ca2192492084108033013400c40f982da009a01dc03b024e1d2c3d1886b101e42ba07ac4d50571021619e93a3063d017e02f808500b6054402688a30331036e2b3826080bf017c3e580ba81ab030c04940d1857e431c86283f91b81022e0a0808b050d030e06184cf01a213d459a8031089213545af8b6b16d2258c4f38b6081a3030c484860511b23d2427a844905a1030e30a843309ea027601892a081270aec26c811117062cec04881cd0055024626a82ba8103001482840798f8634fa013c6150866016c042802929ae11243958e3b004e03840678a2121ee058c0ab8169118226d416f40278892006430a94d70e5638ec3be805b010a0204014853708460e9401383811d71016e04280810bee016c71d80910c2a535c20b843309ea00a40679423160a413c26d807909161afa048c02929ae4b5407081630972132c1714079889200643be905b2242215202dd4d70bee0354014844900321edc71d8615083e016c4798079129e024c04e829e80f30e5c4a78187030a266429b821880b70c3c8e64029a9ae00a402d80790bee022c048808502ae27ba048c4490201022e03c8029010a05044f7861480f300a402d808b0102112400c80852002253c07f812d00f1022e02d80d509ea477202dc61500b600a4040844900320214800841f129d016e014808100ce112400c808500b60f9c31a84f503ba400406a818d129e1dec20d856f05f5016ea6b84490e56019c0ee843301fa02d471d80f5261603e2014c02909ea4f0a014d4d70bee112411a84f50406019c048805b258e03840ab80c3071a00a4a588089108a52cc0f5805d086615ec61d80d125420d242be40298122016c22482350186535c43084f50406019c00c8029011624cc3bd940a81170e3414280e1031a18140bf81ab20b6216c239808b00ea417c828877720a9022e0708605011643c47cd8e75204a060c0f8408b81c2181406d90291f4a39ec0c1808a81b71cbc2e584151ca9030e1018067258e0256441809480b7038410194d7089218543e58a050a22))) (q (q (ReplayFast.packedGroup 6 0x42a48db806a8207008c25586092341008e07c860501aa03cc19d833700461854219832100b6033c136892702ca01ac926854d08862e945808e3b0b92512a035ced9032e01ac94e40f3804e09a2078d0511b5646dc0ee40e98282027c0b740e59b7a3e0c4448ff6813f0594010c163099e008439084d901c2032c2b384d501e600ac0c2908d0b8a15343e683c30409008626a802b03d2027c2a68555236e054c26c8163099e082c01980e501e200849a380e907da10741b689b3021503a60b180e88043033c0f48555236e040c01083ed083a1cc49448ffe820707a48db93950aaa0fb420e841f0e6216a41a8402180b60dd401040f182c6133c26a81e902e203a607291b72729039626a84d9099e0612071c98b216e105204fc4d503d246dc26c8163099e013c01580a7013e0db440e8184814f058431f80e30221027e1fe818480b7016c26c80a700b62cd404f8a37169616fc26a81030a420462053c05b09b21354081871b2592029c2228134814f016c26c8b4b09aa00ac081871b259210cc053883b166a027c51b85bf01e22d0c9e1912c814f03c45a18b350cc2029c48a809f146e01cc02d8033019e249c3a987e10f1a1d1c20280e903b612d423a847d01c9040e01580f116862cd45a58661013e28dc2df80a7161e016c01980cf169a4fe4381867f0235029e48a809f146e2cd4039805b0066033c08184d509b200ac5a581250b7e18fc0538685168a20f43b8825b04b208741108a8f10be2d3409f816302ca35e208cc0a71689040e04f805b09b24f0a053c05b0066033c04f80f11686135426c802b16964f0c31f81250a12113c244409f80b6535c48a81191696016c09784d500562d240788b43166a03bc067892702062a3c04f80a70c7e04941bf8c9110761d4c3a3819a820703c402d812f09aa00ac105871b023204dc06f86032372040c2db85210d4e04c446983b0826f03c45a1805b09aa00ac59a811916962b5409b8b49013e18fc46f4137a9ae016a097c05b29ae016c2a08137025e033a09bcb49169a046459a809f273a04645a580f1168616e464888df106220e456a8787103e177c547932524664c04587411989b2016a078c4cf00b503960678927161e20b493740cb81c2075202dc2bb09ea2d1c48a8b35086e2d2c02d8a3700e6083c48d80e50232032c0668af10bee2b5407880cf0012022a078c915086e029c54788491c762c3c3838b4c80b70aec5a38b4b0bee016c1908009019e4a5471d8b4c80b724545a38b35086e016c036804f01c207542fb8e3b0efa4e5441184170ace132c09d903f2499016e48a8b47166a2d2c21b93ff0ffa46943fd878503fe03a406581db019a2b5408c82bd0c362bc4110805b06420c1a02dc61b045608b491a80e100b61b5c9ca85db01e1016e30d822b2192016c1328157099608e208cc915168e2cd421b93ff0ffa46940ff80e9019a2b5408c8b48826b2d24385871112022d2a08cc40307ae0462079c4a701e5034e8468d691a9a1534067819501a503de0aa802a81e729a432b406f8dc60ee2032c06f28f9017e26c80191e261df415d40198d1604dc38b805f00321b4a02fc05f0d2a09a491280130d861aa403288b8807b1c4c01e405f89ea058c11b88070d4a1aa4325868b026a26b434a81370e2e03cc0a5805f01ed052e152829d02d608b457641378c8a192c09b86c1100d051e2cd84a30cb5046e1b8811a827f11cc09f40dd8dd60372075c06701d5050e0f1828a808b079c02241238cca074a07ec22903c1001e241800681bb1bd40f940d980ce0732035c0c520dd008e07e80098c2a012c09184f502da01ac00481ab04060cf446b80df01b2149c2948657037e181420f80c3028e350c2b4856b137e50bc13f88ed14ee1ab2004c04b024605b403583370356110406e85f70c2a184c20d80230011037606c80df01ba0e1c13183ef080d01ae019804b00d6048c02580c3035612740a341298b7e518a091c4f502b2048c094804b1342107c30a412982da050c02584ff0066048c033930700ae3b9c86084130dee10cc061814b067a0c84094830911da528a0a5c06704064a049c28337059a04a20a1c6150406019c86091870af60a24091805700961bdc06181298fee0b7483783ff1b59048e2fb804b00ce048c094930703d615ac6a141298246497402541238096181406a8a6902da019ca6288ba810b4e54061404b80ce05f402581c9028629a40bc80850252053c05e81f529aa030c091805d23be00141bd8020824705f4025814300ce3be4042812900660724534814f017a05e4a6a814b086617dc0fa812300a20dec6cd8cba824705f4025814300ce3be40428129039229a40a780bd02f253540a5817b082e048a0a5c5f702f21de40c3841323be140c8c9412989ea021419e412382da08c2042c04b028605e403381c914d2028c9238ef902fa1814190803301aa0cdc19d89f3029e0b3405e800503ea18547c78443121e10cc3808085025246d409186470fed04a656681f706d640ea091d1b525be04a43fb837706be1fec31c9403165d02162198067028605e4166817f025e21942a18ddb01a61fec09487f7029620d431c8663270e2bd2025c1b3018a0a7c0d98085066e05f403380c50cba37d44f982631132080c0e1804b03f21e2a025c179121e09d4025805703d5021603382030366) (ReplayFast.packedGroup 6 0x221c5498e6f215a06540b68dbf115a33140ef875b212a1c9420b8e03212100a6004940b003a42c43038093080205b46df402786120672012c0090121008e00482ba8043002404f82ba800746dc001802105e605949128d532a2d000e0118003236e0112001c165095e0024912826914be0074012804f28fa000c1464025803a489481c8765004a36bc6dd8891272a105c03c8086804b007491290390ec61e943b280210de200944488e19272a105c03c9092804b007481c875f102e1d8c39c875b0f52129c2c9802520ee17340ef80c70a8a179c0c6907d09ba1ad429a4025a0fe346420b907480470084378801d0b2635247378209043e1d8c3d284af1cc2352c4004021803a0a5c0108a9302ca00d472e82d91cb5008600e829702ca0bcc72e401f8012221a00ec01d1b7a058c011401d80463e0c014905f003e00747fb802105b20124825401f8052417c013806d1af6009401181cb095e3e0c011801f006a06ba00ec06d005209a482f8f83005e35ec85780250046298400e908f0b420bcc47790b3095e420200ec06d005209a40138e6d1af642bc012802300d219948ef866d24660ac400e89ff104e06642b384cd25e900860368d7b004242ba01ad4cf1afd00a60b28022804f01b46bd8025000a008c00f8285035900960129081236e008a012c3ff215d008e8578edb0326008c6bd8f8300e2008c0ad90811db60094a378285024218ac0148035117a0c2460990a5004e30bc23e818d007500d676d802300e24a9c0ad908123221e9c39d80e4805301c401280231b7a533c0108e291fed009e0848107209647ac85240259db6417c1788f8280473e0c76d816d03690086029806d254e42040ad8024802b28ac68e81a0801313d4a6b8015001200541908615086600a200ac02701c200d400a8605004236bc6de8db31a920a541b34021804e03840428023004e032c8ef80470042016c01b843301864a1427a81c100e60cd40884047806a038400a860520aa414472e905f13aa0d9a010c02701c200dc011854d0aae011c26a8021005603dc0b7814314c5011e26c806b144900de01a80232216009c0654035806a03842fb86130c2a1c74a6b8433013a009c9ca84170c2900d62fb93ab26de0024a6b83210053030c080802300b609b452e811700e600d2013c4f500464f0c01b8029019e05b427a94d7004e01040118ec900b6011c5d28b6514ba045c0558b94808f21a40d2403782da00a40138041006e3b2403680f109ea535c01184cb0056120c243805b162a06dc6d38ba50252297201bc4f500464f0a01ac05b00462e945b28a5d022e00d42df870f019a0bd43b74035974a217408b40278046022402c805d0fba22a4529861511da10cca6b8f8f0886014438c8145004e00c60b680e0804f008c00a92d1129e035c03a829e802b008c013803f002a03040138029801200a2013c027006e008c01a800509ea05940188a690186328c1c189c7030616fc0398c46806f0024013403194d213d432b802700460c8435c94c509aa123c02586150866030c0188035194500c61c185a715a20d549d0826d1381009e27a8605006e11cc0188dab01160a1482f802700c2025c82a8f590101009e01b803101160134011802714d2011c0ea84d523be51b491291e480c300dc018808b0182013614380b5017a04b2013c0370062022c2fc8f6d004e00dc01880610bf23db402640618bf2022c53481d500c221248ca829b0b4e413a030c1e503de018409588da811736ac30280fb09963dc4925808b0bf23db499980a120a6011c82888b520b9022e045842a8143036405f4031800a075401880370996212a01bc023006e00140ea91df0109022e011808b040624fc08a40378bf23db410d8a6907d5009e05e80d8804703cc0048027006e4b6406180a114d2008c29c820d1211008e013803725b2030c05080eb018a0c8401140a18166009a01bc027014200dc0758268806f009c01b80a18142001401340a18142030c26580e91ebe03e646082f10add03a601380db016700240b340a1804e00140138a690c2a09a405080c501864e5465184170a9a00247ae40a184d200241348321004e181406280d5004713d4534802302b601fc926820d194624240cb86bd26a605244e4887d13e1021e83b83ff1b65009e013808701d1009e050824b004d021e070805702da030c05980a10046090c67991b701be452436b912509ba03e41fc8e631eee424481c875b0f9e1e0c04384ef088103e626e8cf301424324a0e82431a9235f46df90390eb61f3c3c18db7091a002411c40b3804618140598dbc8143008c30280f9020602846de80570167423c1fc80d4814302cc0618023014203e41218605021604641fc9085132a3dda08ccdb3132a35f2085c057020502ce061810301f2008c6a483f900ae398a050c6150206105c079832101f2535c219860519e63e3ca19871d0e32106c08580a1153202cc31e86ac82170a7c9cb8a83088101d603a9396820703e4074c0e90c2a105c04240e981e60c8407c94d70c2a10cc01180c302b629a4074924d1f1e1c74097826d174e2e9435e86b7033e0cdc58040e9804603e4061815b1a96090c30280e908e6040c1ff82571af9040e1219077132a081a074c0f329ae29a4004853880eb062403a406b841603a2011c0f30012008c07980cf0206)) (q (ReplayFast.packedGroup 6 0x7401d8ec119a63852013c309283e09dc157829e803318ac0a380190105005e029833c802b0d1c1ab400b80620054001804102ca002c12188ed1916481c17b823a801701040b28003002a005c005804b13fd002e00b80411f7e0594005801504e2009c0154017802a002c020803121de47ac0b28fbf006200e4001821f0ec61e94025801705ee3b646af8e191d99005e00183732759002e020801d0b26005400b800b004200ae0018031009600ac17b82351d9900ae00180311b5a07447f840178042000c0158041002a00c43b5804b008a389c00b8c12809700c465182f700fd00ae02080150062012c131800b88e622f418480ed009a00ac08982670016023a026d36900be4432025c0210062000c1218041002a098c7549377237e012c17b8ecc8097000c9d64041802a000c0108031009636ac76482f721ae41bc1ff8f98802b008402080c5002a01045e8862b1b8e018c90f81ba808300541ae803104d24894021814d25ea01fc1788d52802b0054062940a802b4f3400a8031003a00ec88c81ed0099005600193cd2816010400a8ea90612037ca0f8440802b0104018805507fe0194613807505fa0052032c4732212178a02ac031188e0154613801504920bf46ad405588e644246bb4041816e00c6010816d0062012c0af403f85fa1e02018c03102da008402e802100ca00fc02a804100ce03e2020c003008251ba033c7dd01b6133c011406580d6018c0328025804a195a032c62b1b8e076403181bb11fe03241018065080e32240ba887700ce0be202ed03d05b20bc4763405580da03c41788ecc809b224470a404b85d60132020c24311da012c02e816d00b622a40448041065e3b2417b904f2816114481e404b91da05b4121805b0006015414f804b00ee48cc9da404b80960cbc82e404b8486012a023c05b00d20024573804700f2049c0378ad880f301e4572406980f201ec0348ae880f7011c1988ae10c6e049a037c1fd087201ba03cc06909b22b82037c5b90c7a0cc403740759d6e3afc1238d7280e706e410f406f80de0852035c10d015d016602c86b880cf026412740598d92166c30181a8809b0bc47654043801209f2015d1db11fa0c32004c0090a9a010c01592f7009a1c6c36986a528be00ac1528042809b00ac474802b25ee013402180ef00b209cc15282c502a2025202cc02b0e364bec02182a3124a133c0e7404d80561c6c36986a325ee4bec026804300be0024077829d054a45dc16282d303160cf40eb855703f501368c680438056135407788e925ee000c05882188057136426784d5009a03bc4458043064200ac067805b0f220162026c71b008605b4267820b09aa059400480ef018a4f4c02680d3030901369e9841d083e22cc1d7940d0056012413c40438086013492f884700c6495a026c06b04161c6c004809f00e6133c26c84d5009a019c20d809b129e038c27988d31115019e01580670d8604cc056404d86ba10cc74f86030842089407b802b04f2012402688d112be084438980e680d7027c039871b099e082c26c84d500d6492c0b7813d00ea1b0c031896901a208cc0154075813e01cc38d84cf09aa019c01540738e36133c26c84d5262a0c146798057079e04c403588db1d3e003407184308087027c02180730e361b3c35486a3059e068a039c073020a1c6c361924100ea0174115820b0fa901d638d80430d86490412080190d861c6c03a4073808601cc361871b263a490400c80758c06189c9ab85bc80e71c6c36786a51116048c021c14100e60c6c031871b0d9e037418d84d51116513438d86cf0d461a94105816f008606c498a859c80871354021823c80e7495c336867700e633cc26a809f00d622a468293c301ed01ce082866d0cee08bc03992570b3601d418a817109aa061413d8f5e80eb041418a903c80e7495c3368671259d019e3678f3511610026105800880b303d45c98139173d002638d85590a4214ac03380ef09b2133c04f80090e6a015c1658df100e500260158075001201641648b68801326e4004804e80eb00ac06794bd00e604941a940738056035402c8b6316c2113c08e40678e36136426a84cf25924c54122908d0309019603391968007009403c80030056410403a8a9300e612141f1801f00ca038203ac01b0cae01e40019041005601d436683e309064f4c9fa4079850a0a44011406582da019203ac023258a0a14148400380ce000c14292c502d2407a001c285042e058c0018e3102ca2754033828502ee229406b4073a082121c9fa400190021e9c39d8191031e01f4000807a80e30b6c17682f11ee6018c7b740698a82008a032c01d00c2013c03280691f01019600e8061009e0194034c60701a901960328165003a018483f8ed905ee41bc9b291a10c56018c34a8655190230ec2398069050a4e3c7a78b0c80d3309c02282430ae1019600e8061009e03540028607051a02a4735406180ca013a02cc0cf024a00aa004c009014d014e004808c80a3002452f404d80121a02025c0090d1101260048dd8808f002457140459f7e23b48df8daf03a23fca01dc2fd005100de303801c806b1dac0b290e2805f4f348d0940b07fe05b488c402980521daca058035005e05b4456402f803a3e140179082806b05b40f3402f9122031473740298012502c00e8f8521623b74014804f000a) (q (ReplayFast.packedGroup 4 0x159c8f18016804f269c3b58025005e0014015802704c500ae0b680258076502c015807100360092022c059008d000e0018206808751a4023404180063e0201fc00318b500f60018f748077000c751403980063dfa01ac0031ee500c60018d7c8057000c7b84019800638c200bc0031eed005615382828023000c7be400b81aa03fc01e89ba8007008401c8003004200d2001c003002e280400582a501d60062005c0110042005c1ae80510642002c0158043006e4e4a008c01700a20c8402d80c5053e09ac478921b008e180c06f803102ba004405c810f282e0cf2005c00b002a1f22018c057001600c41428cf3042500e6005805c806b002c018802b044609540e34017806209a401080170057002c9b24017802e008400cc00b02e5005e121803104c6005c0018021002a2f4401880391c1e1d8c3d2858d018a002c01083ab00060a4ca3780ad104603e200ac0c50029005e0108cf30016269a00ac00b007e00c417f8edd165a40b417388911c2d002e00580050016006400580e1002a000c00580310042005c8be829900e61d6c3b38301006244648d0866f0379005600a80050015005600a800b0056166c257804d095202ea015c035002b002c0188269004200640628003006209a4121917d00e61d6c3b982630612009c1268015067e) (ReplayFast.packedGroup 3 0x23001200cc0009423006900061cb801b000201240204001804201040128005000600ac01882630036000401e93a901061ae47b582a5053e15ec1c4800d002a0112000c03b005a035401b804f064200742c3803f0486001c051801f007200040628173006a0c2464486bd16d6010c009800a800f00ec00e858700360a1400c82a50ef6001c01c4003800a0094020802b00c200c4001826327520fe42cd82a5002e011435c841d07961b2407e4005804a00ec1218029134e009c015803104c6047c45e8011005e00f40029467059a38a40078aea805f00b43f8879d0f4e1f3c39d80a50966)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30879 : (runProg 6 (evenMask 217) (s30879,get4 s30879 0) p30879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h76 h82 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s30879 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7340 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z5199 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1837,Z6031,Z1837,Z1837⟩,⟨(R u127 Z2850 127),Z6868,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z175 76),Z4188,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u76 Z175 76)⟩,⟨Z1074,Z5350,Z1074,Z1074⟩,⟨Z2153,(R Z6230 u82 82),Z2153,Z2153⟩,⟨Z3093,Z6992,Z3093,Z3093⟩⟩,⟨⟨(R Z404 u88 88),Z4692,Z7674,(R Z404 u88 88)⟩,⟨Z1341,(R (R Z5621 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2349,Z6547,Z2349,Z2349⟩,⟨Z3264,Z7118,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4899,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1518 26),(R Z5784 u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2538 113),(R Z6752 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R (R (R Z7409 u24 24) u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z917,Z5243,Z917,Z917⟩,⟨(R u103 Z2013 103),(R Z6103 u82 82),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2921 49),Z6894,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4262,(R (R Z7553 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5379 u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2175 108),(R (R Z6358 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),(R Z7037 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R Z4759 u38 38) u102 102),Z7717,Z455⟩,⟨Z1394,(R Z5670 u100 100),Z1394,Z1394⟩,⟨Z2377,Z6607,Z2377,Z2377⟩,⟨(R u127 Z3298 127),(R Z7143 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z702,Z5081,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6778,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7234 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z7491 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z969,(R Z5265 u96 96),Z969,Z969⟩,⟨(R (R Z2053 u38 38) u39 39),Z6143,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u26 Z2984 26),(R Z6911 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z295 u102 102),Z4468,(R Z7585 u116 116),(R Z295 u102 102)⟩,⟨(R u26 Z1236 26),Z5411,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2224 108),(R (R Z6399 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R (R Z7068 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4794,Z7758,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1452,Z1452⟩,⟨Z2454,(R Z6710 u118 118),Z2454,Z2454⟩,⟨Z3380,(R Z7168 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z718,(R Z5143 u96 96),Z718,Z718⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨Z2668,Z6808,Z2668,Z2668⟩,⟨Z3668,(R Z7256 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R (R Z7511 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5283 u38 38) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2121,(R Z6182 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R (R Z4593 u38 38) u102 102),(R Z7640 u116 116),Z353⟩,⟨(R u26 Z1294 26),(R (R Z5477 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2318,Z6479,Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z7096,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4858 u96 96),Z7807,(R u76 Z605 76)⟩,⟨Z1502,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2514 49),Z6735,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7190 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5164 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u39 39),Z5982,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2774 u38 38),Z6839,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3722,(R Z7282 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z7376,(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5204,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1892 u38 38) u39 39),(R (R Z6047 u24 24) u88 88),(R (R Z1892 u38 38) u39 39),(R (R Z1892 u38 38) u39 39)⟩,⟨(R Z2882 u24 24),(R Z6878 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z190 u100 100),Z4202,(R (R Z7533 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1082,Z5358,Z1082,Z1082⟩,⟨(R Z2159 u44 44),Z6290,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7007 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4710,(R Z7686 u116 116),(R u1 Z415 1)⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨Z2355,(R Z6562 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z7125 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5062 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,(R (R Z5797 u38 38) u102 102),Z1535,Z1535⟩,⟨(R u49 Z2543 49),(R Z6756 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3591,(R Z7216 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R Z7432 u118 118),Z35⟩,⟨Z948,(R Z5248 u100 100),Z948,Z948⟩,⟨(R (R u103 Z2024 103) u111 111),Z6111,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u113 Z2946 113),(R Z6899 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z4306,(R (R (R Z7561 u24 24) u88 88) u116 116),Z268⟩,⟨(R Z1150 u24 24),(R (R Z5384 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2179,(R (R Z6367 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u127 Z3154 127),(R Z7042 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4772,(R Z7731 u116 116),(R u76 Z486 76)⟩,⟨Z1399,(R (R Z5678 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2384,Z6631,Z2384,Z2384⟩,⟨Z3320,(R Z7150 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z706,(R (R Z5093 u38 38) u102 102),Z706,Z706⟩,⟨(R Z1628 u24 24),(R (R Z5814 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R Z7239 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z974,(R Z5270 u100 100),Z974,Z974⟩,⟨(R u103 Z2066 103),Z6155,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2997,(R Z6916 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R Z299 u102 102),(R (R (R Z4518 u38 38) u96 96) u102 102),Z7596,(R Z299 u102 102)⟩,⟨Z1274,Z5415,Z1274,Z1274⟩,⟨(R u108 Z2271 108),Z6414,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3216,(R (R Z7083 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4804 u38 38) u102 102),(R Z7767 u116 116),(R u79 Z555 79)⟩,⟨Z1479,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1479,Z1479⟩,⟨Z2478,(R (R Z6717 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3399,(R Z7172 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z722,(R Z5147 u96 96),Z722,Z722⟩,⟨(R Z1737 u38 38),Z5939,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2673,Z6818,Z2673,Z2673⟩,⟨Z3691,(R Z7264 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R (R Z7515 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5296,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2130,(R Z6195 u82 82),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4604 u38 38) u102 102),Z7645,(R Z378 u24 24)⟩,⟨(R u26 Z1298 26),Z5504,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2329,(R Z6487 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3247 63),Z7100,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4866 u100 100),(R Z7827 u116 116),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1506 26),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z6739,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R Z7196 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),Z5177,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u103 Z1809 103),Z5991,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2779 u38 38),(R Z6845 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3741,(R (R Z7291 u82 82) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7397 u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5211 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u103 Z1911 103),Z6063,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6884 u82 82),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4218 u38 38) u102 102),(R (R Z7538 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1086,(R Z5366 u96 96),Z1086,Z1086⟩,⟨(R u108 Z2166 108),Z6319,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3109 108),Z7021,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4718,Z7691,(R u65 Z437 65)⟩,⟨Z1376,(R Z5656 u96 96),Z1376,Z1376⟩,⟨Z2364,Z6575,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7130,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,Z5069,Z684,Z684⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5801 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z6761 u82 82) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,(R Z7220 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R Z7472 u118 118),(R u1 Z39 1)⟩,⟨Z952,Z5255,Z952,Z952⟩,⟨(R (R u103 Z2029 103) u111 111),Z6119,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2955 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,Z4364,(R (R (R Z7565 u24 24) u88 88) u116 116),Z275⟩,⟨Z1168,(R (R Z5388 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2187,(R (R Z6375 u24 24) u88 88),Z2187,Z2187⟩,⟨(R u127 Z3166 127),(R Z7046 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4777,Z7735,(R u76 Z498 76)⟩,⟨(R u26 Z1407 26),Z5704,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2395 u102 102),Z6659,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3326,(R Z7155 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z710,(R Z5128 u100 100),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5843,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2653,(R (R Z6797 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3649,(R Z7244 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3978,(R (R Z7502 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z984,(R Z5274 u100 100),Z984,Z984⟩,⟨Z2102,(R Z6163 u118 118),Z2102,Z2102⟩,⟨Z3008,Z6936,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z331 79),(R Z4546 u96 96),Z7617,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z5450,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6438 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3225 u118 118),(R (R Z7087 u24 24) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z594 76),Z4836,(R Z7779 u116 116),(R u76 Z594 76)⟩,⟨Z1483,(R Z5738 u96 96),Z1483,Z1483⟩,⟨(R u108 Z2493 108),Z6725,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,(R Z7176 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z728 15),(R Z5155 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5958,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6826 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,(R Z7272 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4155 u38 38) u102 102),(R (R (R Z7520 u24 24) u88 88) u118 118),Z148⟩,⟨Z1051,Z5308,Z1051,Z1051⟩,⟨Z2135,(R Z6207 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z386,(R (R Z4612 u38 38) u102 102),(R Z7650 u118 118),Z386⟩,⟨(R u26 Z1302 26),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2340,Z6499,Z2340,Z2340⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,(R (R Z4872 u38 38) u102 102),Z7839,Z618⟩,⟨Z1510,(R Z5770 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6744,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3515,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z752 79),Z5189,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,Z6003,Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6850,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3747,(R (R Z7309 u24 24) u88 88),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R (R Z7404 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5237 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u103 Z2006 103),Z6079,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6890,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4242,(R (R Z7548 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1096,(R Z5372 u96 96),Z1096,Z1096⟩,⟨Z2171,(R Z6343 u118 118),Z2171,Z2171⟩,⟨(R Z3119 u116 116),Z7033,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4728,Z7701,(R u65 Z447 65)⟩,⟨Z1389,(R Z5661 u96 96),Z1389,Z1389⟩,⟨Z2371,(R Z6594 u118 118),Z2371,Z2371⟩,⟨(R u127 Z3292 127),Z7136,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,Z5076,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5805 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6767,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,(R Z7227 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7487 u116 116),(R u1 Z43 1)⟩,⟨Z964,(R Z5261 u96 96),Z964,Z964⟩,⟨Z2049,Z6131,Z2049,Z2049⟩,⟨Z2965,(R Z6907 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z285,Z4454,(R Z7575 u116 116),Z285⟩,⟨(R Z1177 u88 88),Z5399,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3195,(R (R Z7051 u82 82) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z524 15),Z4787,(R Z7751 u116 116),(R u15 Z524 15)⟩,⟨(R u76 Z1430 76),(R (R Z5713 u96 96) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2400 u102 102),(R Z6691 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3357,(R Z7160 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z714,Z5137,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R (R Z6802 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3661,(R Z7251 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u100 100),(R (R Z7506 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R (R Z5279 u38 38) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2108,(R Z6175 u82 82),Z2108,Z2108⟩,⟨(R Z3015 u90 90),Z6945,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4578 u100 100),Z7634,(R u103 (R u79 Z341 79) 103)⟩,⟨(R u26 Z1290 26),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6455,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3233 63),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z7791 u116 116),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1497,(R Z5749 u96 96),Z1497,Z1497⟩,⟨(R Z2504 u111 111),(R Z6731 u82 82),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3464,(R (R Z7185 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5160 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1774,Z5970,Z1774,Z1774⟩,⟨(R u113 Z2744 113),Z6832,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3706,(R Z7277 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z164,Z4172,(R (R Z7524 u24 24) u88 88),Z164⟩,⟨Z1058,(R Z5341 u96 96),Z1058,Z1058⟩,⟨Z2143,(R (R Z6222 u82 82) u116 116),Z2143,Z2143⟩,⟨Z3068,(R Z6979 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z397,Z4654,Z7659,Z397⟩,⟨(R u26 Z1306 26),(R Z5606 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2344 u111 111),Z6534,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3257 127),Z7111,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4885,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5776 u100 100),Z1514,Z1514⟩,⟨(R u113 Z2533 113),(R Z6748 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z761 15),Z5195,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1828,(R Z6022 u118 118),Z1828,Z1828⟩,⟨(R u127 Z2841 127),Z6862,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R (R Z7319 u24 24) u88 88),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,Z7342,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5201,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1843 u44 44),(R Z6035 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6870,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R u76 Z178 76),Z4190,(R (R Z7530 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1075,(R Z5353 u100 100),Z1075,Z1075⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R Z6998 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),Z4694,Z7677,(R Z405 u88 88)⟩,⟨Z1343,(R (R Z5622 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7121,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4900,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R Z5786 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2540 113),(R Z6753 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R (R Z7410 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z922,Z5244,Z922,Z922⟩,⟨(R u103 Z2015 103),Z6106,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2932 49),Z6895,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R (R Z4278 u38 38) u102 102),(R (R (R Z7554 u24 24) u88 88) u116 116),Z247⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z5380 u100 100),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u108 Z2176 108),(R (R Z6362 u24 24) u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4764,Z7722,Z459⟩,⟨(R u26 Z1395 26),(R (R Z5673 u38 38) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2378,Z6615,Z2378,Z2378⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩,⟨⟨Z703,Z5083,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5811 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R (R Z7235 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R Z7494 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z970,(R Z5266 u96 96),Z970,Z970⟩,⟨(R (R Z2054 u38 38) u39 39),Z6146,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2986,(R Z6913 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4480 u38 38) u102 102),Z7587,(R Z296 u102 102)⟩,⟨(R u26 Z1239 26),Z5412,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2231,Z6406,Z2231,Z2231⟩,⟨Z3210,(R Z7079 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4795,(R Z7763 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1470,Z1470⟩,⟨(R Z2475 u44 44),Z6713,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3392,Z7169,Z3392,Z3392⟩⟩,⟨⟨Z719,(R Z5144 u96 96),Z719,Z719⟩,⟨(R Z1733 u38 38),Z5879,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2669,Z6809,Z2669,Z2669⟩,⟨Z3670,(R Z7257 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R (R Z7512 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5284 u38 38) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2122,(R Z6186 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R (R Z4596 u38 38) u102 102),(R Z7641 u118 118),Z366⟩,⟨(R u26 Z1295 26),(R (R Z5478 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,(R Z6482 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z7097,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4859 u38 38) u100 100) u102 102),Z7814,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1503,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6736,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7192 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),Z5172,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,Z5983,Z1789,Z1789⟩,⟨(R Z2776 u38 38),Z6841,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3733,(R (R Z7287 u82 82) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7380 u116 116),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5205,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1893 u38 38) u39 39),Z6050,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R Z2883 u24 24),Z6880,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R (R Z7535 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1083,Z5359,Z1083,Z1083⟩,⟨(R u108 Z2163 108),(R (R Z6294 u24 24) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3100 108),Z7008,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4712,(R Z7687 u118 118),(R u1 Z421 1)⟩,⟨Z1370,Z5648,Z1370,Z1370⟩,⟨Z2358,(R Z6563 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7126 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z5063 u100 100),Z669,Z669⟩,⟨Z1536,(R (R Z5798 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R Z6757 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,(R Z7217 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7451 u118 118),(R u1 Z36 1)⟩,⟨Z949,(R (R Z5249 u38 38) u102 102),Z949,Z949⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6114 u24 24) u88 88),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u113 Z2947 113),Z6900,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4308,(R (R (R Z7562 u24 24) u88 88) u118 118),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z5385 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2180,(R (R Z6370 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4773 u96 96),(R Z7732 u118 118),(R u76 Z489 76)⟩,⟨Z1401,(R (R Z5679 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2386,Z6639,Z2386,Z2386⟩,⟨Z3321,Z7151,Z3321,Z3321⟩⟩,⟨⟨Z707,(R (R Z5118 u38 38) u102 102),Z707,Z707⟩,⟨Z1629,(R (R Z5815 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R Z7240 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3880,(R (R (R Z7499 u24 24) u88 88) u118 118),(R Z87 u82 82)⟩,⟨Z978,(R Z5271 u100 100),Z978,Z978⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6158 u116 116),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3002,Z6920,Z3002,Z3002⟩⟩,⟨⟨Z300,(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z7602 u116 116),Z300⟩,⟨Z1280,(R Z5432 u96 96),Z1280,Z1280⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6423,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3219,(R (R Z7084 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),(R Z4827 u96 96),(R Z7773 u116 116),(R u79 Z556 79)⟩,⟨Z1480,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1480,Z1480⟩,⟨(R Z2479 u44 44),Z6719,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3417,(R Z7173 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z723,(R (R (R Z5148 u38 38) u100 100) u102 102),Z723,Z723⟩,⟨Z1758,(R Z5943 u116 116),Z1758,Z1758⟩,⟨Z2700,Z6819,Z2700,Z2700⟩,⟨Z3692,(R Z7266 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z139,Z4126,(R (R Z7516 u24 24) u88 88),Z139⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨Z2131,(R Z6198 u82 82),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4606 u38 38) u102 102),Z7646,(R Z379 u24 24)⟩,⟨(R u26 Z1299 26),Z5505,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2330,Z6494,Z2330,Z2330⟩,⟨(R u127 Z3248 127),Z7103,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4869 u38 38) u102 102),Z7829,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u26 Z1507 26),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z6740,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R (R Z7199 u82 82) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),Z5178,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u103 Z1810 103),Z5994,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2806,Z6847,Z2806,Z2806⟩,⟨Z3742,(R (R Z7292 u82 82) u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R (R Z7399 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5217,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u103 Z1912 103),Z6066,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6886,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4226,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u65 Z225 65)⟩,⟨Z1093,(R Z5368 u96 96),Z1093,Z1093⟩,⟨Z2167,Z6327,Z2167,Z2167⟩,⟨Z3110,Z7023,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z440 65),Z4720,Z7693,(R u65 Z440 65)⟩,⟨Z1381,(R Z5658 u96 96),Z1381,Z1381⟩,⟨Z2367,Z6579,Z2367,Z2367⟩,⟨(R u63 Z3273 63),Z7131,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z5070,Z688,Z688⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5802 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,(R (R Z7224 u82 82) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7477 u118 118),(R u1 Z40 1)⟩,⟨Z953,Z5257,Z953,Z953⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R Z6904 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z276,(R Z4426 u96 96),(R (R (R Z7566 u24 24) u88 88) u118 118),Z276⟩,⟨Z1171,(R (R Z5389 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2189,(R (R Z6379 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3175,(R Z7047 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z500 76),Z4781,Z7737,(R u76 Z500 76)⟩,⟨(R u26 Z1409 26),Z5707,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2396 u102 102),(R Z6663 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3327,(R Z7156 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z711,(R (R Z5129 u38 38) u102 102),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2655,(R (R Z6798 u24 24) u88 88),Z2655,Z2655⟩,⟨Z3651,(R (R Z7245 u82 82) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R (R Z7503 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z985,(R Z5275 u100 100),Z985,Z985⟩,⟨Z2104,Z6166,Z2104,Z2104⟩,⟨Z3012,Z6937,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z7631 u116 116),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R (R Z5454 u96 96) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2280 108),(R Z6442 u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3227 u118 118),(R (R Z7088 u24 24) u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4840 u38 38) u102 102),Z7781,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1490,(R Z5746 u96 96),Z1490,Z1490⟩,⟨Z2494,(R Z6728 u116 116),Z2494,Z2494⟩,⟨Z3456,(R Z7177 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R Z5156 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5959,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2738 113),Z6828,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,(R Z7274 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4156 u38 38) u102 102),(R (R Z7521 u24 24) u88 88),Z160⟩,⟨Z1052,Z5309,Z1052,Z1052⟩,⟨Z2136,(R Z6211 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6971,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,(R (R Z4614 u38 38) u102 102),Z7651,Z390⟩,⟨(R u26 Z1303 26),(R Z5601 u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2341,Z6507,Z2341,Z2341⟩,⟨(R u127 Z3253 127),Z7107,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4873 u38 38) u102 102),(R Z7841 u116 116),(R u15 Z621 15)⟩,⟨(R u26 Z1511 26),(R Z5771 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2530 113),(R Z6745 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z5190,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z6007,Z1822,Z1822⟩,⟨(R u127 Z2834 127),Z6852,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3749,(R (R Z7310 u24 24) u88 88),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7405 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5238 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u103 Z2007 103),Z6087,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6891,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4246,(R (R (R Z7549 u24 24) u88 88) u116 116),(R u65 Z233 65)⟩,⟨Z1110,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1110,Z1110⟩,⟨Z2172,Z6346,Z2172,Z2172⟩,⟨Z3124,(R (R Z7034 u116 116) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4732,(R Z7702 u116 116),(R u65 Z449 65)⟩,⟨Z1390,(R Z5662 u96 96),Z1390,Z1390⟩,⟨(R Z2373 u38 38),(R Z6595 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3293 127),Z7138,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z692,(R Z5077 u96 96),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6768,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,(R Z7228 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7488 u118 118),(R u1 Z44 1)⟩,⟨Z965,(R Z5262 u96 96),Z965,Z965⟩,⟨Z2050,Z6134,Z2050,Z2050⟩,⟨Z2977,(R Z6908 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z287,Z4456,Z7577,Z287⟩,⟨(R Z1179 u88 88),Z5400,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,(R Z7052 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z4788 u96 96),Z7753,(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R (R Z5714 u96 96) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7161 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z715,(R (R Z5138 u96 96) u100 100),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R (R (R Z6803 u24 24) u88 88) u116 116),Z2665,Z2665⟩,⟨Z3663,(R Z7253 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4014 u38 38) u102 102),(R (R Z7508 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z996 u24 24),(R (R Z5280 u38 38) u102 102),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2109,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R (R Z6946 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4582 u100 100),Z7635,(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),(R Z5466 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6459,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3234 63),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4855 u96 96),Z7793,(R u76 Z602 76)⟩,⟨Z1499,(R Z5750 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6732,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R (R Z7186 u82 82) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5161 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1785,(R (R Z5974 u24 24) u88 88),Z1785,Z1785⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3708,(R Z7279 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4174,(R (R Z7525 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1070,(R Z5342 u100 100),Z1070,Z1070⟩,⟨Z2144,(R (R Z6223 u82 82) u116 116),Z2144,Z2144⟩,⟨Z3071,(R Z6980 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z400 u88 88),Z4658,Z7666,(R Z400 u88 88)⟩,⟨(R u26 Z1307 26),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2345 u111 111),Z6535,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3259 127),Z7114,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4886,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R Z5779 u100 100),Z1515,Z1515⟩,⟨(R u113 Z2534 113),(R Z6749 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z5196,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1830,(R Z6023 u118 118),Z1830,Z1830⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6863,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3760,Z7332,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z7350 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z5202,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1844 u44 44),(R (R Z6045 u24 24) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2859,(R Z6871 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z181 76),Z4191,(R (R Z7531 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1076,(R (R Z5354 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2155,Z6246,Z2155,Z2155⟩,⟨(R Z3095 u44 44),(R Z6999 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,Z4696,(R Z7682 u116 116),Z406⟩,⟨Z1364,(R (R Z5623 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2352,(R Z6558 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7122,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5057,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5788 u100 100),Z1520,Z1520⟩,⟨Z2541,(R Z6754 u82 82),Z2541,Z2541⟩,⟨Z3575,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7424,(R u65 Z32 65)⟩,⟨Z927,Z5245,Z927,Z927⟩,⟨(R u103 Z2016 103),Z6107,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2940 113),Z6897,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,Z4286,(R (R (R Z7555 u24 24) u88 88) u118 118),Z258⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5381 u100 100),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2177 108),(R (R Z6363 u24 24) u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),(R Z7040 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4767,(R Z7727 u116 116),(R u26 Z478 26)⟩,⟨(R u26 Z1396 26),(R (R Z5674 u38 38) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2380,(R Z6619 u116 116),Z2380,Z2380⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z704,Z5084,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5812 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6791 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R (R Z7236 u82 82) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7495 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z972,(R Z5267 u96 96),Z972,Z972⟩,⟨(R u103 Z2064 103),Z6147,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2992,(R (R Z6914 u82 82) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R Z297 u102 102),Z4486,Z7588,(R Z297 u102 102)⟩,⟨(R u26 Z1242 26),Z5413,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2241 u111 111),Z6410,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3213,(R Z7080 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z550 79),Z4796,Z7765,(R u79 Z550 79)⟩,⟨Z1471,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1471,Z1471⟩,⟨(R Z2476 u44 44),(R Z6714 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R (R Z7170 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z720,(R Z5145 u96 96),Z720,Z720⟩,⟨(R Z1735 u38 38),Z5915,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2670,(R Z6815 u116 116),Z2670,Z2670⟩,⟨Z3689,(R (R Z7262 u82 82) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R (R Z7513 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5294,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2125,(R Z6187 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3031 63),(R (R Z6952 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4600 u38 38) u102 102),Z7642,(R Z376 u24 24)⟩,⟨(R u26 Z1296 26),(R (R Z5479 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,(R Z6483 u116 116),Z2327,Z2327⟩,⟨(R u63 Z3242 63),Z7098,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4861 u100 100),(R Z7820 u116 116),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1504,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z7193 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),Z5173,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1791 u39 39),Z5987,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2777 u38 38),Z6842,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3735,(R Z7289 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7392 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z5206,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6055,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2884 u24 24),(R Z6882 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4210 u96 96),(R (R (R Z7536 u24 24) u88 88) u116 116),(R u1 Z201 1)⟩,⟨Z1084,(R (R Z5363 u96 96) u100 100),Z1084,Z1084⟩,⟨(R u108 Z2164 108),Z6298,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3101,Z7015,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),Z4714,Z7688,(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5653 u96 96) u100 100),Z1371,Z1371⟩,⟨Z2360,Z6566,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7127,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R (R Z5064 u38 38) u102 102),Z671,Z671⟩,⟨Z1546,(R (R Z5799 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u49 Z2545 49),(R Z6758 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R Z7218 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R Z7459 u118 118),(R u1 Z37 1)⟩,⟨Z950,Z5251,Z950,Z950⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6115 u24 24) u88 88),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u113 Z2952 113),(R Z6901 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4334 u38 38) u102 102),(R (R Z7563 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z5386 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2181,(R (R Z6371 u24 24) u88 88),Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R Z7044 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,(R Z4774 u100 100),Z7733,Z492⟩,⟨Z1403,Z5693,Z1403,Z1403⟩,⟨Z2390,(R Z6643 u116 116),Z2390,Z2390⟩,⟨Z3324,Z7152,Z3324,Z3324⟩⟩,⟨⟨Z708,Z5120,Z708,Z708⟩,⟨(R Z1630 u24 24),(R (R Z5816 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7241 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7500 u24 24) u88 88),Z88⟩,⟨Z979,(R Z5272 u100 100),Z979,Z979⟩,⟨Z2083,(R Z6159 u116 116),Z2083,Z2083⟩,⟨Z3003,Z6931,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z308 15),(R Z4538 u96 96),Z7604,(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z5439,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2274 108),Z6434,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3222,(R (R Z7085 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4829 u38 38) u102 102),Z7776,(R u79 Z557 79)⟩,⟨Z1481,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1481,Z1481⟩,⟨(R u108 Z2491 108),Z6721,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3420,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z5153 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5947 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6822,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3694,(R Z7268 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4150 u100 100),(R (R Z7518 u24 24) u88 88),Z141⟩,⟨Z1025,Z5304,Z1025,Z1025⟩,⟨Z2133,(R Z6199 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,(R (R Z4608 u38 38) u102 102),Z7648,Z380⟩,⟨(R u26 Z1300 26),(R (R Z5589 u38 38) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2331,Z6495,Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7104 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4870 u38 38) u102 102),(R Z7831 u116 116),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1508,(R Z5768 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z6741,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3506,(R Z7201 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z749 79),Z5183,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5995,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2808 63),Z6848,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3745,(R (R Z7307 u24 24) u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R (R Z7400 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5219,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z6067,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6887 u24 24) u88 88),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4238,(R (R Z7545 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1094,(R Z5369 u96 96),Z1094,Z1094⟩,⟨Z2168,Z6334,Z2168,Z2168⟩,⟨(R u108 Z3113 108),(R Z7024 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4722,(R Z7694 u116 116),(R u65 Z441 65)⟩,⟨Z1382,(R Z5659 u96 96),Z1382,Z1382⟩,⟨(R Z2369 u38 38),Z6587,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3274 63),Z7133,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,Z5071,Z689,Z689⟩,⟨(R Z1550 u96 96),(R (R Z5803 u38 38) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2549 49),(R Z6763 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3617,(R (R Z7225 u82 82) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7484 u118 118),(R u1 Z41 1)⟩,⟨Z960,(R (R Z5258 u96 96) u100 100),Z960,Z960⟩,⟨Z2047,Z6126,Z2047,Z2047⟩,⟨(R u113 Z2958 113),(R Z6905 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z281,(R Z4430 u100 100),Z7567,Z281⟩,⟨Z1174,Z5397,Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R (R Z6387 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z7049 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z503,Z4782,(R Z7738 u116 116),Z503⟩,⟨Z1412,(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),Z1412,Z1412⟩,⟨Z2397,(R Z6667 u118 118),Z2397,Z2397⟩,⟨Z3328,Z7157,Z3328,Z3328⟩⟩,⟨⟨Z712,Z5134,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R (R Z6799 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3656,(R Z7247 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R (R Z7504 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z986,(R Z5276 u100 100),Z986,Z986⟩,⟨Z2105,(R Z6170 u82 82),Z2105,Z2105⟩,⟨(R Z3013 u90 90),Z6939,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4562 u100 100),(R Z7632 u118 118),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1287,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1287,Z1287⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6446,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3228 u118 118),(R (R Z7089 u24 24) u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z599 76),Z4845,Z7783,(R u76 Z599 76)⟩,⟨Z1492,(R Z5747 u96 96),Z1492,Z1492⟩,⟨(R u108 Z2497 108),(R Z6729 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3458,(R Z7179 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5158 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),(R Z5962 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R (R Z7275 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4162,(R (R Z7522 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1053,Z5310,Z1053,Z1053⟩,⟨Z2141,(R Z6218 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6972,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z392,(R (R Z4616 u38 38) u102 102),Z7653,Z392⟩,⟨(R u26 Z1304 26),(R Z5602 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2342 u111 111),Z6519,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4874 u38 38) u102 102),(R Z7850 u116 116),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),(R Z5772 u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2531 113),(R Z6746 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5192,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1824,Z6015,Z1824,Z1824⟩,⟨(R u127 Z2837 127),(R Z6853 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R (R Z7407 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u26 Z875 26),Z5240,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u103 Z2009 103),(R Z6095 u118 118),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2912,Z6892,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4248,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5375 u100 100),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2173 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3127 63),(R Z7035 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4757 u96 96),Z7704,(R u65 Z450 65)⟩,⟨Z1392,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1392,Z1392⟩,⟨(R Z2374 u38 38),Z6598,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3295 127),Z7141,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R Z5078 u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5807 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6775,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3632,(R Z7229 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R (R Z7489 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z966,(R Z5263 u96 96),Z966,Z966⟩,⟨(R (R Z2051 u38 38) u39 39),Z6135,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u26 Z2978 26),(R Z6909 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z290,Z4458,Z7578,Z290⟩,⟨(R Z1180 u88 88),Z5401,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2219 108),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3197,(R (R Z7054 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4790 u38 38) u102 102),Z7755,(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5715 u96 96) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6703 u116 116) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨Z716,(R (R (R Z5139 u38 38) u96 96) u102 102),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5856,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2666,Z2666⟩,⟨Z3665,(R (R Z7254 u82 82) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u38 38) u102 102),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z5281 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2110,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2110,Z2110⟩,⟨(R Z3017 u90 90),(R (R Z6947 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4584 u100 100),Z7637,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u26 Z1292 26),(R Z5471 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2295,Z6467,Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4856 u96 96),(R Z7795 u116 116),(R u76 Z603 76)⟩,⟨Z1500,(R Z5752 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6733,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R Z7187 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5162 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1786 u39 39),Z5978,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2750 u118 118),(R Z6836 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3718,(R (R Z7280 u82 82) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4176,(R (R Z7527 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1071,(R (R Z5343 u38 38) u102 102),Z1071,Z1071⟩,⟨Z2145,(R (R Z6226 u82 82) u118 118),Z2145,Z2145⟩,⟨Z3086,Z6981,Z3086,Z3086⟩⟩,⟨⟨(R Z402 u88 88),Z4662,Z7669,(R Z402 u88 88)⟩,⟨(R u26 Z1308 26),(R Z5615 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2347 u111 111),Z6539,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7115 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4888,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5781 u100 100),Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3538,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z766 15),(R Z5197 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1831,Z6026,Z1831,Z1831⟩,⟨(R u127 Z2847 127),Z6865,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,Z7336,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3769,Z7369,(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z5203,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R Z6046 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2871,Z6873,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z184 76),Z4192,(R (R Z7532 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1081,Z5356,Z1081,Z1081⟩,⟨Z2156,Z6255,Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R Z7006 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4708,Z7684,(R u1 Z414 1)⟩,⟨Z1366,Z5636,Z1366,Z1366⟩,⟨Z2354,(R Z6559 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3267 63),Z7124,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5061,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z5796 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u49 Z2542 49),(R Z6755 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3589,(R Z7215 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7426,(R u65 Z34 65)⟩,⟨Z941,(R Z5247 u96 96),Z941,Z941⟩,⟨(R u103 Z2019 103),Z6110,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2943 113),(R Z6898 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z4298,(R (R Z7556 u24 24) u88 88),Z261⟩,⟨Z1129,(R (R Z5383 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u108 Z2178 108),(R (R Z6366 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),(R Z7041 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4768,Z7729,(R Z481 u12 12)⟩,⟨(R u26 Z1398 26),(R (R Z5676 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2381,(R Z6623 u118 118),Z2381,Z2381⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩,⟨⟨Z705,Z5087,Z705,Z705⟩,⟨(R Z1627 u24 24),(R (R Z5813 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6792,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R Z7237 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7497 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z973,(R (R (R Z5268 u38 38) u100 100) u102 102),Z973,Z973⟩,⟨(R u103 Z2065 103),Z6154,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2994,(R (R Z6915 u82 82) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4514 u96 96) u100 100),(R Z7594 u116 116),(R Z298 u102 102)⟩,⟨Z1273,Z5414,Z1273,Z1273⟩,⟨(R u108 Z2269 108),Z6411,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3215,(R (R Z7082 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4797,(R (R Z7766 u116 116) u118 118),(R u79 Z551 79)⟩,⟨Z1478,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1478,Z1478⟩,⟨(R Z2477 u44 44),Z6716,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R Z7171 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z721,(R Z5146 u96 96),Z721,Z721⟩,⟨Z1736,Z5931,Z1736,Z1736⟩,⟨Z2671,Z6817,Z2671,Z2671⟩,⟨Z3690,(R (R Z7263 u82 82) u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R (R Z7514 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5295,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2128,(R Z6194 u82 82),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4601 u38 38) u102 102),Z7643,(R Z377 u24 24)⟩,⟨(R u26 Z1297 26),(R (R Z5480 u38 38) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2328,(R Z6486 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3244 63),Z7099,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4865 u100 100),Z7822,(R u76 Z608 76)⟩,⟨(R u26 Z1505 26),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7195 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),Z5174,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u103 Z1808 103),Z5990,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2778 u38 38),Z6844,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3739,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7396 u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5207,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z6062,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2885 u24 24),(R Z6883 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4214 u100 100),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u1 Z213 1)⟩,⟨Z1085,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1085,Z1085⟩,⟨(R u108 Z2165 108),Z6311,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7020 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4716,Z7690,(R u65 Z434 65)⟩,⟨Z1375,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1375,Z1375⟩,⟨Z2361,Z6571,Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z7128,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,Z5066,Z678,Z678⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5800 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6760 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3614,(R Z7219 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7460,(R u1 Z38 1)⟩,⟨Z951,Z5254,Z951,Z951⟩,⟨(R (R u103 Z2028 103) u111 111),Z6118,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u113 Z2953 113),(R Z6902 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4336 u38 38) u102 102),(R (R (R (R Z7564 u24 24) u88 88) u116 116) u118 118),(R Z272 u38 38)⟩,⟨Z1167,(R (R Z5387 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2182,(R (R Z6374 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u127 Z3165 127),(R Z7045 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4775 u38 38) u102 102),Z7734,(R u76 Z496 76)⟩,⟨(R u26 Z1405 26),Z5697,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2393,(R Z6647 u118 118),Z2393,Z2393⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩,⟨⟨Z709,(R Z5127 u96 96),Z709,Z709⟩,⟨(R Z1631 u24 24),Z5839,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2645 u116 116),(R (R Z6796 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3647,(R Z7242 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R (R Z7501 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z980,(R Z5273 u100 100),Z980,Z980⟩,⟨Z2084,(R Z6162 u118 118),Z2084,Z2084⟩,⟨Z3005,(R (R Z6932 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z328 79),(R Z4542 u96 96),Z7611,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z5441,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6435,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3224 u118 118),(R (R Z7086 u24 24) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z593 76),Z4834,Z7778,(R u76 Z593 76)⟩,⟨Z1482,(R Z5736 u96 96),Z1482,Z1482⟩,⟨(R u108 Z2492 108),Z6722,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3451,(R Z7175 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R Z5154 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5955,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z6825,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7271 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4153 u38 38) u102 102),(R (R (R Z7519 u24 24) u88 88) u116 116),Z147⟩,⟨Z1048,Z5307,Z1048,Z1048⟩,⟨Z2134,(R Z6203 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,(R (R Z4610 u38 38) u102 102),(R Z7649 u116 116),Z383⟩,⟨(R u26 Z1301 26),(R (R Z5598 u96 96) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2339,Z6498,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7105 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4871 u38 38) u102 102),(R Z7837 u116 116),(R u76 Z612 76)⟩,⟨Z1509,(R Z5769 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z6742,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3510,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1819,Z5999,Z1819,Z1819⟩,⟨(R u63 Z2811 63),Z6849,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3746,(R (R Z7308 u24 24) u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R (R Z7401 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u103 Z2004 103),Z6071,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6888,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4240,(R (R Z7546 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1095,(R Z5371 u96 96),Z1095,Z1095⟩,⟨Z2169,Z6335,Z2169,Z2169⟩,⟨(R u108 Z3116 108),Z7026,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4724,Z7696,(R u65 Z446 65)⟩,⟨Z1388,(R Z5660 u96 96),Z1388,Z1388⟩,⟨(R Z2370 u38 38),(R Z6591 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7134 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z5072,Z690,Z690⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5804 u38 38) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R Z7226 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7486 u116 116) u118 118),(R u1 Z42 1)⟩,⟨Z961,(R (R (R Z5259 u38 38) u96 96) u102 102),Z961,Z961⟩,⟨Z2048,Z6130,Z2048,Z2048⟩,⟨Z2961,(R Z6906 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z284,(R (R Z4436 u38 38) u102 102),Z7571,Z284⟩,⟨(R Z1176 u88 88),Z5398,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),(R (R (R Z6390 u24 24) u88 88) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,(R (R Z7050 u82 82) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z510 u90 90),Z4783,Z7740,(R Z510 u90 90)⟩,⟨(R u76 Z1428 76),(R (R Z5710 u96 96) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2398 u102 102),Z6670,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩,⟨⟨Z713,Z5135,Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5849,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,(R (R Z6800 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3658,(R Z7248 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u96 96),(R (R Z7505 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5278 u38 38) u102 102),Z990,Z990⟩,⟨Z2107,(R Z6174 u82 82),Z2107,Z2107⟩,⟨(R Z3014 u90 90),(R Z6943 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4574 u100 100),Z7633,(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),(R Z5462 u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6454,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3229 u118 118),(R (R Z7091 u24 24) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4849 u96 96) u100 100),(R Z7784 u116 116),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1496,(R Z5748 u96 96),Z1496,Z1496⟩,⟨(R u108 Z2498 108),Z6730,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3460,(R Z7184 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5159 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5963 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6830,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3704,(R (R Z7276 u82 82) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4170,(R (R Z7523 u24 24) u88 88),(R Z163 u12 12)⟩,⟨Z1057,Z5312,Z1057,Z1057⟩,⟨Z2142,(R Z6219 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3063 127),Z6975,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z394,(R (R Z4620 u38 38) u102 102),(R Z7657 u116 116),Z394⟩,⟨(R u26 Z1305 26),(R Z5604 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2343 u111 111),(R Z6527 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4875 u38 38) u102 102),(R (R Z7852 u116 116) u118 118),(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),(R Z5773 u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2532 113),Z6747,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z760 15),Z5193,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z6019 u116 116),Z1825,Z1825⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6855,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3758,(R (R (R Z7318 u24 24) u88 88) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R (R (R Z7408 u24 24) u88 88) u116 116),(R u65 Z29 65)⟩,⟨Z887,Z5241,Z887,Z887⟩,⟨(R u103 Z2010 103),(R Z6102 u82 82),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2920 49),Z6893,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4252,(R (R Z7551 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5378 u100 100),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),(R (R Z6354 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3128 63),(R Z7036 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4758 u100 100),(R Z7715 u116 116),(R u65 Z452 65)⟩,⟨Z1393,(R Z5665 u100 100),Z1393,Z1393⟩,⟨Z2375,Z6603,Z2375,Z2375⟩,⟨(R u127 Z3296 127),(R Z7142 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z695,(R (R Z5079 u38 38) u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5809 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6776 u116 116),Z2594,Z2594⟩,⟨Z3633,(R Z7231 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7490 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z967,(R Z5264 u96 96),Z967,Z967⟩,⟨(R (R Z2052 u38 38) u39 39),Z6139,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u26 Z2981 26),(R Z6910 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z294,Z4462,Z7584,Z294⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨(R u108 Z2223 108),(R (R Z6398 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3200,(R Z7065 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4792,(R Z7756 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R (R Z5716 u96 96) u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6706 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R Z7167 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z717,(R Z5141 u96 96),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R (R Z6805 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3666,(R (R Z7255 u82 82) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R (R (R Z7510 u24 24) u88 88) u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5282 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2116,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2116,Z2116⟩,⟨Z3018,(R (R Z6948 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4588 u100 100),Z7639,(R u103 (R u79 Z346 79) 103)⟩,⟨(R u26 Z1293 26),(R (R Z5474 u38 38) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2300,Z6471,Z2300,Z2300⟩,⟨(R u63 Z3237 63),Z7095,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4857 u96 96),Z7804,(R u108 (R u76 Z604 76) 108)⟩,⟨(R u26 Z1501 26),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2511 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5163 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u39 39),Z5979,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2768,Z6838,Z2768,Z2768⟩,⟨Z3719,(R (R Z7281 u82 82) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4184,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u76 Z172 76)⟩,⟨Z1072,Z5345,Z1072,Z1072⟩,⟨Z2146,(R (R Z6227 u82 82) u118 118),Z2146,Z2146⟩,⟨(R Z3092 u44 44),Z6991,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z403 u88 88),Z4680,(R Z7670 u116 116),(R Z403 u88 88)⟩,⟨(R u26 Z1314 26),(R (R Z5618 u38 38) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2348,Z6543,Z2348,Z2348⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7117,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4898,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1517 26),(R Z5783 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2537 113),(R Z6751 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z767 15),(R Z5198 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u127 (R u103 Z2849 103) 127),(R Z6866 u116 116),(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3762,Z7339,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30879 ok30879)
