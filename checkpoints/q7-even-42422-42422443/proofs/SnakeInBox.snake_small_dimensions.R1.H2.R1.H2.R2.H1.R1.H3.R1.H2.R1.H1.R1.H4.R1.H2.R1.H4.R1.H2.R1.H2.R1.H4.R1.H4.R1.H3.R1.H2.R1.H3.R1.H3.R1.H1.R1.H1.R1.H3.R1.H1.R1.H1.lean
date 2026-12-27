import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 9003002007648207601732) (lf 57349)) (node (lf 417827) (lf 79166716444688) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 7379535397975390371892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639371844329750628) (lf 90169885884436) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9740205138888510980100) (lf 3195235) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581201) (lf 16643981336) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 9150593972437638709312) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 7231889378995314442276) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224988445433233416) (lf 113262784528408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252212596886) (lf 864790088797028380) (lf 135252212596886) (lf 135252212596886)) (node (lf 1794139) (lf 90169080578056) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 111062083518506) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573015638421454868) (lf 16644595832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 112163408068740) (lf 136351522422836) (lf 112163408068740) (lf 112163408068740)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 1769560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3260741) (lf 115462277578826) (lf 1335435)) (node (lf 12282355879) (lf 105562780467216) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 1080962874132299828) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 103364025614356) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 900825483422728216) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 963882476215369804) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 120957285662756) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 105564055535644) (lf 5570256915) (lf 5570256915)) (node (lf 846779546229620890) (lf 927847081589604380) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1126020867820241050) (lf 107761266884616) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16443482301) (lf 118758665027626) (lf 16443482301) (lf 16443482301))) (node (node (lf 15944730714125) (lf 963870386754863158) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093634) (lf 109964048269376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 7231871351402665394188) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 129756868477016) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 8265006115321614434320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1504262753983479822) (lf 7527136375461634375738) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657395039200723052) (lf 7748515297854340235284) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143932933) (lf 3416479) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325524299813) (lf 963882476215304216) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108003719927611542) (lf 1080983764853276756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528306077785) (lf 118758262374436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46730922074117) (lf 13087703092) (lf 46730922074117) (lf 46730922074117)) (node (lf 1581121) (lf 1008919572671741980) (lf 1581121) (lf 1581121)) (node (lf 123709890977997) (lf 8560172030501967134728) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 118759201898546) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 109964249694280) (lf 270359) (lf 270359)) (node (lf 12101532535098123534344) (lf 136352864600136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 103363488743436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 9002956967253887303740) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8707908156658962727000) (lf 4765048839)) (node (lf 11745452199) (lf 123151744991256) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 7896125303430559924288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 134150351650836) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723147) (lf 107212048072720) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675319574676) (lf 11677319196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48933972287513) (lf 8707493781512778776584) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410315284712) (lf 108862791794726) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910023) (lf 688163) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 11677630510) (lf 1630403) (lf 1630403)) (node (lf 140752589619360) (lf 120955406614536) (lf 140752589619360) (lf 140752589619360)) (node (lf 17249018097) (lf 115461874925636) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 117660831105108) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874296242312) (lf 123159664394326) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8255283307) (lf 8707773006888699510796) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 118760409858116) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 111063962566726) (lf 155655)) (node (lf 1466531) (lf 900799095143333904) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 1639371844329701452) (lf 7453223277486374420500) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 13490004103) (lf 3178857) (lf 13490004103) (lf 13490004103)) (node (lf 131954281660560) (lf 900818886352863256) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672078421) (lf 9150503904843137646664) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724904574675183108148) (lf 7748398213060121411620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956877) (lf 117660831105048) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 963869282075574300) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388745191374922) (lf 7969741112153366380552) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846332093) (lf 129753781469226) (lf 16846332093) (lf 16846332093))) (node (node (lf 1269787) (lf 107214061338670) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 9002677717688710758412) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 1998964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 129755928952906) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 9664364560) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 8855274924974350483510) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 115458653700116) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 963875879145439256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 9150548943038434689100) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130775) (lf 8707709969688055742500) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 113262784528412) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 1008911876090232860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555817045) (lf 127552476479496) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058959936684220) (lf 8707836073776157229098) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 51129505521677) (lf 864793393975787578) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489704943750) (lf 117660629778496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 97865930522636) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 7969876248729490063420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 134155183489116) (lf 10000375941)) (node (lf 129204361715851) (lf 981863889644453904) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532684431) (lf 981886979388637242) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 8707745989688981749780) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474236461060) (lf 3473791) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 103915996995749) (lf 1117005965339246616) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882133) (lf 1117024657037197396) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515480) (lf 134151425392676) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 83418980840616371656237074) (lf 12886237248) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1441222253865304096) (lf 131948912214044) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 123160135155916) (lf 108860778528776) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 8707836078174203740210) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1117002671837872200) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 119860458373196) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 107761535320076) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 7453376426261984362564) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 12080021528) (lf 16040452263) (lf 16040452263)) (node (lf 133605361344659) (lf 927847081992372288) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 12885426204) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 7305577260705321746440) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410180968664) (lf 103365233573926) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5838921751) (lf 14362632278) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 131953073193006) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 7969939270536971042824) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 129755526299716) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830169) (lf 131954482479188) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 134153572876356) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 127556637229126) (lf 1204357)) (node (lf 1315106069256880132) (lf 810727101253779472) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625469003) (lf 8043681235024925491252) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177933) (lf 8707601874500905631764) (lf 16175177933) (lf 16175177933))) (node (node (lf 900799099506311300) (lf 3195245) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 1008905279020367896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 1008916274136907848) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 97867541135396) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805715085) (lf 286748) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446215706) (lf 100061195714588) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733439179) (lf 7969759126551875895304) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985325) (lf 8707746001783609655338) (lf 17248985325) (lf 17248985325))) (node (node (lf 3959644179) (lf 1080971124630487086) (lf 3959644179) (lf 3959644179)) (node (lf 127007486189767) (lf 109963645616186) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 129756465823826) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 8707854105766852788298) (lf 2483101701)) (node (lf 1368201) (lf 131951059927056) (lf 1368201) (lf 1368201)) (node (lf 130306960629901) (lf 8265006136212335362102) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 129752305074196) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1116998268757737496) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1008919572671791182) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 8560172045895129923620) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 123158389325852) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 109956800512028) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 103363220307976) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 134152364916786) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 108861046964236) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 111063291478076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 8117540285406610391122) (lf 13221666949)) (node (lf 1053937981793255562) (lf 229400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130855776862350) (lf 9150593969139103825978) (lf 130855776862350) (lf 130855776862350)) (node (lf 17248952557) (lf 8560181044298291658772) (lf 17248952557) (lf 17248952557))) (node (node (lf 918813498284261508) (lf 107212047613968) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 131948912214040) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348761) (lf 9150593986731289870426) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 8707908128071660404772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98966046916740) (lf 13423370312) (lf 98966046916740) (lf 98966046916740)) (node (lf 17248559265) (lf 1117015860944044060) (lf 17248559265) (lf 17248559265)) (node (lf 12987084341976316444704) (lf 8707754990291166740488) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 8658034753) (lf 1540156) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 981896882039767116) (lf 1319055) (lf 1319055)) (node (lf 119310502109321) (lf 13825114190) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 8707745985290935238668) (lf 15638257865) (lf 15638257865)) (node (lf 3195173) (lf 8560181070686570725444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 13422362648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 9002983966861419020308) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 107214061027352) (lf 11745222791) (lf 11745222791)) (node (lf 1396180759362289702) (lf 688156) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136903762043081) (lf 8117233999950018412552) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255135803) (lf 111061815083046) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 14631329882) (lf 14429642887) (lf 14429642887)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 8560262102494514708488) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 1008923977362178134) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 8264952088618760306734) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 9002956940865608237068) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 8707809066472044118084) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8707836089169320017990) (lf 1204359)) (node (lf 98967120789636) (lf 95667175669776) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458639373) (lf 8265060178308352278580) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 7969759133148945661972) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 864793387331960856) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 9150548940839411433544) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 108862657576996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 107214061027356) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 1008908577555300380) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 7969795155348894924808) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248919741) (lf 111062083518506) (lf 17248919741) (lf 17248919741))) (node (node (lf 12550627467) (lf 900827140072210486) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 117660227125306) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 7748371178268217606156) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 129756868477016) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 129756465823826) (lf 4630618117)) (node (lf 1908873) (lf 7600869285471334072336) (lf 1908873) (lf 1908873)) (node (lf 1062970472097464460) (lf 8855355989767643299894) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084186217) (lf 7969840197942238478356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 29140480991253) (lf 963880277192015896) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068102) (lf 1008923970718318676) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2039929) (lf 8707755005684329529380) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 981896874993221660) (lf 12953559227) (lf 12953559227)) (node (lf 53332555702301) (lf 107761266884616) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 107764085456946) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280076) (lf 1008911880586788928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 120955675049996) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 120958896275516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 9003002015344788996178) (lf 1006706695)) (node (lf 25841409253391) (lf 109955994845208) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834460741651) (lf 8855337980866691924032) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255348851) (lf 118757188632596) (lf 8255348851) (lf 8255348851))) (node (node (lf 112159850864772) (lf 878300893047848976) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702859460757) (lf 1117010363385823256) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287332425) (lf 76974940848136) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956283609) (lf 7969759143044550311974) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966046916740) (lf 13691805772) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 140752589652184) (lf 8560199052099731406856) (lf 140752589652184) (lf 140752589652184)) (node (lf 2105593) (lf 129754989428796) (lf 2105593) (lf 2105593))) (node (node (lf 87971266216078) (lf 963883583041880142) (lf 87971266216078) (lf 87971266216078)) (node (lf 972888033719779464) (lf 14362001492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016073) (lf 8707754992490189996044) (lf 16712016073) (lf 16712016073)) (node (lf 3326245) (lf 7969903274725300846660) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974447) (lf 14362001432) (lf 1974447) (lf 1974447)) (node (lf 48933972369429) (lf 8265105220901695832128) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 6272640672762163413028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 105564055535640) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 16107044892) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 6272631650169745866760) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056379) (lf 134151559610406) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346057) (lf 16107462768) (lf 48929945346057) (lf 48929945346057)) (node (lf 112163609419970) (lf 117659824472116) (lf 112163609419970) (lf 112163609419970)) (node (lf 1892515) (lf 9003056017858387312648) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 118760812511306) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 1080983770423492698) (lf 1335331) (lf 1335331)) (node (lf 120410282221707) (lf 8043699246124900122670) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 8707854071681992327180) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 8707836088069808390212) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 8707908145663846449220) (lf 90117)) (node (lf 1351843) (lf 9663873040) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 7379562419573154644020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 6936714443421567451156) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9740205143286557491204) (lf 3228003) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1974465) (lf 810743593928343576) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 9150666030031676768320) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316468) (lf 7305676355290286866468) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784716) (lf 10939432984) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135252212498582) (lf 900818886352863260) (lf 135252212498582) (lf 135252212498582)) (node (lf 51133398278219) (lf 7969732104954111623176) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 1392682) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573011789929414664) (lf 878301994572759086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 7748299120674179547148) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 1802332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3293509) (lf 118760812511306) (lf 1597579)) (node (lf 11745419399) (lf 109960827043856) (lf 11745419399) (lf 11745419399)) (node (lf 112713566560397) (lf 8265105214304626065460) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 918839882200645656) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254343) (lf 1008918473160163404) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 109962102112284) (lf 5570453523) (lf 5570453523)) (node (lf 1126003273486450858) (lf 105558753935388) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1126020867820175514) (lf 108860778528776) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 15906611389) (lf 120957688315946) (lf 15906611389) (lf 15906611389))) (node (node (lf 33537051025429) (lf 981891933365026870) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 112163071557696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 134155988795496) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 134154915053656) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 8855301925681393827856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1504262753983447054) (lf 8265006138411358617658) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1657395039200723048) (lf 7969876226739257507860) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299797) (lf 1117004865827602456) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1117012562409111636) (lf 1777753) (lf 1777753)) (node (lf 70926621024345) (lf 120957285662756) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 46732801155093) (lf 12215148598) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223011872) (lf 1117005965339246620) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101305051) (lf 8707745983091911983112) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 127555295051826) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 963880284506996808) (lf 270351) (lf 270351)) (node (lf 12101532535098123517960) (lf 113263388508236) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642313) (lf 7969840193544191967244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 8117540273311982485564) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9003074076237361938520) (lf 9597689991)) (node (lf 11745452175) (lf 131948911755288) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 8043699256020504772672) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 7969939277134040809492) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 5301723143) (lf 5301723143)) (node (lf 1098977826827436180) (lf 12080021532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865689) (lf 6051198663690790535176) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284696) (lf 1359910) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3691192343) (lf 1335380) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 118760409858116) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830173) (lf 119859854393428) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 9002920912068589207564) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 120959433146436) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 115462009143366) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 79170474541072) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 7600959377255090946100) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177963) (lf 90169885884436) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731907717) (lf 3211625) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 918833285130780696) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 927851480038883400) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724918087123332661300) (lf 7969759141945038684196) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 9731956873) (lf 119859854393368) (lf 9731956873) (lf 9731956873)) (node (lf 32439015923739) (lf 1008905279020367900) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 8707610875103090622472) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846266589) (lf 103365502009386) (lf 16846266589) (lf 16846266589))) (node (node (lf 1946378259) (lf 963877534318641198) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 6125057699778824273932) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 118761349382226) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3227975) (lf 134153975529546) (lf 1089541)) (node (lf 8486322024707295297670) (lf 117657408552976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 7379562420672666271798) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 118757188632596) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 981890277923356696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 8265123241897275113548) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 9002857874867945439268) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 13086916636) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1080969471201902620) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 129751499767816) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058959399813308) (lf 103366038880306) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 33537050976269) (lf 918841538850160698) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6936777489418304241676) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560172059089269456956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 129757942218856) (lf 11074117765)) (node (lf 129205167022219) (lf 1008885487811330064) (lf 129205167022219) (lf 129205167022219)) (node (lf 130855776895174) (lf 1116994970223018042) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175194345) (lf 9002893894868871446548) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996995733) (lf 117653516222488) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106603545) (lf 8855446079352376918102) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466164312) (lf 8117540260117842952228) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 13087801408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175930450911264) (lf 1008926169741606940) (lf 175930450911264) (lf 175930450911264)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 140754267586798) (lf 107764756545596) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1288047087359016974) (lf 927853686511222860) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 128107668906183) (lf 123158993305676) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145191) (lf 7748515293456293724172) (lf 16175145191) (lf 16175145191)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 12214255640) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 8265069192104676802624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 8117540251321749930004) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 13086457880) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 13422362652) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 81372987424776) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056315) (lf 8707709970787567370278) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 14362001475) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 136351119769646) (lf 55531042054213) (lf 55531042054213)) (node (lf 942183) (lf 8117513223126915891208) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 136350381572180) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385855918146) (lf 131956428636256) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 129751768203276) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 7969939303522319876164) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 129755660517446) (lf 1335429)) (node (lf 10773348927598900822020) (lf 864770297587531792) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 8265042163909842763828) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957302051020) (lf 9002749779680795328532) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 1080962874132037656) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 1080973869248577608) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 9002812838871671652388) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715081) (lf 1335324) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648939) (lf 981884780365135900) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 8560054936911655288840) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248985309) (lf 108863060230186) (lf 17248985309) (lf 17248985309))) (node (node (lf 6107389979) (lf 878301994975412276) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 112162668904506) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693605) (lf 7305649320498383061004) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 134154512400466) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 118761349382226) (lf 4630585349)) (node (lf 1908903) (lf 136349106503696) (lf 1908903) (lf 1908903)) (node (lf 1062970472097464516) (lf 8855301946572114755638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855513644349823500462) (lf 134150351650836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 918844280247222296) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 1117005965339295822) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 8707745998485074772004) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 131954482479132) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 1008916274136809500) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 7969840191345168711688) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056887) (lf 103366038880306) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 1008913531397734458) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1146892) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 9002920938456868274236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8707836095766389784658) (lf 13221798021)) (node (lf 1053944578863022218) (lf 95660598853656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071970524325265550) (lf 7527172407557188288576) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17248952553) (lf 111060607123476) (lf 17248952553) (lf 17248952553))) (node (node (lf 918813498284261508) (lf 10939924496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 136347495596056) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882121) (lf 9150666047623862812768) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554777) (lf 9003056033251550101540) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10000416900) (lf 13690830883) (lf 10000416900) (lf 10000416900)) (node (lf 140750441906336) (lf 98967723868206) (lf 140750441906336) (lf 140750441906336)) (node (lf 1585337444088905760) (lf 9002902895471056437256) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 8657969249) (lf 115461338054716) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 1008918479804039244) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 119860592590926) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 9002893890470824935436) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 9002902928456405270596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 13690830872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076883) (lf 1008911876090396736) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 8560280123490093989908) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 107214463729688) (lf 13892706439) (lf 13892706439)) (node (lf 1396180759362289686) (lf 14362001436) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930377) (lf 8559955857719852957704) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056435) (lf 115459861659686) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 15033720928) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8707836055084459556872) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 127556637229126) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 1080981571400237142) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 7527109347266800336942) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 8117540246923703418892) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 9002956971651933814852) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8560280150977884684358) (lf 1335431)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 927840484922605620) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 6936777493816350752788) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 102816485367955) (lf 981886979388424216) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 9150593976835685220424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 1343524) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107214463729692) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393259) (lf 1116994970222805020) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 8560090965708674318344) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248788669) (lf 7969903260431649685546) (lf 17248788669) (lf 17248788669))) (node (node (lf 14698111115) (lf 918841538581725238) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 123157785346106) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 134154915053656) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 134154512400466) (lf 2483200005)) (node (lf 127554490237064) (lf 810727103401459728) (lf 127554490237064) (lf 127554490237064)) (node (lf 1062970472097415308) (lf 981884780365381686) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132323242088) (lf 9002857866071852417044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3539321) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412517) (lf 1008916274136809496) (lf 64324987412517) (lf 64324987412517)) (node (lf 972895731106496662) (lf 1080981565829988436) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440393833) (lf 111061680865316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074131) (lf 12080021539) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107381) (lf 1008918473160097820) (lf 12685107381) (lf 12685107381)) (node (lf 51132995575837) (lf 7748515291257270468616) (lf 51132995575837) (lf 51132995575837)) (node (lf 974959) (lf 108863597101106) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 1116998271643877440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 119860189937736) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 127555966140476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 9003074072938827055186) (lf 1543577607)) (node (lf 61026049810471) (lf 112155286536216) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026200147) (lf 9150485886046581620800) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 120956211920916) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 878301992559493136) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 1080987063388209176) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 7231754255613330292744) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 6936777503711955402790) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12080816260) (lf 13825761358) (lf 12080816260) (lf 12080816260)) (node (lf 614467) (lf 109962840309806) (lf 614467) (lf 614467)) (node (lf 123709823844512) (lf 8707773004689676255240) (lf 123709823844512) (lf 123709823844512)) (node (lf 2105585) (lf 134153036005436) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 15033172052) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 111060070252556) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162407) (lf 8117477227315245695044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953444497) (lf 14630469656) (lf 12953444497) (lf 12953444497)) (node (lf 51132995625029) (lf 8855401031261475225664) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 109964249595928) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 16643981340) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 90169080578056) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 8707836071577133973542) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 16107724912) (lf 18143619751945) (lf 18143619751945)) (node (lf 918844288368394372) (lf 119858847760436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990891) (lf 6051198665889813790732) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 120959835799626) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 129206375243915) (lf 8855355985369596788782) (lf 129206375243915) (lf 129206375243915)) (node (lf 9224444023324234301610) (lf 9003074034455920082956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227955) (lf 9002983993249698086980) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 9003056050843736145988) (lf 155653)) (node (lf 1368227) (lf 810727101253746704) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 864790090139303988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639371844329750604) (lf 7231862348601457147924) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 9740205143287027277828) (lf 3309923) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974417) (lf 927837185984806936) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 918844280784126024) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272185396) (lf 7453250307880231714852) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1224996691971784712) (lf 13086916632) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107986125593821334) (lf 927840484519739420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 67626206978123) (lf 8560027915313891016712) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846332141) (lf 118758665027626) (lf 16846332141) (lf 16846332141))) (node (node (lf 10330573015638421454856) (lf 918841538044854318) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 47834058006599) (lf 109963377180726) (lf 47834058006599) (lf 47834058006599)) (node (lf 1089999768120737954) (lf 7969660049559096819724) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3211529) (lf 1900648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342661) (lf 120959835799626) (lf 1335443)) (node (lf 15503581351) (lf 112159850332176) (lf 15503581351) (lf 15503581351)) (node (lf 130306960629963) (lf 8265123228703135580212) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 927847081589604376) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106488855) (lf 1117004865827668044) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 134151425392676) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 109964249595932) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450842) (lf 963875879145439260) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1126020317460381850) (lf 1114120) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058959936815324) (lf 127554758180906) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 51129237069837) (lf 1008913531129298998) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486430125394151096454) (lf 113262583201856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 7969741114352389636108) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 134156257230956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 127558113624156) (lf 11074084997)) (node (lf 102816082649227) (lf 900799095949033488) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 8043681238323460374586) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706664) (lf 8117450179329202356244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 113255335444504) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 127554355527716) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801187861) (lf 12483584058) (lf 46732801187861) (lf 46732801187861)) (node (lf 175930450911292) (lf 119852807913500) (lf 175930450911292) (lf 175930450911292)) (node (lf 14832853197) (lf 9002893888271801679880) (lf 14832853197) (lf 14832853197)) (node (lf 2056439) (lf 129754318340146) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 1008916280780783688) (lf 221207) (lf 221207)) (node (lf 119310502125765) (lf 13690896460) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 9002857861673805905932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 8560262131081817030716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 9003074085033454960744) (lf 10134560903)) (node (lf 16040452267) (lf 136347495137304) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 8855355995265201438784) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 8117513229723985657876) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319459988) (lf 12214255644) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526963769417) (lf 81372987424776) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933528) (lf 120957419880486) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5838675991) (lf 688195) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 119858445107246) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 129751499767816) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 120959433146436) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214797329) (lf 123158389325908) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 136353804124246) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 118756651761676) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 127556503011396) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 118760544075846) (lf 1106053)) (node (lf 1315079680977813508) (lf 1008885487810838544) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551710789) (lf 900818887158333492) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 7969732111551181389844) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 32439284441139) (lf 98961684070424) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 963880277192114248) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114419) (lf 97867541135396) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 123158389325848) (lf 88520417976457) (lf 88520417976457)) (node (lf 67623924949035) (lf 1080962874132037660) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696388745191374874) (lf 7231889363602151653384) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846266557) (lf 107763548586026) (lf 16846266557) (lf 16846266557))) (node (node (lf 3959660571) (lf 981891932828155950) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 6272631652368769122316) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 120960372670546) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8117540281008563880010) (lf 872488965)) (node (lf 1368229) (lf 119856431841296) (lf 1368229) (lf 1368229)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 120956211920916) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1008911876090232856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 9150666036628746534988) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 107763145932836) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 117660831105052) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026805) (lf 1116998268757737500) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555816989) (lf 134149546344456) (lf 53332555816989) (lf 53332555816989)) (node (lf 1126034063100707004) (lf 108863597101106) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 51129237020685) (lf 107214866645050) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 123158187999296) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 103363488743436) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 9002893916859104002108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 134155988795496) (lf 13221601413)) (node (lf 837765199679471754) (lf 1116971880478834704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813011087502) (lf 9150566947541339553850) (lf 113813011087502) (lf 113813011087502)) (node (lf 141303419347177) (lf 108861583835156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112709673787525) (lf 117660831105059) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460787) (lf 119852807913496) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332287348809) (lf 9150593984532266614870) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259417176) (lf 8560262117887677497380) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 83418980840616371454885892) (lf 13423108168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559201) (lf 1117012562409111580) (lf 12953559201) (lf 12953559201)) (node (lf 1585337444088905816) (lf 8117459179931387346952) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 8658034801) (lf 108864268189756) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 112163272949836) (lf 1319067) (lf 1319067)) (node (lf 119310502125705) (lf 131955086458956) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 7969876222341210996748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 7748524331441874059332) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 8855365002464456196160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 8560262109091584475156) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 1335320) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 13690830876) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 7748299118475156291592) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255332443) (lf 107763280150566) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 102266661453876) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 111063962566726) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 136352529055828) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 134149814779916) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 8117513256112264724548) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 134153707094086) (lf 1597573)) (node (lf 10773348927598900822020) (lf 79170474573840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 918833285667848244) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 93468420816916) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 102816619602099) (lf 864791188308672536) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 1117002666804412488) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498548) (lf 103365099356196) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 720655664502898824) (lf 548892) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648923) (lf 1008906378532012060) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 8707628889501600137224) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248985277) (lf 8707755008982864412714) (lf 17248985277) (lf 17248985277))) (node (node (lf 12550627475) (lf 927848737702264884) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 113262180548666) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 7453223273088327909388) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 120960775323736) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 120960372670546) (lf 1409392645)) (node (lf 1351817) (lf 7084360451406527102992) (lf 1351817) (lf 1351817)) (node (lf 990904631520952460) (lf 7896107283534492270646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7231970434992514236436) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 927851479636181016) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 8855446074954330406990) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 9002893903664964468772) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 136350381572124) (lf 14161436819) (lf 14161436819)) (node (lf 1423172670715281460) (lf 1117002666804314140) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 53332555767885) (lf 8560136001704948105224) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056879) (lf 8707709977384637136946) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 900825489529700416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964745) (lf 113263120072776) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 115458116829196) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 115461338054716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 9002984000946279481426) (lf 7231862348606289805445)) (node (lf 8633913991695749628042) (lf 98959536390168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 900825484228100160) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 7748542319452104507412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112159850864778) (lf 13087408144) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915996881045) (lf 1008923970718318616) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 5460866824533992112136) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775456473) (lf 9003074047650059616292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12080816274) (lf 13691543628) (lf 12080816274) (lf 12080816274)) (node (lf 1597507) (lf 100067235512366) (lf 1597507) (lf 1597507)) (node (lf 1585337444088872992) (lf 111059801817096) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 8657969217) (lf 118759872987196) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 1080976073842098252) (lf 1269903) (lf 1269903)) (node (lf 128107668906121) (lf 123159127523406) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712081641) (lf 108861046964236) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 111063828348996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581231) (lf 13825064984) (lf 1581231) (lf 1581231)) (node (lf 48933972369477) (lf 1080969471202066496) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 9003001981259928535060) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 107214597963800) (lf 13892968591) (lf 13892968591)) (node (lf 1396180759362191382) (lf 14630469660) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1117015867454570696) (lf 8707529810309797806088) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056427) (lf 127554489745446) (lf 2056427) (lf 2056427))) (node (node (lf 963870385950048390) (lf 15033172035) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 113261777895476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 9002983960264349253640) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 129755660517446) (lf 3260675) (lf 3260675))) (node (node (lf 15101075617) (lf 1117010368419266646) (lf 15101075617) (lf 15101075617)) (node (lf 113813212455051) (lf 8265006131814288850990) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 8707836057283482812428) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 8117540277710028996676) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 9003056051943247773766) (lf 1597575)) (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625468941) (lf 981883680853753908) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 97866467393556) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3441009) (lf 2885804043) (lf 2885804043)) (node (lf 133603213615283) (lf 1008908577555300376) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400518164) (lf 8855365009061525962828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 115459727441956) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 107214597963804) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 900825483422728220) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 8707664918298619166728) (lf 138003407855771) (lf 138003407855771)) (node (lf 16443613405) (lf 9002920928561263624234) (lf 16443613405) (lf 16443613405))) (node (node (lf 14698373275) (lf 927848737836482614) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173319) (lf 131953878499386) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449944167) (lf 8707601870102859120652) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 129757136912476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 120960775323736) (lf 4630683653)) (node (lf 1400875) (lf 7896017190651223769104) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 7305793440084505690132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 1117002666804314136) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270019068054) (lf 1117010363385823316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440295513) (lf 9002920925262728740900) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29139004497941) (lf 12080930868) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559221) (lf 1117004865827602460) (lf 12953559221) (lf 12953559221)) (node (lf 12839366271999406669852) (lf 7969876220142187741192) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1720445434587955310) (lf 111062620389426) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 85837127663781805736230924) (lf 918844286085726280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 129754989428796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 8707854113463434182744) (lf 2617319431)) (node (lf 1360147563759878158) (lf 5637373976) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 63227757748243) (lf 7600977398250670227520) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 127553281785876) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 918841536031588368) (lf 3154255887) (lf 3154255887)) (node (lf 846776247694688404) (lf 1117015860944044056) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287332377) (lf 76974940848136) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 103365233573926) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 112161863598126) (lf 680003) (lf 680003)) (node (lf 1153045214430691488) (lf 115457848393736) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 2105569) (lf 111063828348996) (lf 2105569) (lf 2105569))) (node (node (lf 2214830105) (lf 1008919579315667022) (lf 2214830105) (lf 2214830105)) (node (lf 8560262138234951729288) (lf 16107044948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 7969903243938975268876) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 8707773037675025088580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174817455) (lf 15033171992) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045651) (lf 8855419045659984740416) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 7305658340891777351716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 18143082815497) (lf 112161125400600) (lf 18143082815497) (lf 18143082815497)) (node (lf 100617260679318) (lf 810743593928343580) (lf 100617260679318) (lf 100617260679318)) (node (lf 1117015867454570696) (lf 7231862342004387381256) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315707) (lf 103365502009386) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 16644333688) (lf 48929945329673) (lf 48929945329673)) (node (lf 918844288368394372) (lf 123157382692916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 129755928952906) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 7084369478396991160372) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 6272631656766815633428) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 8560280149878373056580) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 9003074065242245660740) (lf 90119)) (node (lf 1400995) (lf 864770297587499024) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 8265006135112823734324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639370194860933196) (lf 7305649324896429572116) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9731907719) (lf 3342691) (lf 9731907719) (lf 9731907719)) (node (lf 16174817425) (lf 864790088797028376) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076869) (lf 8855355999663247949896) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 93469494558756) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971768328) (lf 117658683621400) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 98961684070428) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 8707601867903835865096) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846332125) (lf 120957688315946) (lf 16846332125) (lf 16846332125))) (node (node (lf 10330573015638421438472) (lf 927848737299611694) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98530627489893313900199942) (lf 112162400469046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 1933420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3162439) (lf 127556905664586) (lf 1597587)) (node (lf 12282290311) (lf 113259361976336) (lf 12282290311) (lf 12282290311)) (node (lf 121509793849485) (lf 8855446060660679245876) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 1212436) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 105558753935384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 8855401037858544992332) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 103365099356196) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 112163272884252) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486385306) (lf 981890277923356700) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (node (lf 1153058959936815292) (lf 129753781469226) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 33537319477261) (lf 1080971125167358006) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466154191170060422) (lf 12885590080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 9002776796880513089548) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 107764756545596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 129757136912476) (lf 13221568645)) (node (lf 129205167055019) (lf 9150503874056812068880) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 8043699252721969889338) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 8560172037099036901396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11363716799950764785684) (lf 1008919572671741976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259515496) (lf 129753378816036) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83417800140907063963435012) (lf 13087752250) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1441222253865304096) (lf 123151745450012) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15101305037) (lf 7453376393276635529224) (lf 15101305037) (lf 15101305037)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 1080973872671359048) (lf 221199) (lf 221199)) (node (lf 128106595147973) (lf 117661435084876) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 7453367388276404027404) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 9002983988851651575868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 11677319192) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 9150503900445091135552) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 8560235087493820203028) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 12482723868) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 7231790284410349322248) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315186392) (lf 7305757421183091310630) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3691175955) (lf 1597524) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 134149546344456) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 127556503011396) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346521) (lf 131952334995540) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 120955675049996) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 129755526299716) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 120959567364166) (lf 1138821)) (node (lf 1315106070263537698) (lf 9663905808) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 42336231399437) (lf 7896107282434980642868) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 8560027921910960783380) (lf 15906726093) (lf 15906726093))) (node (node (lf 13490069641) (lf 3178861) (lf 13490069641) (lf 13490069641)) (node (lf 32439284424723) (lf 963869282075574296) (lf 32439284424723) (lf 32439284424723)) (node (lf 48933972254741) (lf 981894675970031688) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320629) (lf 6936777502612443775012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940489) (lf 136352529055768) (lf 9731940489) (lf 9731940489)) (node (lf 11585104750433446281242) (lf 864791188308672540) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696388745191309338) (lf 93467615510536) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846135485) (lf 7969876238833885413418) (lf 16846135485) (lf 16846135485))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 6107144219) (lf 6107144219)) (node (lf 118211393167559) (lf 105565599039546) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 127557442535506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 8707836091368343273546) (lf 1409359877)) (node (lf 11208532105) (lf 123154966773776) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 864791189650931766) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 127553281785876) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1080969471201902616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 981897974504915022) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 7969876235535350530084) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 119859854393372) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 927851479636181020) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 7231970428395444469768) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153055660864929980) (lf 1458226) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 108864268189756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 134156257230956) (lf 11074183301)) (node (lf 1053944579064422562) (lf 8855446040869469945872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130855776895118) (lf 8855446063959214129210) (lf 130855776895118) (lf 130855776895118)) (node (lf 16175177961) (lf 7969885233938512265236) (lf 16175177961) (lf 16175177961))) (node (node (lf 79174300680324) (lf 107212047581200) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 123151745450008) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 9150666042126304673878) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710125199448) (lf 8707836070477622345764) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 83418980840616371656237060) (lf 13422362691) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17248559293) (lf 1080987063388209180) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401323098144) (lf 8560181037701221892104) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 8658034785) (lf 111063291478076) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 963882483530252364) (lf 1319063) (lf 1319063)) (node (lf 128107668906181) (lf 136353133035596) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016103) (lf 8117450174931155845132) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 7969885260326791331908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 12885426200) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 963875879145603136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 8707836061681529323540) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 1597464) (lf 13892706443) (lf 13892706443)) (node (lf 1396146124410372118) (lf 13825064988) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136904298930391) (lf 7969660047360073564168) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332411) (lf 7969885243834116915238) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 14631067738) (lf 12282159239) (lf 12282159239)) (node (lf 46734412128261) (lf 105565196386356) (lf 46734412128261) (lf 46734412128261)) (node (lf 942115) (lf 8117540244724680163336) (lf 942115) (lf 942115)) (node (lf 3195139) (lf 1622086) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 136355548954736) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 7969939272735994298380) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 8560235113882099269700) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8560262136579375169606) (lf 1138823)) (node (lf 12148056197) (lf 1008885487810871312) (lf 12148056197) (lf 12148056197)) (node (lf 59929625468997) (lf 8043699249423435006004) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 93468420816916) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812045835) (lf 3342701) (lf 1812045835) (lf 1812045835)) (node (lf 100617462112403) (lf 900819985864507416) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 8265105225299742343240) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1597468) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 864793387331960860) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 97865662087176) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248919773) (lf 9002902914162754109482) (lf 17248919773) (lf 17248919773))) (node (node (lf 14698111123) (lf 878304194132918326) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 12482936890) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 127557845188696) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 127557442535506) (lf 2483134469)) (node (lf 1908901) (lf 7379508356586416799760) (lf 1908901) (lf 1908901)) (node (lf 1062962225558880396) (lf 7896125297933001785398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 103364025614356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 109956800512024) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116066455) (lf 9150593980134220103758) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 108862657576996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187765) (lf 112155823800348) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332555767837) (lf 7305793433487435923464) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 9002857882564526833714) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 981890282822516800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 13422461000) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 118756651761676) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 118759872987196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8560280157574954451026) (lf 1105927)) (node (lf 1433647) (lf 105557411463192) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 8265042170506912530496) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771))) (node (node (lf 112159649513604) (lf 878297594512916496) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702859460773) (lf 1080981565829988376) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882073) (lf 6051162634893771505672) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283625) (lf 7231889380094826070054) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 98966046916740) (lf 13690830915) (lf 98966046916740) (lf 98966046916740)) (node (lf 565315) (lf 102266258800686) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 7969903241739952013320) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657838145) (lf 127555966140476) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 113262784577614) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258756) (lf 131955220676686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145161) (lf 7969885229540465754124) (lf 16175145161) (lf 16175145161)) (node (lf 3309861) (lf 7748542345840383574084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 1433745) (lf 688152) (lf 1433745) (lf 1433745)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 9003074038853966594068) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 107214866432024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 15033171996) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 9002677715489687502856) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056411) (lf 129753513033766) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342661) (lf 12080283700) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 8560280116893024223240) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1654858) (lf 3285391) (lf 3285391))) (node (node (lf 123158188531856) (lf 1008926176385433690) (lf 123158188531856) (lf 123158188531856)) (node (lf 129207314784459) (lf 8855301942174068244526) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 9002983962463372509196) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 8560262135479863541828) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 9003074066341757288518) (lf 1204363)) (node (lf 10847144912192639614982) (lf 102264245534736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849541) (lf 1008905279020630068) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (node (lf 133602810945683) (lf 1116994970222805016) (lf 133602810945683) (lf 133602810945683)) (node (lf 1761367) (lf 9150512914241415659596) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 118758262374436) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 107214866432028) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 918839882200645660) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126020867820241098) (lf 103363220307976) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16443613373) (lf 115460130095146) (lf 16443613373) (lf 16443613373))) (node (node (lf 981886983751221386) (lf 107214598209590) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044231) (lf 136351925076026) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 6936723446222775697420) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 134155183489116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 127557845188696) (lf 4630814725)) (node (lf 58827831894059) (lf 8264952072126085890064) (lf 58827831894059) (lf 58827831894059)) (node (lf 1504262753983479878) (lf 8855446061760190873654) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1657386792662171752) (lf 107762072190996) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661720085) (lf 112155823800344) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 1008926169741606996) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 70926621122665) (lf 115459727441956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565801365684) (lf 113255335444508) (lf 105565801365684) (lf 105565801365684)) (node (lf 12839352759550854397980) (lf 8117450172732132589576) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105595) (lf 115460666966066) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 918844288233209928) (lf 270363) (lf 270363)) (node (lf 57730333745161) (lf 131954818023496) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 134149814779916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 134153036005436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 9003002018643323879512) (lf 4764803079)) (node (lf 1360147563759845390) (lf 117653515763736) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102158438002440724053245970) (lf 918839882737614912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 129752305074196) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675319574692) (lf 1117024657037197336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426865737) (lf 7969624018563054534664) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 107763280150566) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677910035) (lf 13826023502) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 113261375242286) (lf 1614019) (lf 1614019)) (node (lf 140752589652128) (lf 118756383326216) (lf 140752589652128) (lf 140752589652128)) (node (lf 2105537) (lf 1605700) (lf 2105537) (lf 2105537))) (node (node (lf 2214830097) (lf 1080977173353726030) (lf 2214830097) (lf 2214830097)) (node (lf 1044953874296258696) (lf 16643981396) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 8117477196528920117260) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 115461874925636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 16107044888) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 8855446067257749012544) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 91270471270436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035172900632860393480) (lf 112163272884248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135252212596902) (lf 1008901980485435420) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354476007624) (lf 7305649318299359805448) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054144109948558278664) (lf 16643981379) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 109964384813188) (lf 131953475846196) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925283) (lf 7231790286609372577804) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1720402) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 1117024662070427760) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 819754093865517108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722712141) (lf 6567779561946705330196) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359031) (lf 8707854102468317904964) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21640db91998382129a8cbc74f09b614dc8c3919583c61f0643e81b710361f028bcc1ef22f1464e0c986f12323115c286518f8df20c8a1bfc04706fd463627184db09922b528c5c6230c4216128c4c875116b22dc45a518783c614dc2a8518598ea31ec22b8c7ca307098412751819c963fec23c8ff2a2ff39d4800848320b145f63a087450e4911be33b846e973f2e7c57d517b8d620e5425f4fc19c763f042418fac88df04d42374cd18a6214dc66851798eae15448828348a2ef063c22b850aa2eb0d8c2fc8584973f2ec41978b9ea2e7012486150d5809a43521c0c41f070145c60298380a2df04ac238516d855e00a41228199064d16de2db85b30e950a461008290a2d70d94095846ea2d31be41925167a2ce35ac23c8d6ea2cf122c23f8d68a2cb17940ff90eaa1ff1d6c87f51638ebe0d4a859c36508dd2236446878b90de1e2a3f6d0b30fd9198606e825e8b4b169433082eb0ae2087c3be8886a2c31be4193515f8bf202cc129421984060b4410c515d8c5e18ac2c2515b83fe026412150178ece15827e7d0171fee0edc7e75017877a0ec480b4df989d6325a6efc4d709a2135464d4dcf9b6e05f46be4dc79b8e377c6e7840d1bf1377e6e38ddf081637426f0c3bd0b160dca6efc4111b8f37846ef84171b8d45663a2873f0dcd455e334866d06513ffe209840f1ffd4556334866d0645454e0ff80a10485453e101914e904721bc41151518f52052a3d5c86f0f55194e329864b0e95453e02582188f5b209440687aca29b04e4170514b828a06da8a4c4db0aa1220e075844e8fd31da40fa83528f431da42af469f8ebe1caa11ec1ed0ea6187406e830710e221dc46288a10f861fb446187a1113e451c12f8103020a1904321823d0b46017404c802d0bca161c12187eb0fd221bc458877911061f7c0058571043e059c34f81cb0e7a06243758326a28f187406e825ca28b1d4c2a951438b2617940ff809921ce09048a0d0ab0f9d44fe88e87590e9544de3b49136a27b05f4711513b84e602b407a8402a273028412047f7917a1fda89bc1f50ac144d60758114a26744cc2cb8593200d44ce759858f1d6944c68988fe70b2a413a898c58f0b223fa2897c785103944b60198370a2570d8403680f5075144a67f0841b1bc9449e0548400a24b23143f651238aa606d4890c8730f7723043dd511f8c8642cc420511d8dea1bcc2c2511b8a5a2f2206cc5f10c65035606a800f01b144660548402a22f445c7f391151fa9445e88b840f081a37aa88bd0290836376a0e3c1c70205445620a840d1b9141f607a907ca22702a420251119a72359420d8cdca21f443c7f384191bd5443e20b841d1b9144366f3904708363f8a885c5ed0c2544260f79103220f154c882c81710f321ec43c510383de0d2a880c6f103260c3a87fc6210e9543f633b8135055543ee33385850d4e1a52875c57121d6181a109c58d042543e62d38061071543de10890f5810222fe3e88785917e1e12374c6f90e951b9637487410dc943ce3ad8724a1e3224c3e950ef90ae23143d750ed883a181a875c88f117a21fa874c4970d11439e0fd8037042943962f18602a1c7010408780d2a1c31794301481f86e2181c40f88939162224a086c10d019d1dee411877b21bf1f5c10847778eee22ac34450dd8d6a05cc18050db8046003c1bf50d98b2a00f424c8374a1af160486ac42d0701193632686470e95434e33a8703055943462cb82c50429433e35a8173097943360f181cb0aa21f0c46288708f531f5444c87a8a197072c43188c10f8920de41b88bd0f1d432636886d70e950df6026837c819306b420e80c8a18f0614862c6cd11731edc43d88b882b71bdc290415582b600440aa50c3814e033a85fc6d50dba1d2a304c363217d181630485650c0943062f184110c0d42fe2fc80b3080542f61af83cf06fd42ee3808322a17315a42e250b7814e09841285099824e04940ec507d8c62113a397c63108a50dee1af837a8e5b1cb439f872e8fc70824169907c8efb1df43f1482d90de20b23f2d0990fc942d639e8643118642ce462889a904f22f441b476d8eda209a858c02d005e3602857c35f070142b62f285e31d0942ae45e87e4a153007c0ac50a7905220e284fc5e5213d213e3bb884ea14b16841c450a388560e02445c5c70ee31dc444548298ee220a2850c35f06fd427e4478606907b20f43f5509d8c0e426e41b9099917a223a3eec8bf0fb9425e018802d1b2d42560948158907b1dec41e47e78fba22fc3f35093846e3e123edc8bd0fb51fee3fd88b10fd142461018218a11f168c2e3508d8d3612a2845c12b02b1422643b908791421e82842c16d02e200a2841c16f02d600a23c0c0dd02091dfe30e875301ba07b42a9887110ee1e043bf88610f42227c2878103082a1902840c087011600a283fc4dd09b6131456c507d825219b41554f7ba0fa3d942078f7aa0fb104c20c8f5ca0f73d4479782b71f1141e6249847b1f2541de1d783bd0772352a108c1fb042141d61028575054608aa839c457139d3cc68398f31056e0b047464f319d4a0acc79850739d2a3cac15d8f5aa0e33cbc74d82b31ea141be035806f03b141b60248158a0d711d42438e64a0d341a4835802d006235ea835d06919c600dc66a5069805e00d401d8cd6a0cf419c6fa841920b9419e20d84171be5) (ReplayFast.packedGroup 6 0x21ca94dc34903724a663df8816a52f037c0815295a47e0dca949c07707b54a4642b88710aa94a3e27f84b8a51b19c435b528b8fda1902944c16303094a1e22183b30c854a16335916aa507421c3e4528184360c0a421c863108549fe44d8640a4834904082527da37e061a3bfc1930de21dfa93dc7410e8a1caa93cc60724ef1e6444b52758eba1be439552738d5a1d2a938c3e524df187c220526d8dfa0c94935c6710e9549a630f825ca4cf013c84852658b8e498e3b887d0a4c3205c92fc8790aa949763808326a4b71bdc2a1872aa273037430e9138a4b307548b05257831a0cbc0dc51d1a3a2040a92ac7670abd494e2f7824e906720cc43b525190b612a2927c07d02091e463b88790a20f07bc883524d83de0cac88351dda3ba1902925c555237e0612924c61d2445491e3b88890a48b0f8c22052238eaa488a921c75d0a8e4802920c7b30f3d48fe3ec8824a47b42242aa523ba24a1e6a91cc6f107ca143a91bc34723b6061291ad083060548ce0728442a4631c0c292522f827e0602916c4cd070a1a8c0b484a8a3d7186c8f5522b81be110c1db8642a4530374912522780920342912c34923ea040a911d1f92443477c320521f8f7a1ecc0c0521d90c21ee290dc19d0a4548663dd87c4a42f064c3788310a42b064c2875213838e06e2908c1650309483e30d8440a41b16e41d3520b83aa0452904c3f10a45481e2c99205a38a480e8788606a40307cc2af51ff87e241f28fec19d0e06148a8fdc38f089919163a484be8c7f191439a863ea3f307848fbc755069147d63d18816a3e71d5c1a451f1a24206e28f7c8790fe5441e3ab9107069147b600b8252a3d7037c22051e9a10e04128f3c89f0c85479605480d6a3c706e48908552a3c31bdc29151df903222928eed1d50aa9476e3db8816a3b30e141e051d78aa6475643c88a2a3a744b408251d190821e6a8e7c61f04bd4736082912d0c85472e4278820a393103c756519ba38e46668448104a307220443851818ef221c28b6c0ab0166113a031c06300ca07628a4c00b0f9544ee0e58884a273040c320912d8f4a2292891c6250ca9443e1c784bea21b037c08250ff826a19dc15650f7801a00640ac50ed841245b2874c5312335434602480ce903f0d5c40f477f8a561dfa85bc69b233116960fe85a4a14b078c8914fff86c644ea6f0c03121ed232e8d2918091931d3c8a440c9806a0322463c58f21d123162c790ec9187443c88648c1882a3ffa45ec0331bc122de37a90fe916308148c1438186c60e02455c357225922862f3913890f70d64852486f80764342109c1fb04250436020810c90cf081c85b420d83f60832121c1ff048509060ff8240903707ac3c0438b86b20e2a10fc1fd043d08760fe821c87db0d6c1f6420f83f6083a10ac1fb04290a4e100829286e30d5c1b8437586ae0dd222fc35d08bd0e1e1ac838687130d641c4438d86b20e323e3c81b0f8d206640d88188feb206c3fa47a590361e920e5c87b03951efe43d87be909321ec424483590f6219a3d1c87b0f45203643d88348f6f21ec3db47d9901a1f623ccc80d0f311e36406878c801721bc005486d90de21b23cbc86f0f2d21464378850913f228444f48479142211a419c8a110651fc645087f090ab22dc42a485b916e216a418c8b71061218e460886290a7230442948079182201a3fec8c10ff9220646288808ef323143bc4861918a218242bc8c510ad21064628840900b231440247ff918a1ffa44cc8991155202e44c880a907722c441d479391621e4a43fc8bd10fd1dae45e876a909b22f4426473d91921cf2443c8c70e792216465873c9103230c39e4571910215c243fc87f0ae11f3644385708f9722142b841cb8f96072a3e4c7c903951f1e3e681ca8f871f1c0e547798f86072a005c77900151dd63ba800a8ee71dcc005476f8ede002a3b5c76b00150fbe1ad83ee87d70d6c1f5446186ba1182835c48f20d5098e1038262a1470d7c85151ab83de46aa1bfc35f06fd43561af90d4a2e30d7c8b85175840e45d28b7c36522dd471e0f69144a2071d5c88151538bce454a893c363224d444e1b19112a1b30d5c86c51c58b26439a869c20921a544661b19118a1f30d6487c50d7809a435a1bec35f06f90936103824c84a3081c128424f840e093a1bcc35f06f1101e1b1840688030d8c20043ff86c60ffa235c36508d508ae102822a84a7081c12942a784120a9a155c209055511b61b2846c874f0d841d342af84120aba154c20905510ab610482ac84ab081c12a43a986c20ea21d2c36107490e861b083a087470d841d1440386c6100a202c363080911c61b28470a3670d848d9515f840e457a87ec20921f9470e02890aea38306048dfc8750f6722dc3d947c58f8a072a42fc87b10bd200645b8800a37b01ac0ec51bb86e646e641188ac84c7098c0558250a36f182c2c251b58336056a033c06700e60f72138c74b04e207628d9c0730b720ea28d8c2090df21bcc15751af81e203b401451ada242461a1b9c35706e546ae3ab8550a353462c32a51a5a34a11dc248848d1c81469e19791a2a34b469424284811c85469673184991fd511be1b2846ea34714dc8bc51a183c20cbc8cfc18d036d46762428feca3331d3c8c9845710c2218c46288c110e221648cc9148a33706348c9845710c2218c46288c10f72)) (q (ReplayFast.packedGroup 6 0x1ba240ec81d0b89507609790b2a417073490548518f5621440a584d708bd506e030821ca78f026c20993c6a8330a4c3fd915aa82f15b423054158b5a0e9286fc79721bd504e189915ea70f011c028938719d550263a48654a70f50240238053270e3402a08c6f70a3d22b63d588ad0d114e1e0159386a71717bc3095387a70e0b149c553878b2e0b149c3540f8b1a0842a06c5ed0805502e2fc8404a813011c6b3471b8e361d2a090c09b082a031204bc35d0242025c3b5540789fe1aa427b5203a4060842a02c5a300ba0872a01c3130559500615d8e1ca7f3026c2f193f8a7ff16841db805f07114ff637c8726a7f7168c96c47dd8b420edc2e3476f8fba1dba9fcc41507d94fde05880b3064d4bfe35a92fea13b026c2f18415213a0fb29fac0370062336a9f4c12305660a4c9f48214a7e70b4c97153f18cd64fbe288916ea7db16649f5c03f04294fa63fb87cea7cf1de4407529b83c24a6a9f2c65d0d114d0e9a1814ca7bf048c9ef53e38b3200fc10853e18ef60dd29efc66508c14f769c08884a7b705f404148bb903222ea9ecc75127af1b2445d881906954f563a8834aa7a701249e8c12b02a51df63be8824a79f1f6c10e537780824dda9e6c011003e03429e5c011003e035a9c3c65b090a4e1a9bad375115d4f2632d8688a6f710a49bd53c78a060fba9e2d0f10c054f0e1db939ca783180c8e8d1d1112d4d4e1849352a77f16842e25277818e49dc86053bd801a42823f5c7eb0f2e4d3a9ddc66b21654ee636d85daa76f00cc1b9912f01014ed616d9090a7671e2c9ce53b190021f0a9d7c6930dc12176423885ca75b048c3b553ab8ae6184a9d4c129055d4e9e0b29031274b22e40c053a3a6621fb433053a18bda44629cfc51108d54e7602f80828bff17fc43f539b85520a9c2ba801904554e6604c80c4a72f1dc42e251d18fb2084243dc033076e1f5c41188ab083610342d083b700be1f3c3eb87d10eda1e2c3b8887b010602042e281e501be18dc8e848c7a672231a9cac00d06f54e4e8599391802242ba92fd25f10054b863ff92e0a71f0b8c39082dca71b08ac00690aea717165c10a53898b1a499410953878eee1f529c2c597057608529c1c23307bd22fe45f8210a70303940e5537f90521dba9bec5b900e608aa9bdc5ed22254de62c9821521e243029bbc091002e03429bac7d904294dce301889726e31f64107536fa53206da9b6c7d70f2e031a9b5c069074d4da605085e707dd4d9e40187b703014d963ea936391321a0a9b0c42f215d4d7e1e78378a6bb04d433b82aea6b7013485750bd80a242f29acc8930c0d18064498600a6af08349a5d34b01894d56217837aa6a7000c00282430ff60a4a9a8c66d05514d3e04c80c6a69b0c248adc5e522b54d2e3c987d2a693029c126534788560de29a2c3b70b42017c1c553438f5208529a0c4ab22d54cfe25583cb267b16b41d3533b87a20dfa99cc8990fa94cde1e9837ea66b197434353338cd645ba998c61d0c814c2626b9308a65f1ffc40752258eaa07ac912532d8aea0e94995c467098149ae33a926aa653389c7c482c51d354c9e01d820ca64b1d9c90053238c3a190a937c0e524dd4b360f680df259a155239ac0df10ba215c423887108861cd4985532181064c7e45f8214a63b16f41ed531b833a1c0c29053198ec61b8a98bc0e701d200a2951c75d254547d68fa834a8f4307d43d053158d660c12989c3e520494c460f98560a61f2064881530d8eae4c2a94bc1ed252d4c2e0f68554a613059434d84a6900f201c44347cd8fb21f32983c12f00514c168418029052e0c028f8c61b0c8137e60f1818f0a5a47c42a842f582c61a7417a4cb989ae138c65c4ddf9bbe2b7455d84d315a9377e6ef8df919994bee5f68bbd09d629f297bd2f715a6136455e4ad995b24bea981c1af03623612980c17303b12b662738ad8a5ff05cc260524b83d2492a97ec1e903094bee97d8c9909d22ae297dc4cf09a22af256cc4e5099a2b62818c69b0d912e260b1816517113f6e6e388c11fb6106c818412f826604bc0ec5067a0ce3fd297cc4e709ba325297bc4e509b62ada97ac04302a530de0b18165186d4bce53b853714a14a2603e9288a5e3088413952af84a218a495752ef8c6203d422852eda3721a02963c169258d4bae1679266a5d3029c97352b7a56e0dc2973c5ef04a147ce0f791f2a5cb1bc490a52e38cda1a52970c80f06954b7e0c78531229549fe440927ea427077c3d187bf24254b768448102a5074a0c08152db8082033a8c0c4d102ca46042aa52d3a5a6065c15352d980ba087a96bc07d03094b4e87e92d30551487e90f81bca5ab0ab486986770a414b4e33a8520a5a3010c04852cf82d60bf2966c4412597211c43b52c982e612fa963c6a305e50fe61fc819b0a454a1e30d879b0f4621044519286a5870fc49615251a4a22112962c19703b14b0e39f87430a46075422752c180ba168c8a452bf831e143295ec1d50a454aee121805d00161faa95cc83b0ee54ade2e3881d8ee2207295ac0b304a13f1e7e38e3909323ea2959c04706f54ac63d9881306954abe2fc844ea4131bdc90452ad8726113293ec1e309ba04fc93e9186a5571eec0dc52a98af61a52022c04521214a9e42d8874a3a3474422052a58dea094a951c5470abd4a860e68352a53f04fc0da529d90c6) (q (ReplayFast.packedGroup 6 0x58c8635541814a02a4a499513089954fe0ce819508e154f601894c1076e017c87a553b82e60c0aa9cc4ef0dcd4f3e9e787ceaa6f0064048480d901a228aa9ac4e7261506fe01f81be8c0318043e9541b8b4e506aa99c1cf097d54c60e78560aa5f3d7c69283b11edd54b61da9010aa2304c4a8841c1825e11c20dfc77b294106ee01b90df2731061e0dd81bf0379060e0c381c1030507160e281b6aa570b14667552990020bca667c49927d52b7e6698adf09a2333aa93c195210154963a89236a8070b34a014d2b9f4234ac1de8f68a46f079c91b5523814a033aa6fc74f29bd4a4622b9290aa431514392551f9af22b7c66484dd19a554765588c812a37137463b5519833a0ca2862c69d218a4a22a8bc05d225d53e63a881e729f141de1a388bb0d99302660494ff184d35e66bc8adb09b62b426bcc4e909c633126b8cd7120ee34f26a9cd531af20ebc6a25515a1661482a89c07109660e9aa88c31505594bde97c92f6aa1f07a4274869d02c61d3c2aa88752a1b1ecc40088b505e6060415e86c8aa1713a46fc55098e8e1d0c2a38724aa0f1a740b1913aaa0b1d3c0f484e90aa9038e00680e29d333a5c74c8cfa8fcf1034455421d8fce0872a81c7e1105a43e2a80c415088153fe0f794e8a997003ca6554fd876244baa7dc4d721f153e617a932f068d3a661d88e98906720cc2aa54f78eda0e2aa69c74d29a553d60178cfc86330c6412954ed83ce53b2a79d1c10aa953c61c284a8a9df050c0c054ed89d253a2a75c54317d153a63ab926123e5539e4468080a9cb017c89751838de2460a852c18d2149538e00f80cea9c34a445bc521f83ba487aa6fc4e528a351442aa54dd84420c0aa6dc14315e1536634e86cca25f00cc040912f1155535e8c48554a9ab109c88c54d38d3a534631d86cd116a2272a67c877113e18eaa66c26d0c65532e00b8090a99304b415554c78082034a925c1652495531603483a4903b04c41554371903a0dc2a5bc0af04a1529e00c82ae8eeb08043ba53738b264dca9f4c66527d14e9e26b93a6a30307a48c0481f8b22207aa4cc6ad296d51e6294947890f7164443d53a38c3a4e8a944c1e5251148a60f59228a16f133c85b54978b52529a8c6d499292d24260f1890895bb463456e52dd83da4b729f5c59927d5530e08792daa523133c948544d80725132a5fc33d15d14be627492f8a4e303949385239832648e28bbc53122ed52862cc94be82df05bca5054c18062503a9fac03f27e94cae356932aa413151490448bd86ae22f2450c1ff114121be0fd886ea97f00fc1b854bd809a108c8f254bb8bca0902a5cc511080952de2c18581210a00a41cb84bea96b0fd4077844ca967010c1e490a0a5931ad496454b18b5216ac3a542f38d3a0bcaa57c5532596110aa56c5770bb552ae03883a2a65b00640b6932ca95317c420354a78bd21612a52c5b10749528e03681d8a943089c1814a09941213642738a0aa93f13642738ac49413282426e8a44a93b5274a4f9499076e3f92a4fd4971a715276a4e94971a6d5276a4c8fcaa93704749a15401a8020ae41628f46a80350047305499877a0ec480854979ac60ebc6a45495a4d60ab2a49c0eb03b152460f38180a91f08141b085b9223924262968550920f241c4848584a91b07840f581e7140151ce2679472a917137429b8e6aa0ff41fca458c05027a2a9aa45c145027e2a1a83fca571602050c5914ccd88ae14c47324adda0fe2b7483f84cb199948ae30d80df102e20543d18849113e48ac08254898c521612961c54107e24b0c2af81cd03a2148c3a3844ea5bb037496e91c6a2131d5c884548781be186c221476983ea1da42ae54858162145c20253eb807e4faaa41c0a704a552063a187470e4951fe3ac86dea8fb1be414a833b064a074c17e547b8c3650caa3cc4c523264a742a7547783c606daa3ac1e30371495e0f09256a8e71d3c8185391a72211b2948c74f03d24a44984534380764d0a6fcc74f1bf1505e2819417278d45060fd886f22822282a34c05328d151c61d590a0a8df1214343546d814e0942417c78d105d4c86018805d264150bea36942f152151b626784e9151d4d560269354a8d701348505469878a4282a33d1db068d519616b872aa8c7007c0078152a8c301746f0545f904e4fe2a0cc3092831517616d82d50e4d516e34e8880a8b3168c2e254578bde094a9efc1ef247b1d5c1a59105235522a642484408f27037c0f681a9a47a041207ec1a901fa1e4c061488b911622a23bac35b27be048c3ba4cc38a06330aa2ac0370421439e2c690e6a7bf140c9ef545385ae42429b0c66d02520b4c15647938f260202427c04d26c11dd64278774a8a346243664cb989d232e2a27c42b238551362078374a89715d415553eb86ea48fc9f55449816617e420354478cda0ab2071c017019d038607080e30ed5511600b8406a8870c4c19f53e1807e4f82a20c00f080d50fe1808303053250f61148584a4d3039493453b5809e4ed2a1dc1e3287347542a947938f261e1aa1bc7550c3607aca1ad1e7069550ce3a991c723ab475432154318eaa0d128f3d1e71029021645f8084a85f135c611542d825611b2a15c65d10430dcc3bbc777104150a616a9266a84f17b41ff542580d20e8aa11c703033a0c9a906c0732419508619d9168a83f1d8437346e98eb6) (ReplayFast.packedGroup 6 0x19e2ac5c7470e92562ab2acf891c4e0b0c7a85653a4c6083ab28c3af277d593e70680371b0959168418749060a59140ec564d82c65492aa1c12d2a85592e7d08dbb08363d9aa93c1992a4d592627f8f80906720cc1e05647807e00ec7215645841204c484056438af215fc31956418ea20d1aa72c36129c90bbe0b182ee95bf2b7cb21964115b5590e27484d7199559062678ad6ac7f12ac1ed563d8b620ea2b1dc38f09f1575e33682aaa9cb0d8caeb907781d61132806caa9154a2a644dc8aaa9f8b1d4483b4fab81d201d27b8c02d005e3612693cf791f323d8c7b88d270b221034a724ddf9a06355c6b98d3d0b26377a037c06f2c3d3bbe02f805d1ddd357e6af900d076e40fa7d4c1ef03c607a452b4d3582de4c12697cd3507720efc6974d359f560eec69a4d339f8a3ea41de8d32ac73138c26b8c8cac6f2adc55c84c9157909562f98254ac6b357c7f083b1201958ce6af8fe1077a40fab18d2c915b158be2d883a0ac5b07cc2ae562b827e31d2b14cf5b1c420af4795559982ca4e02a49c19f2925542e03994a48ffb1ff44084ddf881a06fa56ccad91bbd30d60b28163186926eead6959893731a6cae549b791f226e449089bb2a1626dab13caad03ba2ca2b12c58b225d31360c7818d1899588e6928f871ebe3dbc7bb805f07621034b10c591225d4c1e3a4807509820d9498355d78aee575ab0fc7470e86584280dc5f1080535de2e18d7720360ec47fe561d814a028c0ec561b809a033ab0cc131062a0a9ab0bc06d0749497e34d838524be12a2b0ac5f304a1584e05781d8ac2316dc1155465a8ca1c92874c69b21d12b2e2678acaac1f29840a28a90ab0f0a54a108ca783a60c0264ecc87193a329cac38c38ac1b003400b80d6a5f34be466384e11935582e02480d7003e054ab04c4e909c631caaf0d5e10f5d581e231851eac0b1844a845603831e072a8c1d18312115806296818f219957fe2f9824ea56b17cc95a55fd90be205a90fc13f0a76487aadbc1650d3656da032c06502e956de27195b6abf7077491755f98096430aafbc3d1086557d63a387430e4e10c4394550d8d2219e28cbc13f232d22ce0b1869d2a190bce17988030ffe21e43db88b31192060424b86c8abe756ac26044d989ba136453855f192a225342c255ef9092205aaf6c339173957ae4209232abd30e142aa92cb2465579e00d83a4abcb118c33c55e3a8461522af0c18f0ef1577e2ba857b0c65572e91c86f12b9507160ee81c5068d57765d28ba307ca2eaa0e2c813102e1ecc3df81c4a74b058c34e93a4aba3073c25e55a7ab4e2b8c1978b6cab4f0ccc1968ae6a96f0c8ca5b8324aa53066412847c3aa521f0aacbc7470e920a8cae88304a7bb058c34e93dcaa8f565c540954717d9565eacb95a717b5576e0b191c0abb304fc1b48e3eabaf15f431955d5831a0cc48a555d389e64c42ae8c1d30651573e102820905fd57362f9946c838b07140c055cb90c6221aae4c5a90bb5571e2f48612ab8b00c487a94c0a91318b4a4455c3a37e05faae0ca77098e29e2adfc0150046035a727ce431c9e0ec467755bda132054a45cc8b9292156e6adc8bc1150213845ef55b9ab7213ac2718bb6ab77170c1b48e46ab7329c426f8a76a25344a47cc55b7828619fc9d255b1844256c2adac5c329b156ce0248152ab630a6417f55af897a12e40b883a4ab5b0d941b084b8ab5708241b286770b0956a62ec86e6ab4f565caa38a76ab4b23b44778584930325f44c0858492ef25cc4bb8584ab470a6418052c78d4605a43a3874910b6200496351c189ba07a409f91c1230d2f965f284d3098e2f7a5f2cbd909be2f92ad0c4e717b5567e06f91d8ab3b51d4534959b94ee05145285599a10a12fa963c4a7258e11541458678ab2f138c26d8a7c8d9f19ac34a46cb8d9e1ccc36555958a8a148a890d1210a9d564e20e8dccaacb12fcab284b8ab2302ac128558fa07e3f841d7900c908748e44219270ab1b2ecc5c88bb524722eeaac5c52503a61302ac4c143027e2bf2abcc1e902c655e2ac3c0e523b305a48ec558582ca48da8ecc3850d464762ac1cf851ede0ebc7af558190aa12729d2d3a50d9155fe189824eaafb1d3c2aa557b817e2baa07bc01f003203daabcd1c10a9d55de14a90dc9e1b3c941de8f0caaeb05cc182557383ea4a8aab8c7230f41536eab894db161955c609e813f1841536e0a18b48a8eb51d4a6d8ae2a8eb04f409f8b76a32b46542a95401a8023b2470582bd1d2144868909474aadf017c9a2882f905e0202a69c5c329a555b609e8180aad71d0c3a486e0aad30ce419e82aca4a3540ca0d51d9a4a2110a406c457094d18ee3a685c309a618ec40691d8aacf07a4a67556582da11c2736ce431c9e0ebc736555789d60594aab5563852a5082ab0c2952842074c182555f82c60bcaaaec4ab0a49556e291851f032e42ca852c13f2149552e2e181ef2a953f3e3a78fceaab3476ca485557870a42327e7c1e91f9d55563a98554aaa7058c0c055518ea61532aa7c5c32a9555362a18522a63f46cc1ed525f8392110a7e7c2f509d2497a6b8cfcf1ae101fe98f807eaa971394a674cbb89a232eaaa4c03f06e9316e27384e918b5533e3a994cf0aa9551e26e84e917bd02160188084aa8b0e3c319546783ce04f419994670305550e09881d8aa8303acaa050c78d3a)))) (q (q (ReplayFast.packedGroup 6 0x1d3431e889d116a5824a6c52c78b7a17f43a186150e92572434986e309864b1c7d494d3299e2abaa69c615098616f42fe9567175d4b1e9218bac98774b1c44e4c2b86760a74a9447c1ad12490c13b828529ca19f414085e90e8e32f4615808f187648f461e842f0842482c29194d318ee2ac46418b2d1902581c62684dd027e14dc0f487530f821542a69c5e904ee0a14b448c2b011e32f49218c3b29ca48f433e828129a6553cb048aa789b62a9aaa7c74f0bd2490c65e8c3d084230ec3a3842f2416148c30a954f14ae2a5454c8aab0d3a460aaa7c74f1f5217f430a91dd18e9534eb4492430cfa0a045d64c2b997a5a2492182850cfa0a042fe86151856316e5588c83190207a462d95da98575a2492182850cfa0a042fe86152d02534c7d4874f2cc231d4aa78c2b163a058c8e08c5498eb1d3c63a5681acd2295c55681e32cc1576e3a991dca91704fca454b21924252245904c3b8e4630eaa69cc7f1862534c62b4c7598662cacaed8c74acd313a42758c56acc32abcaa78aa0a357077494f4acba87e34d40e980b493cf2b3457b467d850a5a0414085fd0c2a19f44f38acb0b7a176497c8815113e2fbc588c7550c792b2e2f48277050a279c047867d2d0232f48d58b11159548f63a38743067648f2b03ccbd0e8e1d0c1958b9f247b1ca4a94829d05a208242c292378b6e08ea8d5ccbd17d938860be8e20997b1d0c3a493ae9623130c1ef91e315ba2b4e65e84d115a5279e4f384c3050a1d0c3a48b112b92334e34986e296231d2414289e7098619f4b4082810bfa1d0c30a86e725f2205444f92f719a5279e140968116865a2413b828529ca17a42fe87470e8618543a48acb0b7a16a4ae482370c661a4c3718b110e520cac6278beb22f22be48d1852d0e8e13dc4f38cc1292e3c161f89606989f1d5431e8c29a3be47da588c5bd0bfa1854293872305be0b941048139292e0a7491e8b1096270cbc5ce4b1195ee2b34588875517d52c461a48817102a1efc44f91a10c7a313a566c32f17352b2e142867d05025a045a187430e922b343708aca959b2d0c3498acba5f2205c43c968517d92aee65c8aca8cfb1d242f48277050a5394b448abb011e1e2433e96810d72551a3c4d43f2b9e5a44b45467d95761d44140968116865a2414285fd0c2a30a4195833b0e460d2440a889f0cfa16f4b30863d171919f6142808f05022d0c13b875106560d24407881710f2204c45a87b307561ae42f482b101f21d1c30a8c3d085e108490585230cfa46ac588869d29b21b2444085890cb21e2452891a312122b323c4c75102c61e2491b802f030119f62f486b9187a10bc3a8832b0692204c3d98817049e102407c95b514fa2bdc5ed813f0cfa2c4c7158db71e0a0b540dd8e9e98532aec04782812d022d0cb448277050a53942f487470e861854b4b85a9046e18cc0758c290e521a44a4b8013004a0824b344c298b7a0eac3a884090bfa149c38e842b084a0b7c22682090796161414e9699235645e443a8877116a227ca6c863d2d1a30a2b4cd5b51ec63a7c2ca81bead2f1ae45a185e90e8e1d0c61d87290cf630f421784212416148cb4ad5b50ea20d2c4098817116a21e436491ab0d3a2c42adacb8b27af1d4434e93d6987b0f6c1f091e309f130ee38e842b2b6a0f82565cacb159d1e263a894f902c648dc0c0805d092e020434488990f112c4e35c85e90e8e13e48f183db085e1084905852315ee2f6c53e813f153a5244298816318792c465888909230e30ea588cb110a522c4aadac5e90e8e1d0c394842b09f2478c1ed4abb8ea20a04b408b4306961ae414287512d0217f430a8815113e2aec35c82852d0209dca7285e90e9256d4a1e969389fa3e02b48c0cb019a420aa1fd5cf287d50f6ae781732a76568ca1e55b585025a045a195b50ea24982adac2852d02204c45a95b4ad1f067c0ec568d865e2b92a94d18f2a5245a2b2dc749210a4c1c0ec84bd0b6204cc319965b00512a763a881c515395a2e0e781d702295a262f49687850a184ab42c7570aa94be65a192f899a759c466952f986961d545f74d7986020bfc0e7823102292aee6bc92f725f218f42e18abaad070cbc5364a9d90f21efc2a88a9d23422982adac75117162ef4ada8beaad030a142f492430c2559c63aa8640989729c409f8bb6969b0d841af83d896873ea40f381e114c12cf63a381952a860ca254fd543055d29960f381e114c906f692b81bd153e04fc6254b1b906a1efcb388b4316362cf491c8b4cace331340dc564581165912aa2c4c32ce131465a8925718a151ce2078f76a3c716c4aa2481d864e20741914fdd8e9e133ca6b94729fb717c42c24dc783da478a460cdc71fb6230420e84191fb9478e05f853923c559fe5f28d70acfb151c21d567b91761b2ab3cc4eb251159de87f92feaceb018410f5673a2f616127acc38f09813d3e7a58f59081a3d3ab38c9bb15b159be29795caa06322ec818566d857e3982509c1e703ba284ab35cf850d823e22795ce211e560ae474a566982a60b728ded543005101be03791bd045551463a7869b099e5142b33c13508e159962a18724acc73fa480a83b11acd329e14a8ca7064954cea998560acc31a747e2565f80820242b2ec1cd0abd596e079908507370e6c03a48bf917e020a97cd2f725f213ac2718c90acb3073c18156578532) (ReplayFast.packedGroup 6 0x56f463e8b270656316c40b887921021c9433d82cd05fe43a45de8bed11861b2a874cab12d0942061958ab10a4e45e497d8bbc964f1d1c3a1872b0a4e2c9a65ccc4515d931f63a3874306761c9c39582dd0d221524104942329121824a528c64966b035c11c8113021e08d4047808b046201dc1428277050218ec3a187492622157c1bd95bd098613ec2a1953b18fa32e4195872105c608241459543153e4204aef8b35174652fc5d38ba117622ebc537813f2b752cd63a1855f0a4e2cd45e68bc515da29cc852c755038b04fc0e24b35a1d218548528b34a1d329c45c2964d178142960f090a517be576454050a58ea20d244078815100a227c9308e5597d244045ce4b35a22e02c422281d902ba560c52c9525166932e63a387430e4e0b743488a9e98fb035c31d808f0e86044c04595bd06f608e40878235010e1d1c19d872705ba1a4410495432912549c84094a5064e02cc632d1171537560c5d940d7850a0a0454d80d706560cec54e8bad188f0cec1958c64953b2d0c62d881710f22a7463e8c470a7214d45784c478eae15546238537179e53b455f4c7d97962bdc29d8bda953b441c62d881716862bdcaa38a9d17d9319653794bf174e2ec45c7818d232d2c9614082850a4e316c40b8b43164a45e457b8a9d94fa2f6c09f8a9c98c72f3c2748a729637079c55540d78e8e1d0c31d87270cf61cac54d828504ee0a042a48b1b01ae318c54cd51d2c122a62631cbb1175e1d345d185270c2a31266288ae918922eb45d38a6f0aa2477409f887508365602628cfa92c4d31265748bad174e2e3c8528a6e81af2a6caa380d6988f2cec59b84dd14b5240e65c8902988b0cbc5c940d7850a2a6c31d827701ae1d0c3a3872b0a4e1c9c2a48b1b164d31066f290411e423b042c981ba964f2c9c5668fb681af035c54d8b1f18892c9e8848af6963f0a0413b82850e8618ec3a3872b0a4e1c9c2a48b1b09862c9407c920b163d2c965cf917917d92c7e3a387430e4e13e424f84c316861cac2a48b1b0a4e19ec1d58b1f078a42bc0158aa31ede55bc6924b1f898613e458f8b25159a45e4ada4b258e8e1d24a9d943d046617c4aae83da963f2a8c57685bd187a17c488b4b1b8d221d1c3a187492846561c0ce9421040e58542f982d12912005c319961f296208ea06bc7470e8618ec393872b1536152429386910cf63114142827705021d2405b81112b9a035c86a960d2c16508ca448b1b07c20f6411982372c7a54ec54f82dc96372d0c26184f916364be45cf881722f21efc6284b1b89862c6c566875122f24a6c9eb818926022e2a566d10915992c6e2618aa30b7a58fc7bf91091c4e3d7c2418b4695471d44b3d834a953731141428277050218ec07c87430c2a07cc98884ed022a157c261960d2c1602dc293854301ae487c54d8c4706560cec39092c72bbe449cb1e8bb121aa0f6c11b82e305162abc3a68b171636317c5518c4118c6318409f90e896371d3480681dd1756063c0dc87b9100a44045c74aaf98ca31b463e9185155e0f9472a4b178c2a2c8458b8b27163e26e45924a9ba43e035c29380b72c1658342618749188e0cac19d8721258e577cb1e90d507b616f4119823705c62a7c181815d1536299458d881723ee2fba54dc75115363122963c629222611341e5948915960b2414c961f0475487e097846c9893294457981e70d363f12623c0d72c1a1d1c3a187270d224354a4491272c7a588a54dd29b031e06346238c49243e2a6a589cb1315f1035e009802101ad31166228f0515624b1a63bcc7717614bee30a832b22f2316c40a8bed113e1d449308beaa5ef55542e191d4a58f31147829648a4c3170c3214f0583e6045261cd6372c7232542658c988d971d441a28813116a1b2c36485c30d3a30e2641c7490b6256bcb174c45988a320627f8c7f95623e0263acbb118ea2e8263bd669154259a42728aac98eb2ebc2e1903e98b72d0cb2092f8988b09dcae68111050a0a0431d87430e924c442af84fb0a4e150cb068c450e421a441be95c9038231d4a52949d0982074c8b08ba1177e1d5462d834b102e20d4ac64c758c52534c62c4c45ac1a1d0c2af854326221d1c393832b06763164ae4837d294a52745d08527016e311462dc1e703c22962622c343102e1efc58d875115d64a6c92b818f18893166314862d2226550422680d72a260044a494c3b9cca12047224aaf955e58ac5954c2f831e14b4a3b4bf780be5892596c5992a2d2c3e2c681ba95971d1c3a4950c95634bdc97d4aab8eaa0d2a553c599037d2a665538aac85e31a741784a9589f2562c2a448f9a4c2440a3e0c12902a519f61028203047518f62d985848c775a249218277050a539433e82810bd217f430a87490c7a561ca1e943f2b9e1e2412781cf03ae5a4403b82310116023c11c9645159632f41fa8c5b15b218ec7d4874f23ba2fdc62c8c7b2bd231b231dcc7f18ae31e431d8c6a8c7b5a249218277050a539433e82810f824b1c2ec8c810c7a23e45538ab091f313a4a8d463d8bd216a431994d30b7a17f43a38615161e2ac455788f914ae2a5454c874f0d3a525c8c1863d0d2230ec5558aa90a8a3c12587c61518ea1d4c31e889d114622d443c8b0f230e31dca6c8c2e961f2cb4a6c8b0e98eb31d464154d3867654a46158209291132062de85fd0c2a31fc6408aad1862)) (q (ReplayFast.packedGroup 6 0x44406695bd29ca0b8c1049543210a5a3a074c0d7248603a404784fe8c7b00ec673451b8b2608520dcc7470e865172074c28504ee18ec06b924308120ac407c874909fe13e41d5849f29ca06e4b4580e9046616a411b83cb079e130421d84370a8a17c406c95ab087a534caff938f27a24ccc01583871546119428d893519f206fc686451b99b606fc66b4465966a119449a8ed728c23a02232cda128c236421c3c3871a0e34546a18ce10b3206ea1c3c117037a017c4178386837b3c5475c901f0b2e06ea08bcdd91b3a37ec6e8805f0b2e44ba074c0d70c76490c27f81b92d1609dc14294e509f2127c1d5840901f21d240de8377078a130431e80e701d203acb0a9643262e045c232812b295234d4b0f882b0a3518f69058277050a539431d80d7081203e43a493d10c7a113421c87852bbe1514b3384711af2508408b80192bfe587c415c82b0b0e26dc66e8d0f126a00d46754b21806a24d24dbc9b7216255ba4dbc5871baa00b478989358bca026493c80c4905720ac6ad8d1519ea33846858d5106b6026c0ff803500c24dfc87c482b9eea55bc016802f1b0d18f63a387430be20e043928acd0d2208ec102863c8f0b0a1413b80f90e92113421c95df0a8a11c4b3380191af2587c28dcd291ee6017c6f4802d01021e0c3b690f91de906f661e85f1086d06e613b828501ae18ec92184ff29ca13e414084c301f2032c0848111019a06f4b219085037208cc1e59306837313e4b21908503b2577cade95cd016e127c27f83ab08120ac43a3874903724c1c26083db0b6608b40e084650a3610b469a86330a02486c15780290bba015c49a89b70b0e1e1459085a107164d644154b219a9a33a467f8d47154b00ec9bc47858f0a55bc9a28003006200bc4158e0910760fba3c2c785006200bc703478581021e143e882131d6d26de5528d4f1a26346c6798d591a0a0d644db4aa59ee62a94018802f1c1d2a9604087830f0a1db43e8838b0ac6085476249359f4224d46ad8d071a2a347467a835b136f02841f781fb023a00ec95c49359eea55bc018802f1c2106e627c9643210a07640c48b1709fe130c1c185b1072e0f1406c802908662cf49628527126a0cac4db861515d206e489087b918d657ac5fa4aa38b2244ca4dbcb1718b645e440b87bf03722bda49ad6430e8e1d0c3a487270cf634d47a895df162e18545cf8935175e2eb43a6855110e221cc42087bb136e48cc5ac49b798d22a9494f8b20926b2c5cb4a41bd8502035c9218b17021202dc13b828529ca18ec3a387430c5218b41c7844d08460fc42138c3d0e561c942de832b067619ec3488585136e316c40b87bf154624d44f58cd103792cd62c8803311565884412805f00ba1f6410a8e7c96570cbc4d94b25990a2acc2718c88937326e45d04b1f97ca30e258bcb4318a11b2e3a387430d961c9a566c7470e865192365c6912911035e1428277050218ec06b8cbd0b7a08cc11c85a9046e17643654a9d8ea64752365c7430e8e1a4c39285270e4e0cac3a486e3098618543658a9d22f22bdc5578bea953b149c6288bad175e1d4c8ea85508d971d1c3a186930e4e0cec392832b0e921b8c261861503e613bc2a186cb06f2036454e81152d16036c1818acd222e31746308c5323b230b2566d11715da2abc64e8bfa953b577c0f985270c2a1d24084960b05c60a2c54f830302ba2a745748ba717422e8caec8a6e953b2a740f08b99155f1d548f391f8953b2bbc5738af515da294457080e5032648e40f390ca93732bac1978b90900f080c10b802881af0a1413b94e501ad1b2e07581f30a86316408a40d78e8e035c0ea827701ce58545938285050218ec40386cb17462ba44dc853b0a7231ca4dccbaf0e8e1d0c30a8bad1762311c3a787270cf6551c62446cb81ae042c13b828501d6075407380e902121b2c40387472c2a2c9caef901b050218ec54e89b9155e1524b1e852527260f62557c80701ae0754073874704ee58545938285050218ec55789b98e8e1d0c4dc872a955f1d2406b81d7153a12fc1c18281100e2d0c0ea80e701d61d1c13b9615164e0a1406d86150a4e2abcaa38acd16492abe557875515ee52bc5774aaf9626441c5a74a9d900e035c0ea80e701d203ac08581090d961d1c13b9615164e0a141408b1f13730cac54e480781ae07540e881d701ce03a4075810b02121b2c3a382772c2a2c9c14295df2036036c140863b0e864c44276855f2a9a149c4038bb113722e8c29395df08d6185488b91c3155e1d348068ba72bba04fc72949b996561d3458b48078a4e201c1e79117179a2bb43aa81e1188a0d2440b883517262f245e391931789201e293963d0c2a1d241ed91710476086cb0f83010516201c19589b915da2cd440791f917992cd6892880504be2fcc8808bf8937326e40f08b56900f1d1c3a186150e4e19ec59a8aed188a2e4c5e48bc7179a2f3c88086f10d361d544034b359372078459a8b57973247e440b880f106a449412f8b5f16ca48e45ab4b999caa2f5c5ce8be314fe2da4404818d2b312cd60f08b9f2d060cbc3a88b97173204fc9d349b995f21d545778ae715ea2bcc4dc8afa964f0cec19346cb850a18eca5295c906f2406c63240d7850a0a0431d80d70462021c045808f046a043c0898239166a1b2c63b84ff18e91b2e5a187470e861d2427f8ab106f6) (q (ReplayFast.packedGroup 6 0x1a4c27f4be5877a0ec480e4b99abb6315a5b2d1df2ce12d5e23c848b20b12d36248848908ee399259acba715e20cbc5cb4b2d86124fa2590d1b528192b7e0f88acd867a458a030c061229127ae9f68599007e4a524ddc5951da526de7118e33090238a2481d3ed247e5282458c2e50f820b7a415d0d50e551e262c690648f0b16442c58ed08eeb16342c98599200518ee31d84990d97120c7c9463b9ed612147b0446588ca339c676848119ed11962328499090635b2232cd45090a34ea1f6c4c109f109b60ce94208383132464b41bd8e8e1d0c39381bb8d22462a08bc753287103a67af8d25077a3e1206bcf0d1a1d021e6988fbb077a3e9a037c117011e01bc31d80d7010e0dfc21d408784ee0a1408b94e50226042c11a808f0c76035c07481c124862ac4045808700de102407c95bd271e0fb462080b303730dfc21b411780de18ec06b80e90382490c15887470e8609dc14281170e561c94566833b05b21a44aff81b9040a08cc2d981bb169a3f6c21c41bbabfe102407c8ab108ca03e436541b9881203e43a4823b0b5257241d58b4d165a5a2c21c83c70be212fc2c281b908ca06ec2c98e9e83732b744814117850a09dc037863b01ae03a43a48117169a482c0de8377083e06e410282330b660f7c13680732c3e4c1407380b48ee7373c66e41b98372035c07481c12486551a1c3c05d167906e606b863b01d201bc13b8117169a102407c8387040608dc0dc83df0b623e6413686cb8d96161c7cb46cb93763dc46f289351e410e1e06b863b01d201bc13b8285022e06f420f840901f20e1c2d483c720ee18cc2f98c4088cb37d47678d731e5200b44154387969a0eac15883df0d9616c41c381bb040e09b62f9824f185616120dec3d904da10da08bc0d701d207049218ab10eea08b42d9823301ae1514142827700de18ec0748409056203e4232835f083e5a2c0de8773070e045c83b86330bba17cc4f589b71686481402f8dd6822f1d24039920d2c3e12f4ad181168ee708b411982b10e9241846fa8ecf1ae600b42c68b3d1056015c794961f0be6561c45844658eea08cc037863b01ae03a420480f90ee635c4232822d04660e1c142827708120ac407c874929ca10dc2f892b50f1227acb0f8057168644bc75747738ee6542a3bac0d7050a09dc037863b01d207049218775046e085c0dc90a11562102407c843704da4ad4a4e84650f0a161c2c88ff68f0b1e144ddccdf19de2c8468847859ee21e146e689351e1d1dd606b80e90382490c558828504ee01bc31d80d701d2070420482b101f253943ba95c9083e06f436583870376436cb0a41bb93d606ec4dbcd9b136e3a2a0ddc9bb037527ae66f89b71a2126ee02e8b4283773b640dd8da48d97418477d8ecf1ae601742c68b3c837b0ac46af8de50b6241041c389b7037a081c2f9824f0c660cec36549b7837624d40168d02837b3a2c0de8f1a8eeb102407c8437256a31021c3c5930b0e3b32136c5b10ee60362050c26d2c2901be06b80cd019618ec0749243081203e43a48277050a043c08894e50382028410282330b6608b469a806f2c3e015c00c807307be26ecaa290a12cfe11944f585f1084e03641f8923d033d07063a1874919a5028607c863b01ae490c07480cb019a0a0413b8285021e042408894e52b9a0ac43a387430c2a1d241c385bd0b5208dc4db872b0e4a0cac34895c905b20b341d58b17165a108c1e390772c8626ecaad81c1166a028454c8adf18b61d548f340a196ae352c6ab8d111a0634246778d691a3235bc050806122ce00ec3ba4b579dde3b045a1c593167b00c487a8214966b2cd454c8c4f15bd2cd682e8ecf1ae63ca481790531cde3d2423f80311dde02843ba4b2d88660f64565c44501b126de1c38409085a109cae483ab2b7a4e3c1f68057136e551c4f5cddf2c423d8a4dbc3ab2a8e3b3c7fc8d73165a3bea481c90313d520ee41d8ff9200e11dc7f8483b907611d4246905a9077418c240905287db08248de438784762b342a2842d084e0f8455883872bbe0fb46af8d268f0b3bbcb1044659ff240648308bf71ae50e1e101838705921b2a1f6d4a51906006423843878c52596ca44921f159506f62f19204822f45bcb33938e81d318ec06b92430e8e1d0c13b828501d21ae43498cbd0e4e1c941198239046e176419d85452bfe16a420482b101f213dc24f878507da42f441d8b3d22de4f4432b95df005610f408b81bd154624d42328935238a48143e787d70faa15a43b68797113203143418007071a3c5a0dec1bd070e2cd474c4117822e2a8c6f68683115e1f6428d89b6967b1d24b4584c088cb3a0c67c8e810762119259ac82b1a2a3c4402f859929f926de6c88cd7166a36441d88d92822f33846ec8dd10762045a41dc77301b210da1f6c74905620b8c1f6968b098220be33b966687db1d24a9d80f909560fb485087732bbe529ca524773888a10da1f6d069081200340088055282a0abc20f843d0cae0fb441789b7167a3a1473c8dfd1d120d6c04d93f903fa047c41d877300ba33e259ec9352732163c3c7945f1d7926de2c991c510561f5484e93631e3920be7518f09105702649ab43eda0d236f441590ad1b3236546bd8d8b19ae36341ae811f01420fb40fe805d257120ae2c9851b0f9e1f5441388990d06378c6d385e301420fb23c2c0cb0212) (ReplayFast.packedGroup 6 0xd9c461532b83ce07ac5064ed989d21d3c76c53078bca181a982c23502294c0602990a080c307f40304565890251348dc93c88ac7165c9ba93c8837f16641dd81be843b026498085650ac60874120530184224b7c3e7856921560902931c58d2982498c3ee52dfa79e0842882cdfd220a2aaa95fc531257d216629892df243a464a398c7330e62115c253850d10c6216297dd5e103014be6317874aa5ef0b3486e52d78c221952963c5ad07414b163ae85430ab14af62a1815aa47b15141fc419b833648f2816c04120594ae636d84fea56b1d6c32a52a785a20c92952c6fb21d2148a8eec4ff09f20e3c8ee455b83e6156a8eed1dd08a14a6609e8c1ea2a34c9c01d811d22a14a561c79232a51342bc88b5279833a1c0c192526187ae43d41ef525f86a60a2291fc62d073211428f3c36321420de400991e6a1d30d8c8744e7d8e861d0473e523d832e00a2919c4bb0972075c3a48450a4630d1435495d0a44f4a641a34dd79bae1612910c3910c5a114290dc0bf253547d6047968aa3cf0fcc2c251e5889611343a491dd83ae13028ecc6f70a49475e225844d0e8e4af28e7c19d2461344619e83528dff1d742a1965d1a211bee37d86ff0b0947360758450a37b014485051bb8b5a11428dac749088a13028cbc3ab09fd4616009802502a545b62d586ad0b09459e1649090a29312ac28894b90af611aa890c0692cbd443e02580cea2031d8c2ac50f5808e42ba877c5eb0bda147a874c5ed0b09432e324874aa18b1d7498850b78eba1562858c7610ca942b635486dea13b02a4871508d8032054a840c051212941861e692d0a0bb02a4913505b8852414e05480d2a06313b489b502f821e4dda816c0a90051407e00c90b2a03b028c054844ea03310bc06a500d80a251c27fec35f2ce53fde3b385589fe3014421090ae832342ac04f824303221daa148c66505210fbe2f183ee9fdf00b40404fdb80a642427e2d555254e12a244ec62522da4b9a3e1c0e51139046608d8119023a1f0a7d0c5430f413dd634694889ee31aac3a54f4989d64312794c0b328153c560398f149e3b1aa43704f1b802600840694f17a0de08aa78ac5b907493c4e35884be86370c6c9524f11a4d60aa2787c42b26bd3c36339866f0e953c26356874b0ce61302333c6690cce1d2a780c75120620d2a77dc6f906513bd62e986549ddf03948e748f98eae23e276cc81710f24c2a76bc13f0996060487784a69da71d5447cc1ef11f13b4635386a50b093b3e3aa881b225a4c8a766c34b0392204c3d98e109d7b07ac95892889d731d64757d4070dc13a2e2f794829d131d848db86a50d1a1b8273cc1eb1cf13a167c58f9b09023d8a741c1eb01be1d5430d91cc9d031a6c26b86cc9cfb0e3c88781d708a120de090883727f139e68fa81049ccb059434d87510696204c3d9885b116a524498484850d9139560b284d72119365614480f50c623652708c1e525ad383e8ed8aaa9c13173488e4e078ebe4eba6fec753261537ee1fe84529bd31d643924de3871e4bba6efc74d261621d443b88b5113e1b146ecc73b0c8524d62c989349baf00842024dd18d5212fa6e7c2d7229d36f62f684069b4f0e84b178da58b6a1d2a6d0d4b10bb5367685084348f53134c3d44d99840a09ca6cad07d1b27457c139406d80da0e8a6c6c1eb069135e60f5875524560d223f6c61d0c821fb412f4d278e9a498244ec61f24de349c12f47a98c361d342e18643113a228c42d8d78828f00ec10a87a9028d362e7fe847f1fdd361e0f58fc49af3212492f4d739a96112a6b7c66b08d50cb65d38b77065a2e5a6b6c5792bcd35a630d8bf49ab7037c9124d59929a25440144d578cda0aba6a8c61b2b3d35361d08d4b874e01b42274d4780a20dea6a1c5f507fd34d619e87e89a671d3497b45c98b924472697d26924de349e42487f29a3b172c88e43458ec615820a7c75524420d120a4c14f000a052260dcc21180a28eca1b8c1a9a371d4ca1d4d198b524ee268acf5f07723e12689c529216d30f62f98c3c8f0b16643c24aa38bfa2a8a593c6f9164d284e0f28a129a231bdcaa64d0d8c8e5722685c6af2b61342630f92329a0f1ab49964d058062084a681c59328a9326e3b195d299331ad4a9d4c8d82da4caa07ec02d01f9214608f8850838332340e08c9b098a326254eca9d2aa933fe16e871f05c533e6391871d05c933de7c38cf59b66106c7af4ce18e9e154266fcff51be6103c8164add83d2570a569c4191b652aee56e8abb15a6331a668ca772b422eda0e0cc8d09b60702646cc91192a133c6464cc594ee2f6c2688bd8997f131426e8a789977109c8f24cb98be20ffa64eccb91745325e64b8fcb07663f9264bc3b9075a4042644cfe108323792641c069294931f646591a5091e11d47344c499892331263bd15f086931d602390a298d3083c99c868a98cb476c1a14c618b621114a624c5d8816376a62dc5330a7232fa62cc4851b95315e01e803f1c1531462ca803d093246ec3454c4faab6503400f90b323692c465888aaa989331245688ad7898a2b5a624c4dd1975311e3a991d70c812d965b28aaa98830a548c74c3d8b66533261cc5e30bca3c02616d5c109aa13845ec4c2b976e29dc26a8bd897f716341db805f16792fe620d881e93cf279c5d64bf79a5e34ca588d1df16212fd65b291f697e7))))) (q (q (q (ReplayFast.packedGroup 6 0x130c2c0857d0aee241c27184e113ea4f844e14fb3881e3ecab56d22d131127b648784cb13d9036e06d844ca6df4dbc6c656ab817e4b729f0c35f06c24f82a98d53109754f862ec83d69fb302fc9414dcdab8237320acc2d902b11fee35582fe8527048c18482930ff6454a3e6c1fb0b26178c3e682149bbb16649f04cdf99be37747ec84131b99087601b821ca78300c42c993c09bbb102c20c8ddc881b178c206860282b3009c00a81588fcf16443f356a98c3a186cb53c985245a272ab52c7450e7e1b8a669c75919a559d62d39674ad470d7c1b291a51ff639c6738848320a95a7e370969d8e8a1c9a2aac1ed0eae155443b90872d3a01dcb4f968312be0d7c1b08363252e02dcb51949d0c9e10dc88b8958ad47009c00e96a1804600546ac569f83da0d841af85d707b601dcb4ec81b2d0609e48868986ad370a0c4a556998a56210ab4bc5452ccd5a561b0836320ed5a3e1b1836523b131f62618c7cad1b07b408156898ec2175437056859e3e120c70b568386c20d8cb1c5681811e0f6a70fc5432ccd386e70d8e1ea53f07b4623490b8c26445a47bc90b239e23da4d9c1df13ba26cc48689e501be0634b409219253d5a061b0836502c60594b3fc9a525fe27c2b3dc9cf10a6238e97f899a91b7236c97f88e2acef54144675673ace623828ead1d50a9959ce29b88d093ff59cc4fe875313fd59ce3a6874f13f559c68238fe3132b1034812499384ea252a479c993132a23cc06f8852acd3247497f892caccf0d8c1b2941099db186caed4925925633b449256618d5256b2b2ec02306be00541b180cf086934ce2728d32acb713ccac3564d8d5213bcad6522d8c62593239ac385245a133439a564d86c20d8c07a8452ac8b07441395057a0ae120c7394d6b86c20d8c31284529a7f41447fa848120bd33b647583ab003a0d7c00a88d1012201f46768d3b1a7e120c6784d3b88fe11ec6734ced86be0d946768d6b092a34eab21c6db0d2958e6312844aac6f4a5c91d9268ac4b0d841b180dd01be5892b15c36106ca058c0b296268e5f03d439745658b2a1592b13c99f25fe2782b12c9d70e5e2622b11c27904a13a4ea2390ff0262056a709c67308d537fe6ff82c11c3d37fe7498e13056e37fa749c2b505863a4a28cc74b0a325492b0fc7170e161d2a7c7cf8f09d613945484f8f982613a45444e2f9c5e3d9c2418f8e90671d4c2e184e51065584e7f0904309323962365c6cb1cc12d1629585390a6a2d12b04c75909ee1b9ab03c5b50d524daab01c625190557ae2f485eb0e951dee2cc877a94c7536c5318145152557a639f8678abcf1d643734c6398c62f2aaf0c135219d57762068f76abb3137466555d38cd611c2759c7490e861b9a3bac7750f0a3acc2c38eb0a72f1a342c2477b807e1dea7e3c7d10ad24e5a3bdc77b06e538ee3b294929c6b3f1cae98e35091a38eaae9c48f09223eb2ae8c0ed016207629fec75f27f9570e7b084771ed5418e72584891c8939de8318e6f091a39da831c48f0932418aae0d3991bde12046fb55bb84a209342fb8324ab6b16d435483a8ab631aa425e53a188524e82062c09b018956be07580e7080556661b0839502da5662ad1c0a3089d568632e8292ab3312f42338584ab1b00e4ac5c58b0b460dc2ac3c75d0a8e1562abed57d2045560633590e8aafb103c6f241a38346046c0a6485188f22142abdc6252c7955d60f1852d0aa555763b184ef2621553e0f6957c90bb1a6c26b81650c36037c220885d094d553635a95748fd7144441747cb8fd6456a2b8c38f2399117602f835d0eda1dac22e934488b3017c2d0835d005a161c0ff80990bca15c43e58829001611649a255458b724374115553baaf6288aa93c0b30bf20942a92cf0d08e154762ba85da9a8714546a1551b909a11829d9d3b30fad545e3358f378a2211c270dc2bb05820b1470d4e1f9c3e0ae415f8f369c3f38ec1598e1ea86f037c0f08aab286e205cb018815113e205c42487a30eaa07ac8f8861b01be161c22081030bc602e4303909ba1360fba9d8c1632762557a89cc1df017e44e23f2c6070fca454aa86d67721b947468e89306a9fb0134a7e550b885a470aa7ec5d921414d369a682b321561f3c8e25245902e212430d80df248a037c40b88150f46227c08191f1016e17f421c54eda4d60aba432c53b2ba9070e1f286f1032648e494e88650386211c22044b7896e0ea2a72c315055d041e1e4837e820304040e181069bb31d344098815116a227c6ec86cc90a7058c3e3449d8aa212744298872a9a714ac1f2929d8aa64a7428754cd89e644daa57c58b077a4eda055c0ab2c25529e34986e4a9271aac373547789ce1552a39c61d28e31d4c8ea8dfca8cb38c42418f68936f18ec4db545da8ba37b2a30c82f25fd23fe1e892b291fb23fc47e8028a613115c98452b183ce4ac2148c1230521517e2c6820ea393472475d545d9fd2106c827544d9fca106c825543b8bda1012a1cc5cf0b09502e6d993d7a8e63d7a9e7c4351b7a10ea832c5910b16165483249bb8b1626ea9d3c41b1d8d4e6623a848d1be14e4e7b1937f9f16120c7154ca9a082408c20a8de495834dfc5608ca909962b0a560c4c909c62b029bfcabf1942135c65253758ae6176a6ccc2071b313a06355830091731d440b288b91d014d8e029837aa6af164c9e28d02a65b) (ReplayFast.packedGroup 6 0x1d3422d86ef0c3e185430d844b13ad1bbe4c0836106ca1ce230fc9cd0de2008c1af801506c20d8c44288812b9620d444d89d7242a48b483b898901a24454998445b93021d3429381c307da25c4378836106c60d9422d89272b86187c44295cb106a24a48c991e51259187e1b083630c2a186c225892888b718d40e183ed12e226042be835f06c6116c4c995bf12161d3429383ed03261bc4013801d004600541b0836306ca5aa44c2861f106a464c4e792ff23ca23f44cd89cb03ba4f7230fc74d06c20d94b5488850d361a7447189ce88b30cbc378835f06ca116222dc32f0a4e070c1f68027003a008c00a845b23f2205c3df91a1027e23f222dc32f03c2149c4c0845b016e495c3dd88112c81116e197852712e21bc41af836306ca445c391871d23f2205c22cc7bf106a468495f8139090a3f021f6c35f06c6151cb5e42878a8e10ca0e1c97106aa070c143969b07da14a429589cc87db243c9ef43558b0215f42bb8976850f070c4c083550c22064c183835f06c610cc21b8527126202dc143875113924a6a143c36306be184421b8023002a252c14380ce86ab259c29489810e9e5a0c378890f06aa570c49493df1326246430f888110e223240f488ea86ab243c1aa91a713250d5648789811a265a0c4f7966f03c626043a781930de20fb4143835487db243c4c0890910fa078c0c983ed130e260c06f885311e10fb64c0874f121e0d841b280dd2c02057422c899d0c3e460c34b83ec88b3243c484887d03c61d3c0c9869d10a6460c30f890086ab237c46b88db01ca187ca8388ce838725ec0e1897113fe26041b083650de20d54b3f89e52d4e221441a845b134a4bfc4f8845708b1116e4ff96a7130259fc44087af13ca243c498890d02c657ea22cd2bf12610d564ff890f06aa1164b4a845b0c3618744eb89870a524f7c4c9445b93fe26041b0836508b61bbc39cc69b0d3a589a377c90f230624aa22dc9ff06aa11643788981121e0d841b28d130a52153443888810d3a116c2de85c30d32241c97f89c28d330d7c1b0968088b7243c8ea44598de226044708d1311b61a7422c888110e259da22cc61b0c3a237c91688d686ab064c3788981121e07b46fe887106aa1a6ca3c845886ab243c6fe887113020d841b2835513c24bfc4cf869d08b3220430d861d2d5a275a1aac90f1bfa21c443081ed081214a494e850d08b6116446683550d3a220430d861d13b248b44c54355921e37f443b889f10e20d5439c88810c8250cc34c85e30b8243aa22cc90f1bfa21f443881ed06c20d9422c873911021a5c260815d0f8e037406f86ee8e73186c30e86ef933a48b44c14459921e37f443881ed0d3a220430d861d08b244144c9445986c20d8c1b291e5130d070e4ff898106c20d94a6981c3139a274c4ea96a913a2237468985290de2471ca2d89ce838726041b0836306ca070c4ed845913d227ec4fc8d1323ca27ca22cc1c313b648b44ff898108b21bc4377967f13ca263cb5388e70e7a221c29780dd210e227c4318641242a105408181e512191bbe378922d13fe2604487836106c614ac2a688790dde5acc44246ef8d361a744c1877f11b511664c0890f06be0d841b1836513c627dc4c689ed11ca14d42a680dd28e618740f692dd10e221dc62391251102421c20a841b04ba1bbc0828fc908b23f5a0e1c9ff121e0d7c39c89931322186c0e189e313ee2634472853503da4b3496e8c47016e445239cc9ff121e1ce40e189e313ee27e447285350a9a07bc9668877188e421cb2e566fa34e252a4c8c9fb13f25a644c854d3ad2a276cb60966f29a6186c30f8990a9a727fca6949ed86c20d9434d869d13d95b064ff8981121e0d841b289cd13a62754b5489d11a2614a437889cf28b65542b37c9ff13020d841b289932cde27344e989d52d52274468981ef0a521bc44e788c928b74bfc438945b133559be4c9969513b627fc39c94d392e2070ea69852b0385534e4c0967f2cde279239cc7390c3627ec4fc81ef0326534a4edc9ff1302243c4eb89dd13be276c68985290de226742a6869d10f2221430e89872212264ab2ec415252d26062c0857d0aee2602992d3252cb95afe1b28e56ad7b10d401180152486033ab5dc0bf1bcd53ce0f494f292131d3c48456b790ea200443888d12d6e1de4b5cc0df01ba24a49168918ad6f06240c9891f2842558c145955f1239269e0ee81e511a1241e4cc85c3134d23d62c0857d0aee0d841b2869b0d3a241c97f88f4a33307b48cc56b58c3a34cab3fc36106ca1a6c34e967e91ef0d8c1b288f6933b0d841b2899d25fe276246dc36106ca236ab30d3ff1ca9568634e955f2b421b224c1c36106ca260c97f898aab870d841b2869b0d3a59a24f7c90f1f0127b64f792ff1345243e261890f13d955a6ab4916293eb11e47f649ed93da27d2ad6c4731c812cae013801d0046005447e490f86c20d9425d81cf2b5a1d041af8561121e0f5c11c83d893932cac498490f921e130cb3089c911f53e4eae1848d08ea3e4a149c66505255ace30a844aad630e1468456af8eaa190ab53c61b0c3a2774916898ea7c3037c06e96a693db27b49f088fb098e24129f0c4cb09aa27024f6d6af13da130c9f056af8992135c48249fd90f255d24e4c9c509d22722487c4c32cc2243c27384eb13f9243e2619661121a139448749f593c2)) (q (ReplayFast.packedGroup 6 0xac40ab84f302ca0d844f286998286389a1b0c0db121e1ebc293855510c646fcaa840db921e3e0401185770afa210c279855506be0d84486881107b601dc06d8699119d218e4878f810aee15f4421835f06c24bf440892929087387c27b457d8aee15f2408c5d900451ebe2bb96670af915de4878f810aaa008c1b0836525fe13c4b2689991382271447d81630ea615da2bec951002a009c158890f1f02008c0ab84f30afa27c44fb890d102227922c0c7551d7915f62aa8753121e25b44b388ef02ca15de0a194f28aab0d7c1b085772b0600742aa80272d4115de01189ef0db6009c1af801506ca1ebc01185d513d115564f780230b0215f42bb84f30aaa25da3d7c153136d15564bd969b0f5e243c9ef85552ce520460a184572d7d1fe61b08f6e8f5f008c2ea86988aab243c2aa477fab6626da39ece1100fa490239cc5810afa15dcad243638a6e575206dc1ed121e0d841b187531bfa21dc0d490871202036c082454d8d56116a0acc61d02b1116e3ac93ae8353037c0d44453903648ec33043ed8e8e1ca21b7d08910350d561c28e4c83871d8c27995a882b3086c12f40d18d560c0a011c36506c603448e7802302b20d540f489810e9e070c487802706be00541b081531256570c49783ed119221d445a86cd0d9216f433f91a5123613fc27c92ff123a058c34c96b685e707a43a7869d02c60bca068c02301a2247a011c98106aa1d3c0ac80d1004626b48e0815901a2058c0b2845280470d941b191cf00460dbc1aa890f13c614b49ef436f93020d543a781590386243c1af836106ca461c43a88b5238249f40ae80771f0213fc27c84c10d2e4c74366402392960ce43af89930df2008c2be8353039a0944193435583860d5213fc1f106a505660e1890d04fe05641b785bd0d310dbe48289810e9e243c475918710ea22d447a86cc82b30564b4b81c306de0fb44f1892b0a5a27921f6c3ed0a5214dc49743ed926214c44fb436f82b25a5c0e1898106de0fb4486890f0e9e23248c381ed11a10fb60e18981121e278c495890913c90dbe43a88b5038626044878027002a24343a788f502a61b24482867b06be0d944db415982b22caa1b6c339051109fe0e1890f2c91070e0ac8027003a008c00a81c307da23f20e1c36106ca0db43ae827f038613b4a98427f82b2490c4ac41c386c20d941b692ff02b2243c0e18547139a09fc4cd88dd134e249c0b193e1027e4bea0e1c15903860fb44df41c3803a0054048836f02b2009c1af81c3264a273446e807d02a6116c69d813f19e1070e1b6801d002a02441b7836106ca4bfc70f8981004e52b40e1815308b604fc2a689f911d214c403e8cf08a9b0d7c1b085c31aee11ec723436f87da0dba22dc027002a054c492436d87da0db41b7c159124e2734013801d0046005447e8153027e5afa1b6c159139a41cc13fc15901a20d8c1b289ab239e27420acc27f12ce03442c0835f06c60d947ea902108b60db41b784832056394c34a93f305b6056479e8ebb27d23ec222dc35f06c60d947ea8481204109fe13f8e1f08b60f944b8445b88b65a0c4af427f92ce1534293966704fd15362a680d106ca0d8c8e789468c3f1a74364454d88b60344b41854d12020f9447b454d9302116cb41861f12ce153439c83e52522267239cc90f06c20d944d192ff0ddf13e47c0461f93ee0f944ee454d93021a7422d863512ce0344487835f06c20d943a7854d2a1e55e443a813b100222d47c095a129b21b2427f87f90b12121424c83ab0ee24efc7e6445b88b610242be835f06c6242a22dc4092b7d11667bd8db888a70d841b289af25fe265a1a3c7450e5109fe29a852f13ed034648b827f01a2599c2938e1f121e16042be85770502252c197917912ed09fe06896670a4e5a3c0c48e1f1302243c13f893111a21d3c0f6855110fa5ae4475836106ca4604429966884ff008c0689697002a5a3c0c48e1f1302243c013801d04fe0d1c4e988dd0e9e078c8c393e110fa23f41b08365230259ea1a3c0d12cce149cb4781d51c3e0c1c4c083470e9e27fc6b58458868f114c068968f039a0d1c566894a88a7009c1b280d1002a054c13f96670a4e5a3c0ea81892d2e387c1838981121e16041b083630d2a5a8c54a84f908a64bfc22c874f03c6461c439887d0f76219447988d888b3239c05f89b2868f0cbc068968f0312387c46a85810afa15dc6e3897684ff0344b3385272d1e07540c48e1f1302243c4f288e12c4a1d3c866962b1209070e4c088e113d2267c0dbc74d0b863d22068c97103861d74011801506c20d8c1f6827f0f42157c900894b03a203442268347036e24ac494852f262506de3d08533036e5aec47041b78a6606da0e2c75103890d1e4c08751121e009c00e8023002a273449388fd0a620cbc0e2427f83860fb44ac896708b6149c4b88347245a264c1a0827f036e24ca13fc34712ce149c0e183ed12e2008c1af801506c609fc06891170e461c7448b898113261d440f0832f08b2205c1a443479272116c2938971068e24ccb41884312510d1e4b3845b0a4e070c4b889810c3e1bbcb4181b792960cbc0f089810ea2064c1a388170f7e20d40db9239027e2402377c94b065e1d440c9836106c61bbc83b884313bd1bbe4a5921b11d1187e1f6835f06c656fc88b87230fd1116e29381c307da25c44c0836106c6) (q (ReplayFast.packedGroup 6 0x249e00a918a924b00548764923802a44fa48fc01521f5247600a911c923700548414919802a4212014c0150051161600a8584918b1374a774799a85e2e023cac0c90f2a1e6444c88970d1215b446244e592e613944a64917a15e0f72487c521279d243627c83de921707ac1a5436383c60d8a2bec4890af9241e30e96ae91fb0cac6ff48fb83d251da47bc0732a8907be0f79104910f065444348e585b2055225bc5b5096d238609894e491bf1bdcaca48cf8b3226ea41bc7651a2120d60f7932a8ff713bc91847ed867631022d2c0a7063514ce00a8257102a46ba287c1e323290c3e1db956e85d7139cab342e98a76316a12cc49116ad08fe308967c83130a144bc40c1922606244698259031208fc1048207231e252447081e10412081c8c78945031a490c4aa88150afe0a14309897904b61d548fb896f102e1bc429988350a1e4a6c91c80c1106e492212cc28111a6062611f87e90312252412c818f102a077c06e85a5051b0824102830f12865534174418983120bac1468943061f058c47642eb8412081c8c78944851b25240c6881504b2077c06e85a48313252412c81df047e0824102954d03120a34174c96902ca23b20c4c209040e463c2c1802503110a3640a80dd041208143bc880f1b1a1d443fd897c831306240c688df1361096e3ae925a84b3096412d832f1291096e1048207231e096447089a884b31fa411fc8cf12e6244c0f18209040e463c4a2818d11ca20541018205047e39ec747825b04b20ba44bc875305d6250c47b828c85d30824103918f128a080c747830d102a081473d825904b60c3a11fc9731226078c1048207231e25140c688e5047e0ba43f6480983c645123f6c2051dd10ba640a85830afe15e412c82e912860a044a491f3102e20240e542e9902a0964140828d84120814aa689690b0615fc2bc894923e6205c0e581652b4908fe4b9891303c60824103918f128a06344728815047e008400988d3019e0a3431a82e90fda36ac05f89550c224d5c79a47ed902a096c46980dd061a0c3e187894305d61d5c1418948861f0824102954d12d20a0c4a4875723e623ec40788fd12f90ba631a80130042033c4698913040a367c05f89550c224d5c775428d902a234c06e897303c60824103918f128a063411f8257040a25e4144875311ee371c4a182e9061e1fb476d8593051a4812187c8f712861d7c3a988150c3a03741048207231e25142c1857f0af20bac187880982c65692187c7530ef2072c438889b1012471c320830f0a4e17f4375872a85d3205406e8209040a367c6d582e92505233e1048207231e233a472c8e5102a0a0414188d3122625cc4bc91470c3a1d4c3f9912510f2226c8e395750c82149c4b785fd0dee1a7a472c209040e463c4838948919f233c47249098c3a1d4c9459146920f23847854905902e0d0a2d2d3e706850c4618785a5062124063b1855e91fb1a6c44046658cca4d4c9f448fb841208143fd48f78412081417f82fd11eb1d04479c1cf06a5169611f85a491cb24f44a28331122523262de823a902b24dc40a827711a5205640a893704ea252240ac8c9126e23cc47281ed0eae236488391f329d2130c40a895a91cb24dc1a088e491e709e44bc4815902a227c40b88490f46149c30d8d5b1af235a4922910d290e190c20e8077070616f41ef89bc919323244b942eb861a0ba4175913a91e31d8477a48ef9df60cfa475c75b25ad23a6208841d1bb5239e06f8e78919324dc13b88c8803b07ac3aa801c91cb0cac473894911c3244c197894491b707ac55548c98eba24dc46d88c911c22392473c209040e0c8419181d50e8e3662472c0130042033c46c8583004a080c10285472546561c0e684ed21664af49e788e387a208ea470c8db126e232447083cf2b0d238646488d90b0600940108013019e151c9e7855f0ab2073427688dfa1664af2464c2790af2004c46485bd0bb608e413a90a12546004c01080cf11b235b41048207039a07446cc86150e8e0ca447089b911bd23860e68583004a008434c855709de54549e748df9246271c55789b4919323646b685830afe15e446488df293a57c246fc0132141236e49b895504f2236a46ec1eb1ad1236e13b88d911b523060098543215e230246dc57f0c263c6c010840300264a2246cc0f50c62366246bc18f03be3f6246ac4e71da5234637b8728919f0824101918505b90d7e0ce835e919b0824103833b231d232e31582728b9300542e4865290af1d143a0833725420c921c2c3851082215c221873b29e12326009801b01210dbe1b7930c910f0a8419448638c62406a421c4ab2419204619283210bee51b23fcc0150ec2174c8d446d38da61b643a547af892a120c7c64739a34a232c63e8e708d3358d439c8699075a3522030c5a700c11ce669c8699876a0eec7e5457d891a11dc7f645778912121c2398ff28aab37047dc81ad1c6d0d960f181e103be29021afc209040e1c0c1944027a91a0d0a011c755286900769158aaa802b259c00e89410046009c1af801506ca054c34989b686c3079c707949081b716541b9401d8e72036c1d5890f0aaa007400a83611a4a0244140894b0eaa519c4958015004e0ac40ab869886c30d7c3fc83b11ebd036e1588027002a15dc0ab80db06c21a644f0436181b600544878f81004615dc2be8843004e) (ReplayFast.packedGroup 6 0x508c417499f9c36267c7014553852a0cdc2a949bb8eba151c2ae49b58b325522299c53304e526ce130952693630ef44f5419d8cb606724d0c589211d266608981d8932f326423749839306265c73484931c81265e23d847d1c95260e61d8e7492fb1be419c872892f3138c9174977880610042fa852092e71aa427886e692df164c1074963827e138c9d2432f83c20cbc91391a0898b2ab42628aa892b7251c3714955a0fa4aba4a4c2050e0a1c4430785b70b09222e2c4888b0d0d25163b184ef21592486336940292134d2c87348f3a38a00dc9a545a78b4e21fa07fc65b01fd235e3e88771277d234e018938886fb10b41be48cd8ba21612460c5d909ed226e02990a2912b15d434a486b88362a9a432c2ab0022424242bc827109a505a41fc5ad0751054602181508ccb0c2433248398b2e0aec9f24829801e42a2410c23306051fd61e287b7845a16ea3abd11b167214a459b46ed8af6184a347c4db230d1906238866b0de61ca2306c75d0df225ea2a9c857194e0c0439f88f28a7f1944865450d8c1a1612283c74b09cb183c4a3445f85ae4a9a146c68f0b0907e60f38751218d06ce27184dd196d055e09482d302ad067608f848308bd03fe2cc803f0902208205ec2af05560b34a114025932e05b425d401b833a1c0ca1183252a4e43f48e7401391a607e449e891303f2030419e85070a1a0cac48288cd128a0634060833d0a1a205405e8257051221e4060832b0b0615fc2bc8625002625dc3ab8dc712aa23ac2ea85d712fa139498540138c4a1edc012801b0042004c07f80bf12aa23acac385d711da130c6ac828d1c2103fe3d187bf102a0374060832b036603fc0e5817711d914360f581df1241141e060893d067a2522282c3a72939129637b952089471e3c9a743e98d521b8a1c5c4d72b090d7e735906b1c890c463a9864283f30ac4012801302ae07e2176c0dd133107e6104820303533cbc74d82b91c4d06960ad8406817b205405e835f11a606940f680dd0ea6187442588410fea1e94438889b228e097c08281031bfa154c998864300ba00b420e85e50b0e0efc303888f112a42ac3ed878b0f2e456c9fd8083269e063442941a5817a234c4ad835f03da20543a9861d23d6521c0d292710352311caed85050a0e14fa0d4c8150c820f9c1f4835b01ba07e40d491c713324b74a3d8871005a017c2c385a110c2181c875888f0dda064422e850c8353205432081ed0a5a141428381a9252e129484388772aa906a61ad81ed102a03743a9861d01820cac17694732aaa06a42c38871005a017c892880511021f2c188825e85db0e0c3a988150c3a082410284c30716190c85a88a311361a5c2519381224a0574176825e8717161c2d083b32182223c44a88910eda1e5c3b8934f0b8e0004267838a8c830fa40f680dd0ea618748a396370fe6449443c87a31136154caba81052662190c016858724ed14fe2618383102a187410482052746190493f88a30d2e128c9c0815d05db0bb418284bf134112960f6881501ba1d4c30e929725061e6c94384a5224a220412f82ed1305069646980bd12b647ac1af88150ea618740d287f31146451c99886430b0e20a4208841525b90fbe29c96aa834b20544ad81ed01ba1e8c08181050ea621e42a98dfd23d6521c04d8413076a20e425284c50396069429f886b104e0fbc9b489089073037430e8839113644948a3825f26d2429c87c48398c3a4cc432183ef214e4d12414d369104e427a1afc35f12251e762a3843886bf234c05e835f1052077c40a80dd107e040c3ce87bb1292030419e893d107225144328962907320e44b9483f817e25cc4a48839aae62552414c1df102a0374060832b0eaa48946c680bf12b625cc4aa854724890d7e05e86350182205412b836c817b02f4460883912e6244c1af80c1065614b4883894886bf25141af896e817b234c460897312f20a0c4ad80c1065620544898949031a1d5ca7f91f3220e48a46e38817101e14b405e87a310924494414881a90730a0c4bc4829a4de34249348eef076a4da441f88390f1a20a49ce84d121f123064bc80c1065620540108013019e235c469891312b6077c46095730a8e252421c83e324de212c40c83429183008446b857f0806230246bc0210afe184420186ff102a234c489895512de037446b48c18042004c067881511a6244c4aa80dd118225bc46bc28d11ad26be6078c13098a30324d6ccc5197e29f42658be0935701c4a5149a9817e484a4d3c19d0e064c6c2378324934b57bc58d49a3a61e21f24cfceab057a3a3a4cec0f30051266ea9f9168933307b48cd499789724b2435682aa81a702a4026842301a617b4b43414b800200240a54461823e11824c9c0750051264637b8726931f4c6ca6a91ce931b543478a8c989317050c4c4c4cb02ca55641a14115819604524c3c1e500fa474c693498580a2422a4c1d5032ce9260601793da92f716c46d24971846609ca00ac015272d25b600a943892d300549524967802a40b24afc0151bad1bee00a86fa92b300548b6419b802a066a4a8c0151a39253600a8e08929700547444947802a3b424a1c0152469250600a8f74837700540dd41bd802a06f249cc0152d2124de00a943e92670054a1e4807802a201a498c015291124be00a9496925b005498b492b802a4572494c015236d)))) (q (q (ReplayFast.packedGroup 6 0x22e626b88b8837b03040de519d884a277c4875063abba3e1a73ac4871ce933ce8ce8cf320c546767fa8ffb092e390a8cdd19b1c4611e47b04e75891a39d28cdc475091e38a28cacf5f1c4e12647c445178a2e10da89fd3eb1fc13fce336913e92370c04ae7891a9f933f2410282fc9c3711fc70d8ff2a3273a6c3bd8f5ea3170bf418182091ad1250eae78942a3073e1c7af84171f0545fe78684bca2f300543714da5853a0c8a683cda51cb532267af83ad1edd2d061538d0705512bfe57f80e516812ff6644903c950f2a1cabc8bfc93b33c344ec516d923212f2479c41511e538268bf8e09233a260a8aec12f2a492cbe6b08fe3077a411255ac4c3293e2ad4645948b165d456e35495e692531d6c494891d24e53fb63ad82051fd937e66fc874aa27f19ac09b513b977a23e45d04c4585c60cec1574c0f99be2f3c5d18aed188a303a89ac9471dd21c143a5511d862e0aa2058c0b1080143ee5be8b8129c229a2668c34b175913367cb84cd21f629f226cccd109b229f42708bbca2370a54a9451158dee1d2a882c8f917d943ee2668be189aa2f825c4c75b11d6184453cc7470e5506065c4818092f307744bc44cd9f2e13342738a78a1db127c4864dc19f7a370420d8fa69ddf1d1477750eba9fe2dba7cbca71177a13445dc49099d3e3e5c6db80371211439e3108623051a55aa552ce591d82410481e8aa520451f361ad87cca1bf195489194a89317079c4c550d98e7e1d1c32a4f4d876e34023d3c47f0f4d3abe7a68d1f1d2a2fec7ab4cab8c161944327894718821c1429f4ca3803e50325a2d20b226a3aba4fbc06313ed2cee3ab8cab194614c459d4757968a1d5a49cc9392d15227644e92e7002e0ea2865c4f907c13c267848f130b093c1e78381ad1c2935ee01e8d7aa18f1ac42dd4c8f8d62323a85ad1c91b2d2b4e5698f8288d311a40ad482b8eb619543a3882a80ff00c403f50ad8e825022854c03f2b15429e99d86e6a13f4264ad94517880e145c21d508f8162066c203508589f20f62841c0cd005141ce9de94149dcf017c02e8ee680c30d6403045f78bee1d2a816cb81151613a460c501b93f63c746d34991932215227f6c2291fad3f6633a82de9faf182c48e8e449fab0f3c21a4fcdac3a43427e4cd6906010bd60b1936705e90c660578318860b13a460f4247848e0c4c6b483049f835264acc8c8c8d9b1d343664a53ab12294c0a28a82954716542cc8aa31da93e3e3848da09be30ca437e8df09ceb33cc73a4f758bde1c7c4a387190dc53d2609e8e2c9e7b1c643868da09e6b1aa46694f1b8e921d0c3714f0babc2437277ac5ad1e253bbe2fd89589dd734941dd8f5e9da71d147694ee9928e1b7a755c75b1d561d2a76dce271efe36cc7bb87a71f0506767138f7f1f123d7c86c91cb03393b4e2fd8d688e071c0ca8c4ed18eca25ca75ec60f1ad133c600b8cf09d5f26ac1d44eab92f60e9c35689289d1f3c3485943f587ea113a568c70d19d1298ea6d8a6315a13a2625884f89cf7199c34a4e71a1220034008944b074939a62db8f168e371c3c38d4e51aab611aa725c60b0eb61c34722cd690e953906037833e9c7b0f6c1f084f12c7938863ac8f709c3f130cb184025a1fa009270dc495130538264c1849922fd380e2f586fd0b0937e693986b10b0931ce24c8df698df3abc27f44c5898a29dc63784d118e5323e1ca85ba898b131426e84cb18f1070659881c1192a32446fc8c8e9c0307a45034dff802a55aa6f8c7010b09376e37d95e49baf120c24c8df09b133c34a0e4d839afe36242408d829b8f4bbca244db9892e36e26d5cdab092a125c7b54dab9eca369624c8f9e9b3f124c7164d99949a13a45254cf3891e1244245900099d325ec1d243af875e391c67983b11ca10ebe6cc83bd075e33a26cccce7076e38f26bbcd251f0a0edc7b74d6b9c5a3e7c2428f8c9ad31acc35785848a47066c2914d5b896246ca2fac5f50e952b7656e88fa9ab30a341714d3b9cee3fe269cc1d924e605d268ec6b70e9534462f7858499e3007c0ba4cc589c6050c0c14cbf9d2e3a8424a8e00996f1d2c194926b0d6d329e38687190e95325e64c84fc98fb3d2c1dc8f54915b22b40a64c5b8de61612620c9470dc130ee2278f152939303e7ad8f570d823d525abc7290e8a16ec48e4b3987b612cc1f04b37a2c20ab417e4a95952a1d1422d4b2b9a3e38847aa4acda4d60be4af58584955347642a44a958d2627fe3ac872693f71d1439f86e093f31d1c68c872893ef05d40ec43718b420dc24e6c9cd1f7d27ce4a3892293e31c4433349ef8cce16121b8c58b06e127b6aef892e8c9b1d8437c89470e961934311894a93d3251ca0f49e5822204240ec49e393c6279450281451401279609f81431421278e5058a3b027a28520b5d447055205ac4e949e1923a1c924efc6fb1391092e150824b005127767c78b8093b7066c29049d98df6147a4ebc11f1d7d27569b6820c93a7034418185ab0bb5031601b90df018927462f7957e818b00dc06249cf8bc64d5a4e6c2c51c6d272e93582aa939317d4203451d8a3a1d2a3f2c5e50fc90a4e8198f411e423edc149902290af1bec29147a7823e06b401a88570f4e0532479c09b11e5271e71382b91e5d27166c78ea1035a38024e1c199032b065401449c1816210124dfcc972b1d268e4d19504937b) (q (ReplayFast.packedGroup 6 0x18d413c95271f0e3c0c2f28e9b26ae4f0466c45cb932a1d9c14280130b9618942eb8547086615641f984fb12a237e22e5c237132a0a143b380130c96172c73d854712a243ca2e5c2790c96265414280e30bae50542e582830ece004c31a82b11b0e130c27d85470866157c0549527039a43444ef86531bf21a5c25685dd192a3e1c9b98e98992b0ac42de82850c6a2c9c4dc8c95197e4dcc9f44d87ab0e265228cc4ad0a31325662a8a451b0e3252711c4f719d213026d5c6a7262526564ca8285002632ac6d589950ec2388c32a4fd98e121b4a711c285002618843118dfe873705c41cd4dab8baa26526bacfd9275134b62f28d2c99df33bc24c8d7498e731cc6c2439b81e60e6a6cfcdab1c46367c71945f78bee520a510ca2111f228ba9edc0ad080942a607493da9a533e1477190a91d3526564ca8d292c9150be22781d705f9507eb1d940c932b26542eb83db07c2192427c828500260e54494541d815a07628d3c9f10e0a25ec8d3540993d63a6a4cad409132a33daa0bc6f9067d50262eb8995075618d49edcf851ebe3b8cac68db2a1972ba405f8a2081634584a1180b09efb326427c4517886e4fdc28b8326932b175c9ed90ca88233df420884171329500e3a285baa7b7175c11d828327b53df67b48f9d08163df29edc285167207dc9ed4a0d83be2832500c1ed03c628029f4d4651f214f9e7af89031d354f867b289031d414f7674a89031e954f1667b93970096414a694d3c51a52348426193dd283e1aa47cb53dda78a2ac29edd61d221d4f1626183e11a5317542eb8ab0988b31141724d219a523d9c1df8d209a530ee41dd8d2888233d942088f5ca2ff3e4c74249599dea16144ac917e9a5b164c9e2821499cb34b41628ce4a77b42bc0089524a75f3c3423553a985be4ea41724d4b9a964b1a9d2c5491d1e476220ec41d1b654e8e7bb8f8708223e0a300cb8109b6138c54842118c0208429cbd0631ebd4e267a58aa71d2941be00c906ea70310547bb4bc99a4a2e4e0be8e2690b328945e38aed17922f145b98b9303be2162936d17524da457a9b7c75d0e46156298ecf1526394db621880d4a6d31dec7a552a1a5423cba69bc3bf1a6d4d9e2f29356a6a70e5c03a4d93994e458a124c24904e51cbe318872f01ea364a8aed15d03b14d3e7c38f03228636ca9a5d2fb1c4612447b55107a20e2e8a995d4b10b094c966b48302a63b32641d094ab0b6a0c0a98bd38b2b8e09ca25bc2ff096e0bf2987c631261d4c4e35483a6a61f03d413948f5897223d425d530da2c60734593530b8e9625ec35b506f802e067c837508d801a423297ecd6905fd4bee246848f1c653dd64cb935c8d17081c7ba4685ab66518c093812513ca4342263c4c7159d159e34585670d094b5e1608f50a57f1bb434a52a78d1a24ba952c2652c294a867c482bb1d354a764988882a5271aa4a0f4f9b8c3a576a74fce9f1eaa0b047cd506baa860ab20f8c1f10eca0d4a569cad31ebd0c96498844a832b0c8c1928245032932469498c9093eb026c78c435fa0d60d7c24595ac86bf41ac4fa835e9ceb390c731847b1cd533ce73a8cf28a2b10ec21b851513914a6e97793cea5274f7c62a4f339e660ae471b52919d7e120c705528b858259b24e6c9cd1d4d4a26495827285d30ba45a3528795ee06345cd527d892240ea93bcba722122f6a2e6c5cd13e5296e0a2814314b5372e2fa895f072248d24cfc4771b9523f647e899ea4df1c443828e44a4d318c4b1e52659e5241f2285c18f0a15496e1c883f30b09495e83e91b2a4931bec290524588ae3b5a769c7491da54906a3084f8a42b10245534f7baa8600a270dd0cf079a4bfa704cc8f1239260e7048983092e386a62ec7632925312637c94b088b33dec22c8c5d24292b5e56b8c48a47716349328210a46b17d41ff4f37a97215ec79b515d8a3a4572918c5f50809486e90d8ec096631d643704ab7956e303409e8b30a22b1d7c88a522fabbe199a2fac5f10be948b64e494a91ee1060e09e81828f2b125c3ca522b983e4f7c60252298a2211b2207d02b081e37b2913cfe9154e3b22667ce9b26523d7c7c48ccf1c4d48964918ca70181486e5538fe09e131aacaf546458c8a3c228e5d1cb2a4d104e6f29023082640f290acf7b1b5d35fe01f8d7ea4271d6462052058eb21ca26f3cfb91bce06ac72d426d852a09b26f9cdf3035639aa778ceed1b46103c77851f980de587a8f2d0b30e7147563a69138a3a70fcc1d451cba5de182256bd1cb15ae2b6a8e5c4cb2bb135ee01c8d7a9aff00dc01d8d7e8dbf1d1439f86dea3932f3c5398ba313462f2a8e2ce591bca06ac7db51bf8e921d1c33c8930a26b11ec82a4ff58eb244d2765cff512063b2a8d7cfe112063b02650c93108a1317e38895eb0c250e2e62f8ca5157e32843a8838aa34b01bc653424b840e092a4b1c1dd12c523160f488c4a23b079c8d24e6583ce399276bc1dd1dad27b632389ec92e3164c983461f8ea2187a05ec66d01790456318897081cf039c08a49338d6a24ca6d2c6fd1b4919d633a911c92fb1d7c4be468f8e9e1a3a286d1af0a1946de213905c896f01c425b51af850a004a8d4c08d0112023c0098028a34f182c14280130b0915be0ef936e88bb15bc22e51a58c3a2d920c8c1ff032139962648e649daf059476b41c589c6071242cc33110b1) (ReplayFast.packedGroup 6 0x1bb4116828904e24c5c92c82ac99c70aacb1490bb173e0cb4ad3867f1c6509c611082fd03ae4c5a0cfc23707b504ce9d586ed002604cc309938b123a42bc006800f0022011c4e68b8128ca1d74a78872916ee338c15590bb033e09c47c084e314d109c61e784ed0aae08ec14481750d6e09c2671c133215e2734a328b770eba011c30995eb0d6a13247c083cf147b08ec4e0c221051104ce37689cd13822ddca788a3d136e43f4238846b026613b48b48ce31613569c5b74a3da9e228f458454f18eba150c4684a3d8eba28f44c187290dee20ba51ec54314792c2686e846b136d28f65c080d5105e316439c84ed161228f405f8b7293832e048ca8a8e84df09bcac8426b84d60a2229ac9c1283a50ea295c5350a56307aa77c533051151965c08a6916fa268c5b7460184423262182c601060a2a325baca6916fe2df4a328b74a16b16542cb8eac9f9742d4776820f0f9e1f6cb3a8fca9de342d4107877b1de21f3c24087db2cea402a98fc23104664c7aa74c481279153968c993c5a78a3e22a71cde309f153865c09389acd63e0296bcf8925ae3a6a701ce03064d019e033822a9ff735a449b4dc5a71237147fd54db846632629c3c0bf160d38ce83f8e329f7f1744114823a9f730f6c9be823a9f6b0e5425c4fb1a70e3572524cfb91f7e3ec47da847d0a0629226fbc44b089a1d0c92b432f8a620cba6f7d12b236609ca542c61b0c3a2a126cdcdf71b36158c6f754d9872218b422554d78722112a4ecc57513b1417e227844d0c5a0e9a734d05f092e11f472b46758cea586473454d5933a534e498844e9b2f534c01a803b1b2d534e70580371b013eb67d685549d7f382c75f84851d9145068128ec31e4641248a08e5a96132c2452a8e651601417e730903b08fe412275ace6b20be12148284eb1a07a410c23e90329a7f0044a9b48cf9a7e233c75a85891d61457625784ad22b93e9e4ce84509b8b37147d384811f6913262648b80a9a3066c6c1513fa27e3b029b2d46327a245b21fac029133a0fd2946c5b525193fa67f48ec08577197415d9364a9733a9c0d88d96a95b16c49b55365a6ca083a71ad51f1c6a2a62a51c1d10ac1527e3ae9200a93338fc72e83bd19d528f651e8a3aa5370f2c94d54978eba1bdca58525783a2157a800c69b200128fe5c08a3f09d228128eac92f1c893eb60d781b11b013cce38287111b4138d641a8b64984f3ccc15f82b31c390ade15b9628860b0c145c04c19983a37e25f8cb8117e22c2c6138c1923aa28fa364c74f0d9137166e28fac99c7055471a4cc18ec63ba2657c1d1068931c692b83da8eaf00cc01e8ce28d0747e438b928a8a5f1b0434142e98eae14bc17442b7856e38741618f46856f0ad415b8e60949332bc5248c7111ba3302690cd212c650c7e18f874aa9270ad47055489888a0f6a835d06b0e952676077899ca6734ce42b3406b80d611427f4c77b1fc1359e8268fe9077a359aa3cc2a3231d51de0f68ceca8971144077943a87db1d0c1f65423aa8653b22ddc7430b750d1e3a0834696432c84a1353698732431a651c46b2166328caad4fb3a51612f26e2cfb31b894bb606d859525d944d6385961f12f618ca51eca05146a399451e440f9fd23b242078aa6a0d716dc31950598b56587a800c74d29a13fee9b490b49fcb165c9b282149fbf3f9481b848120990d5e1ab835d1fbd2a3e5468c051346307a264c4c909c62a3a5a4d03d2086124c7f04b3f923a1ca218fc1d9063e41aa591cb491646285446e8b3e9fd712ac9d74e138dee384a704cdd9163534fe46785970b1a401260ec7471c11305e786916a8afb57f472a45778aee15f2295cc1d0a5630522bbc577182e124c7f54c178aee44d47fd45358a6a305c2948c189677512c55542e98eae0ba459d46738e824a2a191d423105e0c8a2becd3f0afa400423a905886470c8c19086732a7d14be59d852f0a762d2aa33c4811fc551960f48cec984b11f47ef45358a6a14bc612545b886a11149e7544ba3be18faa1fc46b2bbe4ebaa1ec0391b2d4a2e3a287491bf127062f689c09fd711f47f549bd937a4d727ffc5ed1ffe57444314fd392f616124e6c9cd25163b241618e0a9baf503422c4d53982653fc601464d8c1619325f2cd5317ca3f4c1db90049b071bec2924c599b06375c62c8dd2a8732d646848ba4a86b1d6c0de8654a78b3d7c2408f7ea78328bc05f8af68d8b1d3ca6b874f0d894dce48e8726a62749ac16f50a98a6e4f7a775c60521e225ba6c3c01129c534e62f1920699570a140098caa93bf54ec5d949ab8d5254e24afc0111d1d0a1e258930a83f307e40748d8708120a1c14289df28162b4c2f6948512be0a0c13c95270e4654ec4cad161137236b24afc2871b0e502c2f68ad3081252140fc89950ece0a1400983e109da0f6c2ab89ab2af6587c2a1870b0b6a35a4a1d895f003e02b469c4d8793be07e431a90a893bf0a1406a8611050f07e411d828713be0a1431a93c52151277e4ef828783f2102431a823b21522654142910f01520a1a5c4c547171107e632781f8997f01f46924c959ace12046ae41f98baa07e2561d0390906397a26fc4e109be2b0a0fcc1f908120a142e5c0d519ed07e62e582830b7a0a142eb8c951f0213ec64c8bb3174628945398bcf170e01f40fc4c959dd62c924efc28501a9172e11b85cb086e))) (q (ReplayFast.packedGroup 6 0x56ac14e94571b2a09cc0ea919c87eb18c452483f4860b07bc1c881332b0e10245a4830502aa27325a4cb491d3e44fa658c4e914a12b165628cb1134632ca117c60f045d33268fe86f707f2515a1c8c1ef026610ac6c1839096eb1fd41824afd9576486a3fac9cd212a3cc21c8c1330a8e07bc099842b08120eacaa3921a83df004c09981ef0eba151c394891d07da4a8ca7881d1068e1e842e88de70fea0a240cf822d072209cca2495f9086928f63798a3c94930e4c7d341ef9bce29240f780130ebe1ca4116823716e92926099842b1492379c0f780130c1e1d7c27c928b0ebe09d489a819e949304cc6f38a49086210a488783ed2b4529266f381ef0266004c52483ed15fa10843af8729123a0e440cf4afd886a0f142254a4983de04cc2128afd09f108be8b181cf0ebe25f41f68347126e53b20f7c1f7045e29240f7910f09f212ccb0e4a49826608bc217819f03df08bc0f78d872b660b92117c3ab09f2379c11783c5093e08b414482571b8908be0f78de7042e13e40998e85086a17b449983ed068e3bc425784ab27a208bc52482e0845f0f6c11782e1191e3322778ce851bce07bc09984350bda0d1c1f6821709f207dc00991dd033e0e5c1ca84b3211e50748ce419f846a067a742c13303de379c21284f9056208dc11a83db0acb12ac2b24de7826607bc458837717e133264de85ef2b552fc61588bf0998f0ac49f34a4d998e293466494771965275601b89d49b8b3dbc9288ee2949317441e595f2865b0fb44be875f292907be0f787e902660cb41e783d11fb610ac0f7801304760a24112875d167d0cb60f784ed026617f4009854725460fb43ae94f103a21ca49d781550df224744c1832d1b8a10a4a6b8a489b8b10d48af828918e3089413941ef82aa07ba60ed4dd03ae4bc25f8c40907564f9a5bacc1d09f12a3e11085328aab4a943a541ef826617f40f7842b078a10841f6844b1fb6130c4e68b7483df004c09981ef151e13e413a8bf10aaa361cafa83470ebe458c88a87290c82073c48e84c10ba216e46474555898617f4549855497e3273411b822d166f183c1f6875f18312a4e7d68de6951f2a4c0f781330862130c2fe8275151d2bf68fd838f03a2112c3a18352952727348488011008a13e40f78275046e08b41ed8c99071e2a4c15582b695271bccaef871724e52a3e7138db31ea206ac2aacb0b161a2a4c57e41ef898613e463882890c0207bc5c08d9f151d07be4e6914f03de155459b833321762fc45d84c718a4e130cb2a919524552fc6a878a6e966f2bdc1998bac947f0494260440fa0f23daa173c9031ebd09c686e84f882672fc413891c31b0604cc1739163039a09d400993ab17e21d7c8e18271226e1bb416f812928c646a497383e1261a24bc88593a9123a54349d2872885cf2fc409982b105ce184c10b85ed01aa470ca0f42e785ce2fc4138875d0ac207448e19341008628fc1f042e797e2470c17382710756103a173c0d504e22fc409982b10dda0eaca27954705ce3f848d793ef2af9103eaa38b491fd10b9eaa38e851fd109c65f893ab0dda2cdc3ae84ed0fd20b9c975861304e21adcaf542718fd209c414442e7966e1bb43ae813305ce103c3948a3d8df24ea2207c6ed166e13b49d582e70d6e53c45f894632876470c09980131162587c021892f18e10b9e59b94f117e2518ca1d86ed22de1d748e1813305624eac1d5801305ce0b7c4588295008628f449783cb159a03542078dc5216a32747788fca966f2fc40998b370c2617b410b91c305620354a0fd3d10ac92cde59b8bf100864d064588132966f2fc409993ab0dda004ca72875f22c60b7c0e68129166e24bc8858233271624749868729275232649d24b37a9ca458c0e6827517e2470c37683db2682545406a91c3098617f459b941f08b154562a4941f23b1539606a8bf1238604cca72910b2a2a11648e45515a7164eac00986ed125e1c5caf184f92752543686e8acd193153965f891c329ca0f6a638cfb918e208eaa72c6ed17e24d048e183ab29c907be5748af715f207bc507541fa8c6507aa81c0bf145128fe51f8288a4cb17bca949252a4b342ec17a913994de23e453e50bb970623e45c54bd197a228a2816d265261d2f465e88ba717ba2cd446e4e338e2e1c2c143961e97e304cc172917117e1360e11b8ce297e304cc172823717e204cc1728ce3846a0f825f8c13305ca08dc09982e522e204cc17282350c262fc43af87e92bd63a241ed45659efe3e247bb8f5f0aca36ca5f8c13305ca085c30985ed2756004c48e938b2b8e0b843768bf10eba13b41ed8ce329aa0a5c9854bf181aa085c30985ed2716571c15893ab0dda004c0fb8bf107b6338c1cb84ab29a215244c18eda97e32fc4aa180f50511338e6f7828897e3004ca6a4b3796ba2f2c5e68a938c3a2804aed4a838a6a33c4a1d413382aa04ca51fc233262d0c7e31880f5063d04ce09987e9166e04cc2fe827522c62fc451f81db16fe3e6c5a94a0183d22802098c2ab055204c48b04a3f97022fc43a7902d147e13a452a8a9322722a0a59bc1330ebe4eac3768013139a42447ed80450c264e2c48e80110bda57ac3948b370d6e004c8b187e9039a08dc2a483e1095a360a59bd163039a073c1168b36826704cc7ed8ce3232a2dda671c1330c264244008938b0dda338c84880112716) (q (ReplayFast.packedGroup 6 0x19848a3968d020a01742d185e5005a026403e85c711121f6c3b5819125b2059c3e3552995c218c4577552195ee244c31086232a322bec00a87492d1154664d1828315d1543e3a1874909da54caa66cc9b299a0a2276cced9220520b6416942d85062be2416ca510e9e13a4a828875100222d441681632a1e1a74aaf94f315c61b2414581390cf60cf4170482d84ea2b844168281141d20b6a828877210e07a406e810500f25a34572889f10e22104892887510b613a43a793310c3a51cc20a844104be16fc10d821f19321f84579882d2cc14e6613a8ae0a67309444774e859d0a0f828f9cc631f01477e288942c8aab0c6c2aa49ff929a27fa121c5e5048535ee6bf8d7a920f241c8ef91f2a2f31d64272860f22f1419e15887f49ff34ce44374df59bea419a53cc74314f13f5e99e8fd69beb37d4ac98ff89beb106420b8df49ba727cc2ed412f825e545a6a7c2cb212922fe01888be989308b40fc49978b0a3124a4144b3932e26f2038c4b300e101ae9be806b04550eb61dd83ac992726ac4944c8b94a22bdc5728fcf15f5315603e9138875b0eb46a74a459926315464588dd1489267e9cc899f1ba554563ae8547167d06d60ef80bf03694c0e040888d0fb93f0e3a095e89e731d3ca8a4e398b8644126f9cd6b07b5345e68b8f43077a3ce26e1cdc3260637ca6e1ce391b8606b47e155158ea62fba652cca509d62afaa6fc73b29bd51fe060947f0dbe13944ff548d8986551ca4689acaa1b18745fa54f98d2e12a294ec6130bda4a72a73c60d1ad55396a3a959aa9af10bc216872c9f570e5c7d54e698b6247f26b5c3a509da0ea2565c7190e1a183c6fc45b18b622b2a0bace691ad501c603881748537007c14d9456a20b44145d8549397822e145d094f914e15236354947e9f5724647d55073ab4e41cc5844c3589f258fc27f4ab9986a2ae40b48a96a8c312944e48724a87712d42da866f0d6d3f2e9c98fcaa847539c2e3541f8db64fba9c9c7430e8e1c9a239c473091240ea8cdd19b2725507637c94038eba1c9a4cfd5c1133d4ff64bd83a6a7df547434a518980ba347a366d1890d994e9623782e2a71b508c17153699c4e3d7c2418f7ea687518486e5341a08a35848078bfb1d854c3603983cb04754b26b3893e0988b15ec62251338e0a1c449854aa3954644ca956c3cf28d5404e3498b3291fb23f480952739ea63d6c2408f4aa027463c5844d65a02635947638bfb2095380e0608e02a44b18cc912519d8e3246728d1cb0916ee2df457191a316dd0c864778320a4c709dc2e789ed13e546be7b287af1c594676af5913f8e321c34653826920d52cce060891d24092c7659994ff1639419654989cd15c5401633984c0a007419489f90050b1e400a89fc5870b12401a89ac3b11c99446e5758333174144568b489b8a1771c3428f50b588b22eca839cb8f06622ba27f4d20d04e64c3cb1747778b2a1dda7ebd20d04753b562c685890b0e3b52159c5e5056537662e18dd89c034eac59f47958b1e1e523d4cbc7179e2ecc5e687a91785309e6138e9129263a9a41ac8351c01283641a8fd703ca29023fec1dd14190d0e3fe83429fc316d41d44fd7906a38045564b8397064f7c5c54fcb8e4e500c9b94deb9bd6397c0d58fbc804b4b240124fb5979e2f2c539950f170d091e386860f1c8a161412395969947328c5904fad993a4f72700c1ed1c013e9eaf58fd281cb03740728a269f1f17ac14395ea9f173c3498546b38d664be27bccba729fe2f6a52bd48d14ad3d8623f8f609e6357ac8354067a71a019a778c015128e4be2777c3c5089916ee3a085ba9d3f4e2496b8b809d0b20fc1ec4e3582aa260a6f3c76309e61b9a4f4c64f13d102b60568ca09b8b047c23f93429b071634b2985c69a2317643724cf3846608c41f04cb3a8c6243a61dc0511161303e8078d611d86498c8224609878a41ca058c60901612dd6093815286bf130c1af42f389b60bca079c0f3255911a60cb8468966f1ac47da49ab8c5a4da2124c763135503b6076824895bb0ce49fe411581ea0452137c5f304dd2b361038d10831306240094ac98dca303a563ccf32c2505ae336816a949b0eac61d4a498e923bba4fcc75b1fad1e9e38a8f8e848f081c123466589ce2b7230cc74313f1185e1048acc85670acc33243918676446a182c29d032908be30b861910fd06ce1828133072207bc009822d046e06cc89b8a4d072208bc0998a4906ee10849e881b3060a07bc89b823707da17f48b181d10f4d08be1c881b3060a07bc0999137046e08b4009822f149b2cdc55d422f860a29247ed82e1072206cc0f78133226e08dc1f684210bfa458c11781d1026a1e9e2278a4c836704cc0f7958702662924210828920fa0c1411b8377072207bc2fe801303664f445268abb068e4d920d9c13314921084144907d0bfa06cc1828a491fb60b840998421051241f411b822d07220fb41bb842f03de17f43d38cc9105e29323d3c2e1056214cc09a8f8b1f2a3de46db87a71c5529369c48eb11499292618281ef1b050c16099830506ee22c452441b39532547c71a861b158a06cc56484db158d2d2655d8f80949304cc182837703de561c5ba8f80860b0e44099830505ca0b7c094822f060a0b94342813303de0e4418284350bda0a2417282df002622c4a31808d07c2174411988cd07da) (ReplayFast.packedGroup 6 0x19ec0e18ae1018e2bcc0b28ae9070a2bec1aa8a0f036e0184575807d1c221ed4843881a813f0744951406195d2031c579821f0cf60e1457d8355141e1d8c03084f3013e236c57c8ff70ba61c7432a409f818e2bcc10f867b15d20e1457d84f3036e027c0f3816510261ecc42d9211095201dc1c185d907bd027e0e18ae1018e2bcc10f867b070a2bec1aa8a0f01ba079c0b2891512221ccc39d86a10d46242c4098817101e1ecc0e591250cc2097404f814103ce0594a489211023601e403d876f25b10e160f384d71e010d5610f828515f2031c5798c9b15d6135434980c715e60594a3a8360843f0e1450781e5018e2bcc1aa8afb15e239945748283043e2be21c2c35515f62bc406383e486ab0d545078385018e0a1457c8af315e2132c1408ae903ce2c6c8ed9210870b0d545078c9b15d60a0457481e703862b841428af90c3a1d8c0638af315e2132c0b28b1b1026216c01185bd076e53e4370435586aa0dae2798d1086ab070c57080dd03ca031c5798af10996059439e8aea86971b8432a86a50d4e143213dc0dd0c3a261a0e1c0c715e609d457481c31cca2bc20e1c1c315f613cc0638af31a221a4c578947502aa132c71541c3818e2bcc57584d504ee283c13a8ae902ca38443d9881311b609e457c41b7818e2bcc0a0c4cb15e1031e0638afb02822bac35481c28283031c57d81412aba283a0a0c14115f2031c57d84ef0d521d8c0308345226e15643fd81d115d2149c22a874b003a1bac2898aef15ea113c1f1850910d2206458d4141818e2bec489806109de1aa43b185590e961c2c2e48654818f050457c8767018d05060a081b715d1031e0638aeb09da4c4450781e500c209f4577913715d21d441a58817109206dc57c827b0706342413c8ae084f7031c57584ed226e2ba40db8af90ea2018413e8aef11ce01dc2eb83de836f01840638aeb04fa2bbc276827b036e2bb213ec4ed071e39f4a518450836f186c3b581b684f7031c57584ed2b0d06de8628a0e8283031c8188aea818f031c0a08a0f02322ba4a16861d27310506275828515f2170c30e8ae11c1209ec57440c78282283c1428af90b86031a0a0c07d03ca0464574814115ca06dcb3c8af90f6a09f4843817f8f022b820a0c17f02322ba40a080dd2731050608c8ae903ca01f44c3810515f21e6c13e91252a6504660f2807d09d61d447668e7880c3185408c8aeb00c22bec0a08af9050a18943138a0f15de2b84528807d03ca44343cf879b0f66216c89296792aae19845728af302ff086c64c414194a20504507806115f6185408c8aeb1a4e228c3d1807d03ca261c88680dd2a5105060308afb02322bac2e18615018e2942030c06114a20d542de843d15f21854063c28115d2079c011406194a2031c57b84e109de2bcc0b284c302322bac507807d03ca0184577813b81be44341c2879a80c3294450781e502322bac03e80c715ee13842778af302ca2bc41aa84c30b7a10f457c8615122618c43148ae101ba04143cf879b0f461ecc41891250ef2228c0bf83c30782097c12e809f0c7e25b409d814106d6179432b806089c30d542de8a51087a2be40638af702322bac2708a0f00fa1e443188ae11d9e1e3a3c8ca0f15f22bbc741878fa26e2ba2270c0c715ee1d0c98843558e861d243738a5109c218a45778cbd018e2bdc08c8aeb0e8e1d0c2778af31b4e0d52270ccbd0f1e18b457787430e8e25ec52880c715ee046457584e109de2bcc1aad47502aa0d52270ca5102321384575478faad6244c00a44e1a8ea055457884e11cb110f60638af702322bac30a82850c4a189c5078aef15c2037c528807d03ca44343cd88412d62110c579838309de37440e78344818f152c0638a5082331d0c52880c7087a2bc408c8a0f262213b41f2c79315e504661f28af914a2031c08c8aef0c2a037c3c78af309da543c89b838315d22694221478f94a2031c21e83e50f1e2be23b5c0df03ca2c6c5b288170f462124a80810287cb2bc452880c70ed6150c52880c702322bbc3c88aed087a138c3138ae115ea32e41f2927120462114276885b26122bca3c8ca51018e151c3b5c43d14a2031c3a187a10ab22ba42768e6515e510f657d85d915f61d245288de7018d0466147843c818f2bdc063879115f5031e57b80c72a322be2063c4e92a62283c6fe8877018e421c08c9296887b10f43b58af70f96031c507953114a11f2e57d8a510f231e44578476b94a2189457c8af30ed62bec3c78a0f15e21e4e73287928f1f07945788e65043d1dae312863129990a3e1c7950e843f1d345748af12b6e2b8ca5f87e8818f29440f28aef0c622b8406e862515f2185448a8911134613a4a828ae92bb651cc43888770b7e449484391470cc25a34082882d01321794016805d018e1f2c3c787db0ed6064410f828f2761046665881ed2a42443401680df0e9e185448a89112a9e4b34438809b224a2104221805f14a2268c574882d018e1e3c3ed876b02be54dc08c94f2aa6f1854b3a82752a6719845705521a10e21dca828a508f23152c3c8952115f11e4626e86b90f22283ca98d53109ba2bc2a98c28111f323e4574479385022ba23c8c1e90ea6185448a89111bfa576c438887710fa44944209087113e190c2c3816715c218c45778793259a521c94b807b082a026c3ee8791018d059e2c381e901ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26dc6108a8d05d6307a6e6c7170bde081c9454ac5958a023c2f7938b021e1c7413b82512a4e003c6ce4d9393e219b41329264958b1c7c2f78207158a1c1438894b10b0a19b413b9264958b2b149c589f11292081c2f7926f0e3e09dc11d926504a20b4400f82aa958b1c7c9c592a504ca01bc0079265212219b44a4823a85fb193c2ec95c72716364c17e8ac504ea4bc460e81d10e8215848e44ac585fa193c6e685d918c63e0417ec2331b26326432785d9046e184c2f5857f22161bb41e783cb064a0bf46f3828909f21d7437f949f287e1c8c38e8ac5056251f47d64ac582aa2b126f3cc9909f21496ab887e885fb3264ae3938b04ee4bc460e81d503a2075c3a082fd08de1494920855f0e461c740d94d938c9e4eac2ec82370c2617acae386ed1b260f3c6f38d1d8eba13b468e4de79f6a4f9a6c9c5d91b261d748f94d938c9e17646c991f31b9b44dc86282889b2708cc32785d92b8e4e2c13981d10ac247ca62ac7591de2484a564c6ed221624bc44146338bd218ca46bc4bd097616d41d24105820a44b41884833806200ec67546e9877e35521cecc5514410e6624288d6870700ac067906886df18b4225844f03a216b41b785b507065364316844b073216b42da960887071d8c3a586e10e0e157a1b7d07d1b9a18b422780ef08960e642da839d0b5a220ca6c85790aea15cc1b783832cbe06e21c1c62d089641f4441844f03a216d41c18d9305110e0e2b985750af218b483e844b29b2220c2d685b50732113c0778dcd0c220dbe03b83832566438c1b786130506587c6538de70dd213d456c8ac886df445c419828315b228945d18b5d06de2f2a419ca25179e2ecc5e58bcd03da20ca704ce9b1bba3d7a6f3d26f2265376e96882e49ba31d74b0f855e9b9b18b4441844f20fa07446e69017226e0a226e6c62d08960e64a6c84fa9b87457c46f495584b23ad2455c041021e416a3bec3b128361df445548dd889241f44e88955237e005c46e4d538082414a693cd211c66527268fcd0d20b2176a649c2850026324a035c5b700d534264b381f899e31ab46ed4cbd9526018265ccdb3035a389a658d0dd0c2e3262036d20d261e01b47f449199232401262dc201275931261de8d5c984b46cc17f440f984a103c7cf4c25984a519c7c64c25a0f230923d6d27b14f2248a29ec7410e8a1d243da4375891614f20a6c1af092a00f40a687ad06e90a3e1478f3296cb14044174afb804a11ba4d7c9af1aa52be6225826f08992bde130823a95eb3934242901495e71d7c13f4af19eae347ca578aefa3123b7254fc08f07c11dbeaa18a9f0ede0bdcb0e4aed80de4c4a575c28525392ba620490ae95cf3acc7fa485f8bda217a572c1dd03c229ba571d32927cd2b86a2389cc81c32e045be80e116f12b164e689b716ed29464e19160941f3e1c9c08db286c713748d6836293ff161449580ec934b33c4055499f8cb651ba1f3c54d07ce38824cec96d13f526663ef87d30429012617282df00921f024c3c1470da5257e3b3864f050a004c4af871d0c163ba24afcb1f0ece0a14009860b0e1619246fc493f937e5314690493ba896509a48ac95f215d244e33984b8828f17ac62d4009801201e40a34911803e003c12285329217106cb1048f991ee4832473c1ab00c1052624581af02912376255933c91af00bc462c2c50ac521763ee93bf27fe4d1442e939c915b011c03483c90121217e2108612894f0f1c8de409790be072c04b84a690d31634a6083b711ad21362c683b700be22fa422c6ab166120c611a8c48905b08b440dd17103f11fee08589988fbf224c98347cb8b0e171492390e08f6b1d2c36992a9123d1e7e9548695123e19ac8b64793a306318a3c8d1ef228d1e3e4ce91fa84ab24ac12a478181821d642e793728edf00a411382ae8ed71d04b4e473d818227fa399c7130e0e199c99546c78ea21b1a377cabb0ddd08462c982108dd722544f746a18ae64aa44f046298d2613ea111c2230511189e14485c984ce08ea29cc72507ce1102286c203051208b49444509802613ae495828888c34ccc8b786f30e4911064fd872487cf1bd4379896c845f4c7497f411f976a2e8451188dd177d038653484e903d21d3c2a586b9127e24ec24f869b02ca13ac5bf950521f63f147ee924b28a253cc4388589090a196c42080e1114e4f22070c11f005e16843b6884d045e21fc9ff846107ce038422044eb8a960a0c5be8a69050a286c76c8b6e89c3540c5e244d7933e373221ecb8114d22dfc5b88b5304f6286a1f2c34d03ed0f0e29d853917b50f0617c822a870b42cc2bb43558e5e0a22185c8dd15890bce6e18060851f1d6c382860b0c8e27c4995427da1fa4c6c969421f8e5a0c6c6f441c3846240b20dbc28f04f905fe0c7919082cf08cc0fc406180c229420a0c877039247a208dc65d023a22b2030c06115ee2bc426e88f90506046c507806115ee2bc426e81e9122a244457c87531bfa21c443b887d224a421c44f814104ea2b840bf861d26621984a3991470b0e4fec0b385e50fbe20b49ac414180c22bdc08d8a0f15e213746fe8877113e421c438912510ea1ecc43e8753068207a448a891102c6050457194bf04ea2b8430e9331047a0374a39914715ce1de40b3830b05e505060b188c482370184a988af680c3018410f80c78f421c843f44061843e) (ReplayFast.packedGroup 6 0x1b9a4f4c9e9124e1b4a693c273261e320a4d0c4ab2775260627883de907b19cc8b645e78bce454c41e93c6911b01744c086c1111926061df8980911b22344d0459589321654a154d01877a33224aac4ab12a933c620a90e4999300f424c80da92ab48a400f914888ff107c822425992aa096424b847f20a91dde0f093d481b71ddc06d4cbb876e017c9814c97a26a33aa648d15f2a4e49e46e34c779e5249e48af47e586121f9262dc04b1975169e1ac85a6983f1a248dc88bc959b20cc705802f1a012b1655886a90999222630e825e800316842e3923b11120004a7b45c78b420ecc2e34ac38b0a2474af5872a90a310b406a44d38b1e2144437438da15e003c0088f368567164c15943898712134c1c64a51859a511a428c7d511321f5c01d82c50cb621444cf47fb8af61fea506c71f1b2527fe0608a5086bb00844ff425586ba316a103c20704a910362c8840c940f162cb28417f8a6205fa4d2c6af2cad1a2e2c1868a84471d7411141678472059a41ac3671af51ff60778dfa8c5728342a5883483c7078c3fe40e7811e039a076c62b01d901961428064921f501c711430581820c12484d18526c9146628c8e8e91bb106c56147fb8b063f0215dc597057514be2c4852e8d1715d467846198eb6469a25ec5ad1a950ffe060937287230d7c73a41958182065217dc6251cf50a9600a8de882bb21c4892887d0f8e097c0ae928084471bdcb3241378baa439a056c405015a0ffa013c0650bde081c111871f0e0a04dc3f48026826f1d7477887e90511009e013958700ca0a2413284fb0eba17bc10381371bf1093e0ee81df03c2281a111c0710bde081c9099587004e17bc10382230ce613ea122cec51e9a3ada111c0650a8e1e843ae8027026e0a24132874a826f151c17d4027ab0e019427980270e0a1c340f74027a54607342a387a12b0e13b40138dc3026e1c7ca2b94631d1632f209bd457003e11b4a31915f0bde093c83e80650bfa05d45e840278eba01c409b84212a4e0f6c4bd8acd004e099478640278eba01c409b842107b625ec5668065085202cc95181cd03b6151c3d0958709da130c2f78207257a516c722926d13e20cac19d81551306088c1228027174d091640987b314ee53940c0422382aa260c5bb41378a8e1e8403282892b0e151c0328071072210d41e28377254607440e787a1040e091409b8029044601d209bc5472b0e332495181cf039a1d7427684f301260554152813704ca4eba152c06506260a9434a81ee87234ba4053961b01c641f4a7383da80e3151c3ae9587081201941c883ab079e01c437c94b1159a12f47ea95f925d245cc13289f115c512f63ae8547079e01c437c94b1159a4a8c0e683cb09da549c059842925de4a6c48789a70cde15521c8c5470eba561c1c884ef05f636821c8c5470eba561c03283910e3e1c3479e94b10daa42fc56682eb062619e425e82652a4d12f6664846d0022361c6ce43918a8e1d742f782070c32374ca5882fb8df20baea2b90db00e10a6e6d094b122f1024e00f829b2842515a032c09300ca4312049c065158a0bac049429d8dca3a7a049c2fb00de12f403285ef040e09dc97492532a4e499414e86f911061614b45809324c652c477a88cd0e2e2b64128cf551f2a36dc0d880608127081c2f784bd00ca09dc93282fb24a60a742c2806f2716549c441839104a2007c00b800f25d22bcc1588ac528fe024c293842b0d06349c55d8e850f8247946484093a8fe5a2c049800f0d162aec8bd8d9c8d17102407c82f325d6242225ec5ef06320bec13b92532afe508217dc27725d25a2c17d8065271617bcabf92532a4e1c64391868b04a2003c00b92e9040e3f244d284351e7a0f1c3228b4885f709dc2f78251003e003c97482fb27160194562820724ca43f415586710aea424483391792d1612f407042fba716081c49c85ef040e09dc128925324ca005c00f80ab26490bae11c86e5015f023c640406584ee0192038ce8b18ed0196038808f00ca0bea055d0750b0a08a4155406580e217bc1288239015e2b1400f8759108a3c7403287fa80e3494c37c95270bde01c49748ac5040e02ac1758759240a325c60f90bf0daa52c491288dd15f1325e9298ac50df248142f78251002e003c4d242eb85d602ac03885ef2a4e4ba417d8c1f271617bc12880af2a4e47849298017001e4ba4103968b086a0f1427c9005134a20bc9324c1f9faa184a4d2c6f90e320cecb08878fa12208ea17dc4ff05d701c4a4f40ab80e2527c56292530bde09440579563015621140079091047608a42f782070b0a0a8c13840aba5d201c4a9385ef0c263f5492182071ad2494c37c8251002e564405585752a3a0a8c91290dd20bd02ae103892f159a38842d78c9680e317bc10387230e161c5c038925324ca0a8c8ea85ef158a01c4128872324ca02bc05592530546003c17590a307b61c5c38585ef040e3f4a175c72325d217bcac88ac500e2094493280af01563c1438b8c6e815708e404787fb02e60bec59884fa80e31c8c2f7820704a2494ca939265001e01c44d281f3214613dc27c846f011e473c2a484e523f242442ec8fb880e31c5c38585ef04a2005cb08801f001e1c8c9329527158a081c2fe946321463734b0f91f90c2a0aac87e85752bbe1bb4a8a909120ee1e3c03880ab022608ec4e685bd16e2)) (q (ReplayFast.packedGroup 6 0x1ede0b6809f0e1207bc92180132ae61d741bf95870f6e1ed4a0f823b12a309a414447b782da561c850800d013e09bc1bf871f0e120cac0f79243002655cc3ae86930d2218a46d092f70476086c2db864123ce524c6748d768c8316dcb088585125617ea137c26f2676561a137c16d013e1c7c38481ef2486004c2a3875d2b0e09bc3208fd90f6a0cec8af83831b4208ea320c09f2b0e09bc0f785470eba19044cb823a8c831d24850800f0aa909be320826f014230f400780b31dde4282320c75d02da1c242db871f2486151c33391751d0a0e0e1bb90c30871027e2a3875d013e0e0c39586f50df2520c236d15f08710e0e2a3875d004e4cec2ac409f870607bcab99243051211b43a3809f04e511b60b692430026151c3ae872b0c1e3bc42ac933b0476265c147438382da490c00985472ae61d741448269044a199c48e89490e5509160b690a12cb61a520f7c16d2486004c2a3875d00a63f6ca29869126024a8c4cb855903a22e2499d83c503de49ec53c87b7158507beab99243004e14320b6c54702da07bc7c48f8308fa3dfa0b6c75d02da184421086ff03de2d5c23885470ab211b42558df71dea095c276952509de34348de93010c820cac4a8849f267610bc2fe82b12ae6490c1c18245023d0e0e2a38611004e27843ae85470abe07340e88611004e02d492183831cc2165c10a87cf0eda33ac72e93451c992d5e2a381ef02563e245a6ce27092e3e0a4f0c9e11b7237b24f0c061035a45020b6d2430026151c3ae84a50e4a520437a86f31c265494008816d214213b47fe495193c21d742a38951132e428400893372ae6264c2108611004e157c37f81cd0c8220bc47749938e5a505c3924259990e09645a68e6092a3264c2a395730eba25449518559039a4cec27689e108de384c3948725004e23ba4f0c1ef0a8e05540ba4951932607bc0aa85472ae61d741bf89510df21ca43928421004e157c37f81cd180623ba4e4ce4513952546ab9833f16ad046e2cb811a8f3b50a411d45a5a2fa116a123c4e508b507be123899303de490cab985a50bfa10845ab833b051241f45e845a58eba151c2af81d1048e264c0f79243002655cc396872513c20cec37a888704a616940598438848f151c92180130eba091c3088950848f1d742a389970f3a091c0f792432ae6156485e84ef2602428417182e5001a004419d933d29da54242fe84211bee2f424cbc3cf0ab11e762a3924300261d742ed951d0b5a1e7492b8ca08f3b176c2d7875d2b9254749ba9243002655cc3ce8d87132e0134a77479d8bb616bc3ae8da10dee1be4ae492432ae61e748af89c9001e007ca77479da66e1d742ed85472ae6490c3ce80270abe0744443cbff0511091e2a381ef0eba157c0e7888703de1d742a3855f039e490c123495192a21c924c9d60511d5221e392917d0dea24da123c0130c1e3fea0f7d2430026151cab9875d1802183c210842f0c2215642af81cd039e07446108ebd048e0ddcb2d8eef078a0f440f780270e1a0cfc05a8887180a264a123c247176d30866008611084217f4123957324863084708828920fa047a610c75d0a8e30042af81d1039a15647ed86112ae6490cb2d83cf09da0f440f780270e1a0cfc144823b17fe09a465b4c018a8e2a363ae8c00848f490c00985470eba0eac54690a10022091c392948113c21be4a4a92a3039e08a498a42478eba151c2af81d1039e1844ab9924307560dfc013930102aa51ac546801320ca0a244e0833f17fe091a602ce4520d616cc61e892b054637c2546c5470eba156499d8a8c8bcf38547168e291afa179c7124a8d8a8e1d74ab98a8d16ae0cfc37c87250842490c308828920fa157c0e881cd0c1e3f6c00980271df62ffc2c28671227e08ea5ffc62f18e12d5e92180130a8e55cc3ae872d2a2a2e241f682890abe08940e88b5718e222b40134a8da486004c2a395730eba2a34396951507da193c03885af051259142af4a8d9fb60eac92180130a8e55cc3ae833f0df21c94327829b098642f49948580938b27147ce81ad1c6127164e292070bca3c1a2c0cc0514763084546858117fd304660e8288980720bc0ba4c018e4a1be43969573067d0cbe5c08c0d160630446008c0315121d4409f832e990f096475a8e6108fa398a629cd0500624eca5f0d09b0c090dbe1b7936b2c712b566d1841b1ded131e7cb8be1098e2b5255cc3bf2a592ace55c8c8718a60d845594f3787be51aa799c22b1e2e04440714bc997923e02782c28b0cf64532780cbb50f862d6a711c4951c453bd6aef8f0c9dd32a042e18a7e9db3007c954869508d2101a767c59323a13b362728ca69d6f2edc5dc8ccd17753a7e0f2924e9d1704c48c74e85a8d610e2741c1dd2aa539f669985c329bd39e63488584982b17644b94abf9d362a2e5538f5e94b7305455f8a5b1515305609e813f182939d692d94d2802b1b5c36885cf2bd60052719d37d219e46ca282c3ab0a092be6977952715f138ae21190529c47124c7304e218562453c4e64e11a2362dc2707c95121b137ee0f28e0f1c2137a6497956a9bcf1384030499f8faa22644cf4dcd8136178c9604dc7a562524252bc5932641093e1278a1314ad0e3620f838c8d931a743644db78b164ada6cec1e72a19364e02e80330b16168c1de94229af712ac9634d4b8e0e1c4c2db46e7a962) (q (ReplayFast.packedGroup 6 0x38ec119816a858f1aac144962d098a131c56b95e70b7a241a150c13521fe2bec7348470840f1a8412780d1058e1c2438f87150e420b3406886a1049e3dc410382a102aa58b407c82f700c256747358e0d1cde38646c2964f078624d217bc66d0e121c7c38a8721059a0344350824f1ee2081c150962d041224c4a88946b02aa0184ace8e6b1c1a39bc70c8e430786591c2f2810f13ca207c0b994ab0d310b1e35582372bcd0a86068871f07221c840128df50d421c54384824f1ee2081c33682091256249c16682a106da19b416682ad0022514a103c66d0626248400f8206854356740aa8e0d1cde3864b278ece849f1a84390870901a219b416687150fc6532415590fd04fa56c4008801927fa428412780612b3a3adc72782391cd9093e35087210cda0b3415580112142034487e94c92b621f8c1af8c2a81b32c7c7c040d18e421c54127920101b213fc336824f0e2a1c8490080d904120c1c38484f70d6a1ff4495893102e60a1416680d1045e26342db8135058e11c206cc24f060e19b41669511011e03646e789e505ee08ec336964281b319b41669643049e023c39083070cda0b3410480d9055a3a4c008801f00321a5439087150e3e1c247b88941184238f421c90ae81b3093c0478307059a19b415080d9134242cc4c0869481b30b34127808f2d161c543909201050a0c1c33695110e3e1c24104815b0d421ae47b889731282034413485b723660364116843905d2303a163c0d923f9093e39082cd0e3e093c74993610722009419f87a10876230c0308a7316e60ba47a4424f8e3e0e443908025059a19ec21d88c306720cac145824f00c229cc5b98ba3027a0d0c16343078d420b349a8866d05561acc189801f060e1c8413e90fd0fc61c24369959d182e179a359c66d059a5324a88871f13ca0092350c66d059a1a521c8c025059a1c84336820907220ab41548e930022007c34a90af184210e21fdca73017e280a1c8c66d059a08241c8801107f6249c34a88f121410fee33682cd072204a400887150e1208241fd86950f6a42bc04f959d0e723962275ccb91f050fee3368339041213aa1c8c66d059a0aac38a870904120e444938f711cf50e463368339041213ac390866d059a0aac38a870904123dc43508e4483830fec21c4025859a1c54384866d187a0ce46c382ab0722270414486b3004a0d74b0d40259b0e038c06a8721041200944b38432804b0b3461e8d8720da0ce433682ab072227041898289261e038c06a8dcf016e544439087150e120cac21980a9135e33a458e85590d322bec012815b245a070258ed41f047526be166866d0476194e2ec8694872319b41048391124e1ff21c8c709187a038c6c386532159070656c81c1135e2c740a283908ca719b416682ab0626082432982f91da652f46844c3d8cda0b346c382ac98431c543848f71128248b260bc66d041224c4a54466f8cde059a60ad0891bf930161428013124d300e857801127752f868e688ea902b095c40a892a91c30994aff48079256249c14447fd8e2a1c243a5473989b230544d647038d2224c2281c50317c119be2eb83788a731d6429c44698c9e4dd430943fd8c1e18442d68dd2872727ec902438ba756176c0a390be84b3130c3728ab080ab192414280130bda329c4a3870d1bf2392c38f872306560a0c13c864f11c2549c337897b1f164df49858b2107161c0c1fe84690a42073406a833f24aa1ff43ce805506f22b6427a873917fa348464240558562035400983930336201c0158055078a2aec12c8de71b351ff68d4936a871717b48898405001e005c85793fd03f201dc1e68ff70aee2aec5fe838a8cdf329c39185ed0ffa19bc590845103aa056c9ed47fd850a004c2f6870d0e46392c65388e104f20a0c6fc871f015a328c3fe845103aa056c60b8e8f002242bc99c883105c523864a38df924d64a3423788e10a4202b2600c74f1406058c03091c1145127a638289e897ff17b482d84292d0d2f4638f8b89018224ba5c4c1ef0e0a43225abc33d0d3d2d1e388860f1fa52b569e08bca959f0b5c7ed45139e1a305c8b784ad0a261d2a53cc4ef0ec60fa205ad20b016927d656a8eec93c3317c59849c5813227d24cbd0d921e523ae97782888f6f0de4a4e4641a6be059a29ac8c30a6a11621d6c239137d07266b881c907720eb20e4c1c9076a0ecc6a041c99a6e3f420c2c07d03ca21d443b87b3210e06140e48e9e8c47055409e8e268c4303546f38db28707027c1bc4301959e4a645a342fb8c36488a15cc27716c10a966ff89f284df13b4988424595620bca0f7c71f01820a3a0d2c2b922a105b62c99202813f05b492180130a8e1d7404f86110abe07340d283772cb6265c5c4912311d606ec367824502b651241c141a58eba151c04f855f039a05b42ac861103de490c0098409237a51ac8508439001e09bc36d84fb034a0ac40dd8e0f1bf217e403089c51b65069617d86cf25520692137c16d0eba151c850800f0c2251ac21c855f039a490c00988eb21b2437c311862103764af415286ce813f07bc0b685470eba490c04f87090e3e09bc3db83772546265c2ac81cd039e4cec1228691059a0c0411d871f0a8e10e4348875d0ab2596c3849243002655cc2db85850be2270468e43018026108c071823b0c823b4c180424582da55cc1229157067d) (ReplayFast.packedGroup 6 0x1c8c38e864703661c5c38594b10c8e09dc2b2872315e627a478784c30b7a0674060871d0bfa07845298431046e2bb42c2860f0bda502c17e44318862582a529c5fd0e2e16f42b2864713d2130c3918af304ee078411b8cf883c305541378e2714c6078430e8a53057109be0aa907f1c4d078658881e7162e29940f0826f2002297a4f4c5650dbe3e04aa386478bb2159638e8723033a1c5c38594b10bb61ae49a385651c4e3e247af965518a115962b28409268e06740aa82b1046e4f9a2b2c7170e1652c42ed8565217e18ee32395c68acb1c5c38594b10bb6067438e8f8107d218ec7cb419d8e2e1c2c1d5819d13f20eac2b293470a8e1c5c385958301d219344bd936b298a155c2588dd12bd618943094565875615949a3864d9a2a3e022b2d197033b0eac326823913d2191c1d5871d1e364d1c31d95c7081210942188565075613dc24f952f095606722b2cf1b075613dc0aa952f056215924f4c3ab268e1c5c38594b10e460304b0f90bf13e61aa47c085ed097a3222326c71d16624d1c4f4463b8e3a4d1c31d864d166227a6ac1960701d1193631d93470e461c74a788a790a8e1c2c562864f01aa1bb4ae3846b217e3e048bf8de71b5e0eec11c8cd88c771c8c3f48547018218ec56280d513be36b44dc864d0c264e2c92e81d513d118ee9a387230fd21c74a788a790a8e03043ac86e52ad6211426f84c30aae4ebc5418bb7136e18ecb05940b15652b1638e870b0e46030414286ed1bd242fc862498d8e3a1c8c06082850dda37a4b0f86a90d2e1d643858f71131a2b140f994f115064d1c03088831b4e2dd46168f810716560a5baca7117722edc9228bba958b263438e872301820a143768de92c3e2b14a038f80931b1c7439180c1050a1bb46f4961f0d521d643858f7119361c8c57980652bc61c7414286ed0a4e30049d4889b042e184c4c685ed155249dc5ba89b6981f173c8094c0182aa56747134bff8d56317c4224bd197a21a34a8e4b2580962ffa3d7d1af0f5e3d8258ed52f27cd2bee1e595128eaf00fc3ab4ad7807a00eca7a4a598ae6176a510cb5316fa286ca398b7e943b42fc4fcd4b10bb5231e463886e93cb217cae3844a862f1d2c18b9494935f0f141bc489d8e0a1c443338b468ed308ec13b89ae8dbf279467989f90ed227941eb86df202e07d48628ff7039e19243b3936f046a004c50e808d0c16156438584df2c3e306499288b112f62274946815511fa3d4250ec27913f343143b490b72b0e1564372894a93cb1b7c4a2cc75216d1b7e86280130ed20f7c1f086df1fee1924215961f0b6a09e44fc917100ce08ea36fc6df013e571a36fd0c5226e0a242ac936f0dbd15663ae871d0ab11b7e862885f20fa004c3b481b30ec633044a286df12f617bc6f74769ab0e193c3ae93112716184c4f287690aba07444f4c2890466232a4f2c75d2622193c2ec894a935f46cc25a8e3292971c7439181328bb7059c2ed455ba9fa252ca3583cf21aa4d6c06583d3009a08dc34281110212156c11982e30412550c0148fab169126369e8898188de0b824a5c94b12b3535c9ad447388e640d423b9048929701344288d8720320cf4861893504665204299493582ce0a22495c04d1c55249e06580a70146221a490cd87218614ca082c1ed0209241e6c08e3f0836397a478c5ad1189235e38287110e9523160b393b88ba7080c2e990e711e1207e42f84211037194402a480d807200cc01f8cd6898f339467d44c5898a131c52c480787964ee23e2c27910bd1ace64c8229196119be0f581e514dd194e86e83a90b6a3092325d0332086121472c464182ca203231ed38b0a19179e00986111d7a27044a145d79fb620c20dec6490379175638387130e950df60b3837c827705940f2807d027515060ee956c8a3b4aac3e2451989da431226fc94b0c1615d44f4921289b311bc64c90fc89a7183c15244c7827e051454444c5827e050c58144bf8e3614e21c8cf712c2208ea1bec81b04750d7e66e83b51ba90bdea6590d0858f11440eb84be82cf0d7c2eb82c70baa0a1400982f715622c7c1be87670ac215640e781d10a82059c32590a1083e25640068011089e15ec23888d686fb2c9426f8ca485ef0bdc0b385d706fa08dc1af82c70c9e0de4850841f001e0e442ee962318723e621c8c63520823b049ab8de485ef08e414185d7058e0a147fb82f686db389c7c48f8709a63dfa1afc4090cdd0d0e5198a1d180228ba0d2c17d03490b1e1638166860f00c431e42f7944244ec65f9138858f17542eb86410543027c27f424f80762312086c5191d1e549442b84ad0a39018ea6580412cbe548c0868062840f29c45e08b851f9e2ef20e1c41b1bb905ae36d8d1926ea1cca068c0a725b50096350816b059a19b4329824f02d60344166866d04122a7c10393510672201c33682cd0e2a03440b5824f153e081c155871f26a20f8400c83390e4209f401287fd07ae56d4891843b03860a22103c16b01a2081a127c16b01a219b416695110e421c7c384820907221a54047820729920aac87e827d2b62004400f8019215e279421c8c170ffa43244a386a723a60f7a103c2cd0cda1a5435586532bcd05ae06887210e3e1c54103816b072258b426c416b8e421c2435082cd049e055438a8f7101a219b4104892712560a84867820706560d7c5b082c70672)))) (q (q (ReplayFast.packedGroup 6 0x8e4ab5434b8ec20d2a40dc66b1ca100d66bf8d91006a38123f8c5ed1036184a3d4c3cb1af5030e07c89c501851dfe1ad8606830b139c0c295348ed32e2c17a8bec8ea31a4c3c08a948e2f1d443a68bae8d073d6c7a9824f1d291a061f983248c8f267c437441d883a3e1a319c3bf1119181e01685871b99165602881568b13181c878945e8aff423499f42a18db60f3c15083788acb16b457d443d8b5a176a1bdc7c90fe20972122d4b525de1c7c388871d0c1e004c47582272ae6458c0e781d108a21134650862d1bfe1c0c42f84292b0205541bd91b509f209121bdd25f02aa07340e78ff30512089c8d483da844f0dec1139163039a1fa43af801304ea17642e889ed036627bc4f8871d0c1e104e4b483fd85d23e0a1bdc22722c607440e787e90ebe004c2ec85d103660dec3a4892f0cd63d64377437b889e0a3e2f689ee844f089c8b181d10ebe004c002837b002a0a3a1bdc0131c020fb41fe8450844f08cc8b181cf13a61d7c0098275046e00144f68b891c024b5c4be87290c1e1bcc6ba896d087906062bf861280cf0a0413a80670b6618ca033c275044e4df41198231045a086c102875f00ce06043f49163000a074420985650e0a199c25685b72c2243a4006837b149a081a2b2c75f12fa1ca496b8d75087912b63338948882716249d580d51c02442c4c38379039242d20c0c06704ea089c9be823304621d7c19c87230e1a0d342db9611001a41bc071818106f615920c0c21b040a1d7c307858513b20f8c42f949d1e01019e13a822726fa08cc11882050ebe019c19c87230e1a329c1a685b72c2200348378413095a183c2c2818113b112b630986ed21de1adc25689168827329c386872312e63b343528c4e80cf09d4113823304621d7c3f49163039a0014102841300ce162630784e511ae3102033c205275638044c3806688274df410d81b30e0a199c2db89491e66322c1ed91c31525089e3af82291962001411482270b1217b4307875f1e120ea4209823104661494486441381aa149458f84fd08261ea22c4c633040a2474102875f1c891596a4e84c593be36ca218c1cf03ae56f21fdc0bf00c10cbe00f891105590b0e2ec8844834f186c30e8b5e833b13e404783c5033a478a07fc1551c4e036e2628ab6800b03fc0f0872301821c5c38e80050c1e310406d81b301b61c7438b81e1000a183c39180c1188210ac2a380ff0e16023c54f83db09f20e541c786831bf218cc0aa819d84ae0fec15c40db8e3a1c5c0f080050c1e1c8c0608c410a8e3202002c19d007a00144ef936d1b65001601e871d03c200147c090c504b100f638e81e1000a1b9407f86ed0e46030438b870b0266023c1f083df15d645c43b48fa6800b1c8c06d832f03c236ec0ce871d000a513c99d9171135e389c66c8d8f139a33e46d8947518a5001638e80db065e36fc0f08dbb0b12069c07f819d0e4636bc01e8db50586196c2408e27086204cc35c84f30d024bb42a488a7000a1404a8d44318b12023c0aa8cd90562307a01ec32f01b636bc0d380ff03c2067439187170e3a00f4099843109da159201ecdbf2ad63c74289846f1c4e36a415b803d0b2915962a485110e46036c1978dad00ca2bcc191940b19390cbe0d380ff0dda078438b871d01aa213c9e5808f065e42cc78e84ed18690cbe391871d01aa069c9e595b31c42023c579960d109e130c07f93ab03c226dc19794f126f62ddc1ed806f110635aa197d3cb2b663884b0680c10a4e1524915804900962c94a6842c39b7e36b46d78db50586196c66441a7a68e036c0f087170e3a31bc07f86ed033a1c8c38e94f1034e2edc197940b17650cbe9e584710efd069e39187e90e3a53c40ce85ed22265214794899481b703fc0f0819d0e461c5c38e80b701b63c742b2806515e6069c9a384ff29e2155c5d993d70bda56bca428405260a4584a3182e5139a0cba1fdcc35136d069e38e8723033a03fc38b81e101b63c742b284ed011e02dcae3961f095a12c49058aa90303217c1ed40db9802191c38e81e12ad60674391871705622454a27851303023d6c7a992731e96196c01c80da83031c740f08647122a04e442284c3033a149c4c689df09e6018456a81a70a9e21d43d9818107f52456158871d0d7206743918e2705ca45c44738f5b18a23d2a323c0b701fe0674391871d0862159609989de886303fc9d581e10e461c7407c806515e613ec27c808f0aae482c5a2916107b6513c8b889cd19f22c2475740ff81fe10c4305872301821c2c29f86731ad21c740f084df0c221594323882d05ca0b7ca27928d02524bd41ed489b850e0f6a416c2350c2220b2323c28502aa389c03081ab1eb63d4c2428de68acb10c4305872301821c2c29f86731ad2192438e81e109be184438b8f0d287624548b583db046a3d44172846f050609e493288fc81ff182c39180c10e1614fc33986490e3a0a140f0819d0e2e15949b68dbb180203fc6da8513130103fe1588dbf0b12196c07f8d8f113608d46d78cd90902307a07fc2b11b7e082c07f82e5289e36ba2b2c4310dbe3e04305872301821c2c29f867303c2137c55d44318c161c8c060870b0a7e19cc0f084df01b2182c39180c10e1614fc33986490e3a078426f8611050a067438b934708624db44ef8dbf1b5e36d42408bb688633c349d7939f0dfe13d20f0c64f0aca) (q (ReplayFast.packedGroup 6 0x6640da8c9b177e0da4030853b14fe04fc0508be303122e343518e271dae351c22b94eb1ec906260cc818900de0f9a0e3c1b51a6a018453f8bdd027e063c0aa8281146203544e98d80836b063c5e6806117ba14ec5f584d505022fac0c78bcd00c22f7429d8a7f027e02845f184cb03ba28c44e9854f10e621dc3dd9087038e06d20ccc06117ba29fc0508be302ca06645f58f392381066653f8bdd01422f8c5f78e65175e1a6c0c78bcd00c214ec09f84cb03ba05940cc8b7f02aa150433f8e611dae1ec495f84570f762fa4aea95ed04b5066653f8bdd01422f8c7328198831f2f741b1813b17d6063c3a786b914fe07a40508be303123994adb84f9175e2dfc3af833d08d61bdc0308aed0e521caca458b8d0d22252475e82d305fd11ae53f818f01422f8c7328baf0d7204ec27c836317d613445f48d1308ae14a45ce90511ade25f21b1c0a117c6063c34d8a7f02762fac26881e90a4e15146708bdd17d221d442d8640831f02845f18a7f02762fac268816517de154c3b2806106c62e7419c846b0a4e15145ee8be9031e1cc48c3887510e2216c430817e88d71be40308a7f01422f8c39486930d1a2f74a3a8155134e11ac6668be886c72fbc03085530eca02845f18a7f02762fac2688165031a0d8c26e8b7f067a1a4c2968bdd0e622fa42a288d089bb01840c6855301422f8c53f813b17d607a40b28331050209d45188b6917ba037429b921922950d8e0308a7f02762fac26e8b7f06c62f7226ecbef00c206342a9876501422f8c53f813b17d613440f4816515be20dc19e8693146207342968551219a21d443880df10b621845eb920909ba2fa2296c5270a5a1ca437b8be88aa704ec5f5806109aa14dc5ee44d5958a2eba09dc13b177e29fc0508be32cb655cc5f78baf1cca2f7209dc0a117c629fc0b284d500c2490cab98a31175e04ec5eb92c317d22f740c7813f0a621cc46e344dd82fe2f72136ce751941028653f806115d62dfc35a80a104da2ebc703833d15be089c3a8426d84da2fac5ee84dd215109b65bf869314f102865ee855317d62fbc5758b7f00c204fc27180a1171a3a0c3d988130eee066669a8bae8143154c5f5875d17de1ad45758b7f00c2028469a8baf033214c41368be883332c4c0e240a18df2558cab087ed0e960664050426d82e62fbc030855317d61d7435a8aeb16fe1bdc136874b173a18540378a310c020c0c5b4821b0cc21fcc89287bf101e1a3c29d8bcd2ae61ddc5d7468f80c2063409f91ab2342274cab98bae8aa72fbc35a8aeb16fe01842a584e917ba14dc09f868f10ea21c4439887d0f6621843dd881922062ebc3af833d1d062e342a98c9915be0d4c5ce8a31039a06340da91ab179a223413a8be90dee15149048f310d3d223605b85010aa64d0c56f90dd173a28c441792e513a6433c1f1888d078a13fa35ac0610d6a1aa45c68bef02c62bcc5d7877710261ecc4bc8bdc95e71ad45c686a915d62dfc030833d15da1fa45f54aed82c63ce48e08bdc95d70ac46004ac5a7be2f7426e8a7e956f1c9c4f2c0050e51274e1fd8bcc8ddf274c5b945359d8e240c7f3444d869a0a22225c40901aa1162079c44b11c21c8c22681d523c2075c0e892ef01de0eac144833d033e03cc204888d1f9a2b8a079c0d50a6a2712077c01310be113422589e5064a03bc3a4874306ee10ac00980f3005232346fb86ef0dc60f3c37048e1800a0fb239bc27516c1181e53b8de70ee5097633092bb04b905fe0bf87370c81174e49790be88e717648de446d88e63ac21bec3d90ab60f7a1a5d56b06950d6e175846c847f3f6c11d41bdaa8e3e020ddc5d7042e08d4418822d02ce2adc142801306fa102411f93010ba64ad40de81bb2902301419d83810cae2384aa382c905aa4c041d58ab70c6a389c7c094691f0e36cc5628f6d1e5a348c7708f7306b6080408e8606958b3e142d087cb1e052ade5628dcf050a03543088ab710612b1614280d50bae059c3089434956f3f6c2ad842d132d0cce1998060906b2f345128bb316ba09ec5e744ad8eb23bc223ec7110959093e23e824e8c83132c320413b89aa04ea3fdc59321c11b9e0b893528d4f1a9c37345a783fa169a356c6ad0ff500d641a8034900f16b44034307807e0c1a11fc09f047d2ace3b593930e5a144c27c84c1291e1c9a102d22f0b0902ae10280aa91fb0cac47e4aa989e634723b7c2090edd2a5620a8d38950703047004a6581823f2a375c2030dd5297e195911494a715ec7c7493f875624fa220c7590881293606095148dfb01a498643058dfa0c124e5d15d1b11236697d8c7287eb23641fa431793960be418b4495858a3e8a23dc4951ce6391c23d8e66892b362c24a905693df1fa427c49e9a6d648340fc49d987f628ca4e9c3fb1435094e13282530dea1d2a4e2c06102aa27124e6c4f30dbd271652d8e26933f13b436f499597462f3c5e38bc51cca29ca496d1c326b6018400284ea816b008400f800f125a023c05a498d8b2e164c82749818ef625ce7c0848f1c4d2326002949e82b30374a398dfd0b7a21c4892815904751e8e30e879b0f46449445188890c86086c464496d83ee076248bc7632192256a48ad34b1f01244669d8e771c92124480348eb91d600fc01b8dc891d750f4756480d901a4fd467e802d1b21141e3ac8506911b10d400284369107) (ReplayFast.packedGroup 6 0x181e35582c30dc21b8ca6d84f68c0355cc31043ef87de28a22ebcf1b0dc65a94283917c8ba313dc7c0457d8672458a0a0c1ed11f60504332457182aa298c71345658dee2d5a2a9c3f123ad15062ec8ed08a773dd44c1452d88520352294cc4b00c11376762904d206e093c822420183f60804748401d944a2ecc5d1801d178513564e18326895b1b7c27981b288d701a49fe44578df241ca224c3c70879104e38284ac829f18ac0a795db17590ff637a86f313390f9e3ac87812d3d0f960aa89e31c4d0f0e11c8d24872f08d474d438b92ce57da0b8c67702e1087610e8015009217441c580131cf2183c06a438b802a08742e8871d05e601240098e790bda0762179c0150092004c38e85d10bb208741e7871f1cf21564307935b2386551c179421d843a00560f7871f0182005210ec5d92552059c024871f044e0a241c5901904ae08e41198237002617442c28a0d22aa41cc77e8edd1d2a2bbc10e8dac871705542ec87111cf6059c024871f044e0a2411b80130b7a24bc13286310cd619b48aa90731c4e3cac7a98f4b0906306a1bed5c707150d8e4a58d1e866733dc194c00515a5041606f861b02090c960f3857d27a906ee41681ba85ff423496842b98af617b419242a58812375a14fc33d0fd22fca0ced45f27da4c9c72341718956407c99f416fa7764e920adc83514e5033669f81508197164c3c440b5a7520aa2037c26926f901260b88049011e183c03787590cfa139490982a5048e1c1446b897b0b660f6c1bb878e80df0a040b8860f000a527c024808f00ca01bc54f867d084210bc8fa80b516920ddc3568ffc80df0014a4f84f9019605c4024808f00de19f4565406f81961c3438f8005293e13e40b8860f0092023c03282850e9201bc7208155033a0f6c21791f52416130406683288197032c0ad80c1000a527c27c81710c1e019486e8c99019a0bfc1e28395291e103c2c29479134a2cd40aa8e37045a1a0a066c1710092023c61a816f105d032e0ad84c3000a527c0b88049011e01940658c3506464d741bb93d1056e0b848d140cb800a527c27c815b018205c43078049011e019417f83c5072a0e5c20783150b0a247415c8fc304ae4df419980cd019600a414f878e866703e49058327166a2bc47a542ff82e2183c024808f07b6401421791f482b70014a4f81710c1e0304382871102b630020b8c171050a0bfc024808f07c21c741ed870518be571c369949f1d110bfe0b88209a38605ce002871f109e32f20b8c285000a527c376804902e21d6478e89fb02e617b4aad83fc82e70a14024818102e24eac152417185020014a4f91c900c20f0c7c1416f850a213c42f920b11bd056e0378df909f101260248c00817b567471b40498bb20014a4f808f00ca05bc02485ab02b61c7c34880c1119a183c0b893cb2c1608dc67f80bd07f905c6905841282b70a14024874102de0014a4f806f068e0cec0ad823702e633fc8c2820922162b2c27c817084130014a4f81d9079e05c20ecc3ab08b210d417e417380de00141d5820924d653b446680110c1e17b4857845905f9056e0248005068e0cec3a0816f00de044411b81090d0a4e32024c2330ba201bc65388d702de0014a4f808f075601941428049241608dc70182e505be4ea425987c10dda518c0ad837708124f3c2b891dd15f901260378ca711ae08dc024416f85fe0014a4f808f050a07643a0816f2b9e0ccc564882102e65a2c41f84f906f90cce3078939126d07662e882ff00de001435983150e1a469435781d91d7a080c104918505c50766002949f050a442c27c955b1576076218ac0c1167d0bfe002949f00de1c4438f87050d22235c35980c1296243a427c955b15763af40ecc2e9207905c60b88b48838f005ca2b806c83331d64386897b038e0e9c00690a10eb21c344bd81c7074e43dc9b580130e46066417f81d9158e45e406a8606838f29e40e342ff8eb21c344bd8f1d241a0e9c9b581e883b30e9c85f84450c76038c21a41c780261d64386897b0332071c1bc90a10842134c8bc8507001a004483e84f7267e46fc49a833929b60a9a0e3c0130eb21c344bd8199038e13946d586a90d4a003400c89e9221653520e3c0130eb21c344bd81990dc61b84653951309ee112425591bf07ca0764a6d961883334c746b681990eb2071c80d86090f521b542b292c70b5a505432795eb244a161453c9617123a095c33c90f7000a2d04599898306720c5415c896c83334c7400282ff298a320c03485b5194e06643ae860d1e220ccc96888ad2cbe0adc5498d9f160d0cce64194c50b6a329c464819885ff001417f83a5294a16d465381990c1a527c3f4843d1e2a17f411d914f0f1e175c027805320e62a4c6cf8b2285ff10f478a81e9801a1e3a0ccc4ff03324c740e3843d053a4e245c08e7120f5071e372875907d24b1a0ccc0c10e221c144bd8ce91b4e003400b81990f3e456c36892a712450666388870519d200344bd94c51e2a23c43c7418f8b56176a0b8d0c50d5206f2073c17123ea039c84140a1831e2f345ee8189146203544e980a1177e071c1b492b31b9102860cc80a117c629fc5ee81b5099613cc7c041c780c2063c0c48a3113a6035453f8bdd027e2f345df836900fa336c6a38cd4831302845f18a7f17ba071c5d781e903122dfa0f4c333131506260c78bcd17ba))) (q (ReplayFast.packedGroup 6 0x513c3729389103e172c4c2846d21763dfc7c18cc31eed172ea278f8305963cbc1588f890b46122432e900d111516b62538f848b57161c76345a985964202265cf5f0b5201442539091099516a67af82d5094e132e7c088e32379129e85e815505620b5416c82cb0ab63e0499b8f89094e34942d490971d363b8c2cb82150faa22643e7876d0b2e3cbc3048f6f266a4c8426590f88b533b8c6928f2f0c123dbc74d9097270a165c3e793210eda53ea2c1d095254115ae2d585a9194d140678a907d11f1137602481b2897347ac96591c682cb441489d8e7d175a2aac6ec910481fb27747c040fb87763e0204bc02d0b2e08543e887710f9e1db404d842b0812130c71390bd237a0eac1e28f6f1f0a4d143ee869b0d7e00b410a87d70fa21dc43c587cf0eda07ec2fe8f6f1f06017c5fd93ff268a4f0c9df80fd01f647c40b28097114512ce99d8d2487d714041f54485a09a40dc2428e5c88930b94600441d89ba39721dac58d11a615ac3434345876e314a188c0130e06227412242c7847609dc9be42a195ea402a12dcf8103e3389c23c927c83831b949c492a1170105e63ac85d6822f1d7c4c841059a6233ac4738cdc814b059c00a878103e2089a011c5f9119500862bd86690cda52da00ac01d004600547c091372a8d005600a801d1f0243140119546802b008c00e80152b0e06f200ac0130472059c011801d014a3e046928105002a29cc0bc8bc51582138c0108cad18ce291c64f943700c100560098239014a1c1c011871313f20074692810507b20eac11b821d002a059c1199397066646dc0d381170e65069e43185b0822f4e5c39092a90bf24e3c259919b2325041600e8f8100461c4c390821d002a112486a91c31c4e05f45398a0f2a8e096c2b08405080207442f88450814b08dc10e8239014a008c00e90b71f0234943c9801d1f02008c52c83ab216e005411984492386389c0be8a731576045c367935b056210740824117a46612ec0e989772745029600e90b70c560874009823900463e0408b91830892470c0d38e1f0149069e011801d119a19ac4898aba822f008c63141059dca3e7452b8ea0814b008c2ed85ad003a19ec2de8f81020a34943048abd15420a8454b402182ce008c00e802107b22964ae48673058d00862d6838f0bb500560d38167004600747c080150042176ca8e8b1f0b56525cab24021803a005411c81a7001e0f64ac390ae802b00747c08023002a2aec05480a5014e08e40d38021003e003c011801d15620f6442790af1492237cae984b8802b00747c081a70042007c0078023002a045c55d90a10622574c4898b37097615ec307823323ea070439088f50b050c4637b923c822f08e40d38023003a0f645584015834e003c00e82391a4a188485783d9046e005408b41a7804616b411b821d0bb60eac22481179ebe3e1c74d886b154e36cc05493968047059c0114105803a2f22011c0230472007434981551791008e2e786d10dae16f4011810504ee0624140854b162e23b439c8345034e2a72082c693004602842e782370bb2087436885bd1402004c2e58923068a055430a811706222a7429388a314122ad43d68849020a1a0ca4383b515110d164a0892280471a4c0118345046e2a44341c02502aa06a21a2c01d0e424402011ca7d14fe00743f480c10b9e1b4453789230b7a185401181db0689050eb07813f02862c2a08bca85022d19fe5c98f808c4300747c08609876a3dba300cdb303563d42150c69d0541172e34688151245160e1ae8934856726a448242a18d8e22ec9ea40e79e823c8481990411f6e0acc760401d81ce0a8400e84090c0115e6054910e8acb490415743d59d2a4fac7a5416b8f5e389a073c3d5046e087495c86db02ce1e9c12d80e7002605ac46285af14b2201c30443d5918a1b6c44a42e98c3618820f7c0df0c36447c90741b595ae3812073c01d248606d414288070db61a549f792a909f2160c3358c8d200a073c07341b5836a0f3c00e823717e104be20493e6803b007409781b58db623142d4857914b21ccca4f84fe803b04bc00e88c50b5216ac3fe401d846e04bc46286db112a07bc2d4857914b215d439985af11e2172c0b3823905d202b488c856504b60f5400e81b485d30ba437f84fe85d30ac41bc860905d2403c6b08fe307624b22304d2750eba157c27d81cf200a3dd499982dc8b9704bc46286db03de16a42bc8a590e6616bc47884ff0fd249d4397893487ab1b6c09781ef118a16a42bc8a590e660de4461412f879e182409783d50e3a172a332c27520e50f561e78609043a460a097c0490c120f3c67b860907960f3c1d583d501d641dc11b812f0092460a097c111025e1a147af8e9b26d21dea1eac04901f218241ea83cb079e0eac36d91831a4a4e5c7af8f6f1f0e446489385110b22017c95493b705624da45a182db1d35190e09f8e268c77536c27c46218e9a190a304c3cf0c030eac11b8abe8aef2a9c74d4385870a15dc0958ac68a83126464b43e59b82444c7a7423d8c022f6c1f280a11802180403085410e6e1d943a98a7701ba1ce45ec896512c237f48c0818d172e0cdc11e4541814229dc1f28c010d52150413a8b610c12130c669460981ba37f443b90871d3e2eda1f7c00512f90f9639b8a150c02292c1f2833d0d26004c05083ef0ea20ff45e288e10a0d) (q (ReplayFast.packedGroup 6 0xa14069839503f10dc6655840b06e20a14009875b0c16156438286491bf20dcc1b8864f0c220dbc930440b86e2193c37293890bd60dbc31083d717810dc629f82350a7e4cec14283710816182432486510c221c742898db3278a379a304c3710e3a14fc99d8f5f0bd64ca4a04853f26764652205c371050a4db21b8c53f02ce4cec7af85eb06de18d430493a11d363e147b78f831eee00fc20583708c1314fc2f5933b1ebe059c31a823115a634a22f5c53f06de17ac0b3933b2b0517ae327836f137e0eac0a745b5957235241d98d628a7f1844496864f0a7d0c5e158932925424b5c09483168a7f20c47c2836f0c6a3a6c69288691edd11ae7af93c528110e162078bc486df0dbc30889af070a189423581f91fda17aa235c3850c4a0dbc142801300d20f340b38eab09be523c64984fa870b0dbc30889af0eb60a141c281f900d20f349bb906115a233a43858cbc870b0dbc6ad948f0a7d0dbe14280130c9e0dbc36f838509be2d221cad01d298d0e161b7828500260e54324892886df184430b920d0c9e0dbc959936304750dbe30b920d0c121944324864f03f227a41b7846b0aea16d445591592c3e18641c28b1f17fa2f1230bc64f252631fc7fb895f1f011826a1283a3272a07e22f5c27926f912f627f825984b23e02215c2691e6106ce04f875d07061b7c1e795c70dda184c9d583d1238645c42f58aa90366185c11d435f9e2a10f411d411ba37a03f649680fd02e60b8c15a860f02362e0449e92128237046c002949f02e60b8c15a86b90502519208dc1b3029e03f49aa817305c60ad4009835f0856183c9098d97170236cc5b880a10b863b14822904d1e86397424b81ad02350d7e0d98378829f18441bc40fd829e05cc07e892d0c220d7c17182b5013e130c2de82751441053e0b982e303660ad4496809f0c220d7c009860f08424d1c9aa85fd126a41f40a782651ba615ac2e78a9317022c345828b0b16022c0c1e9c61b2a95053e1af801302e603f4496860f03661844171809f056a4d1c26193550bfa32f447e856b1ba618540a78c0886bf05cc0d9934726aa0b8c11c920b00ca0a044778cbc81fb06cc9aa817305c60ad41af8065000a527c11c920b01fa0a04b5288ef24090d7e32781b326aa05cc17182b500260f4cb528f1b0eb21a9c6e9850707d217b495986ef097a1dcc6f2835f15110f4e0d9935502e60b8c15a8d0d031e329cb0f860917922a4c52a41b382e60b8c15a81b3079e0f4c5e48a6883671884024801302e618ac1e8892d078a183c07792130366191c339919d0475191e024862b02e624b404f80130c1e484c27c462b82e60b8c0e046218c2224b2304c07702e60b8c2599337038117e69a393550baf1c7c65e42b58b9a500415a871f1e5517361588154856b389c15f82b51d19172e27296088407080c4a3845b212111e62cb864682c302fc58140cb8b2e032a0afcf851ede0ecc7c0400b82be058400542f1a65e0bc20e5c18d039511de23c84771cc116ce1de8f5e892316cc6a28ce7092234f22a0c5412cc517266b38499293116ce97d8cee8b5b326423792cf216516a620483788b2b397c81c824f208d15de1b395830aed14be80584812029132e7af8cf70aed12ee3008e26896b0d9c89885910b160054825430181f23a6c6d980c51eed050e0a1830086e72b64b49416595620592019c03306e511ce2e786d5244911b664c884509f9115e614863e8863441c5e542f58eea0b6c80142c78b9e1b92160c7550e2e2ec20a0caa3002a1dd2093cc5d0d56005498c411780fa0502028cf5f012e080409382c11ea2014408b82c7013e500c8b888b108ad0b1e7af80970402049c16081170ed62cc43968527058e4e245f6910917610b1e02883c50527054c9e88a3f09f1045e39680510fd209d456e875f291a055408b946327a21f0412682b11162107c149822d078a2992160c12700a21cb4857809f2a160e0439e90bd046e4b5caa38de51d82408c54a9040824f0304a27804901260fb48e186110c1e049c2e681b2824f513c1a38049166206ca049d1c3013e183c9da859520e23fc40608051002a0b0411d83d107922b9c0aa843102a64f4425d81271576024c14942c188fa183c2d98e7902a90a462c390b904210956140823c840346f47af41258bc63dda04dc2c118d1025e7af91bd1ebe11b4163812502aa50a47f8884f046623941e88d25078a014415882cb01363a6c7f8884f027224b46d980971eed026e80a8ec9209a3d1c6f6902b00be00c4682809b0f9e09549e8903a824b3d7c23682c711ca3e240aa82d51d3608cc47281550d0a0b2c16a82b1078a0f441d58125027211cc4c6821b041e1f3c3eb87d10eda1fdc3c587710402360c6d980371f0e34947978f6f278654f432e81e505ea1f34148885c840308048258d6320223d0c84b83590cba21fc3e685e5204e26cc79244739ede16847c242c788da3d7c7c08125846211cc0928abb013e470a092c4c300a246f48e19383078e055416a809f1a9e054c86e88f7024a049c16385c904ea25b2239c8e5098611cc372446d9ebe132c771942911ca129c2d6846d0b523e24261938905960ac476a80511d3614bc32b865b0cba3cfc09590b30b960ecc79d84b51211172e15885a31b0514be2979371115d16a6a1488e50986129c2d481c088db16b447284c3094e) (ReplayFast.packedGroup 6 0x3247bb8f83083e43d211ecd25011e043c0c4823504ee0a045388b5b1742132c2fe911c842329c45ad8d9d1741081611c82039d721b920fcc24b12350626142818880c7043c03141eb9652285c5a781db83d6115a0ddc04926a9065609f8b608203004c02090c309a902465708c26807f02cc95740378d96120424c8e568007059c001403386a63b0a001cf8504f2000c6d981f9006618d413f80370422000c6d9827f012201540dd820328aa1f443b88f5f0c6a15a42e283ab0b5100ce13f80031b6601540dd820328aa1f4c44981f90c6a1812001c19500063d7c13f93e30fae208c14280550b7a06ec101823d020218d40fc87d3112610340ed82f7082e00fc20493cd040a3d7c78c8f231a1e035ca8b803309063c7a17bd3e30fa6224c55387fb01ad04063ad85bd00ee000c7af863504fe4f8c3e88771050601540dd8203050a1954891861502022d7c5d28a2708a651641d596032b0504062de80550caa18540018f5f0c6a09fc9f187d10ee2281c0fc87d31126103403b80b70376080c142843f10961e940808a191a5e1f0c3fd945908120eac9bb423d80063d7c0ed827f03f216f4142863527c61f4c449823d06e22a9c3fd83ab01ae0bdc70b43719ebe01541428409082e104482e8e5a847b000c0ed8285047a102406a423d9ebe09fc9f187d3112607e402a85bd0376080c1428635154e0dc43fd80d7084e354a001c23d000606521b8d0e50ff63c62001d0d5050a24ac026827f03f2004c02a863506e23bac00182b10cd61b3c3fc90a086e3013457440038c0a225c3ec940f2982000c6aa8d610a06357211ec36721aa0a1449580550b7a42b41b8823d072a025c99d8ff703760154aa38aa4872b16f402a882a86e306542de805510560d9c13f85bd00aa42b404b823d0d42271a1b7c2b1057305549944195832a0ae21a9cd070ef50ae62de8055132d08162f28210832b065413f828510a2035490a8f5e832b0eac0ed820506ce0804142892b03764ca44288e2704fe06ec01d805527460652102cf5f077a16f4ac183ab050a448469241db8b7a015485681db116e51b20edc27f03f216f431a82052a4e076a148c5b51abd076e13f80910c6a01540dd820303f236cca2a87d3112633c47af81db1aaa0ae4434829120110ae63749022852318d44d784090c0909fe0dd8e9a840b36cc68187d10ee200dc1488f8483f301547c3409182ce0d9c0ed80551b6607e410280550756560c0488f14840b21ac7c341db82ce076a101c58d0b55076e0ed82031ebe081499d815e847b1d848534205850a22b47af420383b60eac0dd8055050a0d9cac180692c061954858876719ee1934704906126d212ac1b941db8376015431a8db303b6080c1b38785274e51349f187d10ee2516411889f48407076c20490f51ebd076e0dd82791b66080c02a863503b63b1482593570bc6549c81341db840a163401b940f0fa61f44449877128b217142b4860303b508167638587047a22443b89459040908f676390e52a4e3aea101c1bb00aa18d46d9823d006e3b141018e86847b08f47438f271e4a1634a078fc726ad08f61018ec526ce412a101c2031d8e1f2c2d18205846239fa101c58d28aa1f4c3e888930ee24384a2c81db84623bda0cac0550c6a3e1c74d8d2d1e05053e95486ea81a30b4c0aa40c19386117a048c625256900ae068802b00d746f42fc402b81a2034c035860f043a1c7c06087050e3a1c4402a9583029e0914048802b032a08142cd82890f420a7c27f815501b63d7c35c8db71cb9065662a84fb09fe37e42af8815039e19ac80240918e221c7438f821d2b06053c04880e3211a064e38e85d6829f527c13f8bf302aa036c7088e368123183c10e871f01821c143888055048a02440a78c5509ca080c835823a829f183c02a871f01821c1438e871109f637e427f87a10abe073c802866b0a110346035860f043a034c0a783db0112023402a8049048a0eac38f80c10e0a1c440c980d10b0a39e4102866d21220654838866527b9034602a82450c1e1c7c06087050e3a034421a908f197a4f4465940d1912a1c1438f80c10e3a10a46c3868501a2548c96d8523164e15d402a8235124e33fc3d0856483273d7c02483ab0c1e087438f80c10e0a1c7402a86b90d263154269820309e205542cd8c57197a0a246db8429047a206c23d414f80aa0124122860f043a1c14388933b06ee0ae42db823b04061c44382860f00aa0124122933b06ee1c7c15c85b70182087411d821925fa15d40a7809f0842130c0c98df91219064e30780550bfa185440a8289296e0d4c0ed81cd11be064caed80a0832729845a78b4b16a22c6458a8aff0e9a1bc40c995068573087438f80c10e2201542c28e79040a27c4134878e81a701ac10e80d300c20f5c0a7c71f0e3a10bc0498a9281a71c7c060860f0e0a0154388829b15ce1c7485b8c7e80d701ac06983ab05fa4982069c92d00aa2f4454d406b80c224b438f80c10e0a1c743888055003a560cae387b517660ac449695830092035465e8f5f05b6240ca5c93e080ab193c308865100aa0dc41b796390c4a24ec1b792ef050a004c15c86250dee39140354055905a18441b783710c4a0a140698c93047601540a79583098901561b7862508a20744b1c875b00aa458c142801309be498447f83291329034e1b786252c72))))) (q (q (q (ReplayFast.packedGroup 6 0x35601780d484ff00bc14441f7805e07da13cc02f141509de0178a3a849700bc51a4249805e28da120c02f140900a60098028847b00bc5144211805e286a102c02f145d07f60178a0283f300bc51941f3805e287a0f3c0130b0907860178a18837700bc51341b9805e288a0dbc02f149d06260178a42830300bc5234153805e28e20a0c02f1459048e0178a2a824300bc508411d805e2902089c02f1449004e017801282230b1423c410fa90617cc2fb410b8562188a084ce97058a3daa07cc4cd0ba102be0578a7881d71c145068b4681930eac8de8bf6818b16342c38ea88187000c05040af802a0922053d52711dd023e00a823a811730ec17240859d7213fa032c4b11fc1015e2f185e51d76549c74340538cbe198c440404f920e1264a2e404995ca018201fc36700a100be027805706ce025c01f808b005e08dc7c28d25045a3b8c6d9804f00ae2b3c7c48fdb05923cbc32e805300923e1c713811d00ca3ddc1c0808189d60182032c1fd0efd015e0248f870116349401f802f045a3b8c02e82371b6603e47af80e91215013e0178db31ea2013c4738e26809f022c692803f045a3b8c02e82371f0a03e49da804f00ae3f6c8458f5f278a52ba02bc03f011600bc6d993b51f12013c0248f511f0e09dc90582b1059e4f447978f7f0cba048ca3195bb28323c0a024c03f011600bc11b8f850502482c692804900ae08049339429059e0ef452f8f5080af00fc02b80492602022c692803f045a3b8c02e82371f0a03e47af9195295d015e01f93b50e3e0844017c03f005e015c7c385872125015e017803f03763d7c2c59092805f00fc849803f0116349407c85bd045a3b8c02e802f1ebe03a46c993b700ae3e041f084e314e1015e35c803f045a3b8c1408056805f0204032842d007e16f40458d2501f24c04a3486851ede389c0178cbb061e1ae424f949f12190206032842d1f0600fc7ed822d1dc6022c6928f810d0a389c5e48633091629747c481af05ae3d42032c03f009642ba02bc4c3010100fe0458d251d36021402b83ab04ee01947c2823b0cfa03a46bb83bf11f216e40398f151f0203ac01f8111009a55047bd403f9d36021402b808b00ca35dc0748d251f0a0efc7c089af081208ec1d58f1501d609dc07c8db3161e0314781803f1eed019674d808500ae022c69280f9002a3e240328367077654bc7c0808f1b660ccc6678ddd018a124c9e28f771f0612ac8ef408f8116349474d808500ae01941dd8f8106ce54bc1d580151f1200c4142810902220dbc10a87d51132029c204808f00fe4e5c4aa94e91efd029e1b393eb213e4652047c2850812460c03fc18106f9019674d808500ae0eac7af946b00ca3e1c0458e9b010a015c1d5820101f234941198ee300ba0054994807f1792389c7af8f891b6623cc3ca8f771f06107c9af40659d36021402b83ab002a3e241008e2710de1f5c3cb808b1a4a3d7c018828500ca07840dd885f125a13ac6d98409018502162c685990b26165c7c28f5f1f0e0bcc7c44057810a3b8c119808500ae3e12042ce9b0116349407c821b070e08ec15880150571015e771808f05021ae40458d25050a028407c8e9b2a7a00c4a07858d1bc23dbc91d87cf0fae0214003805700b2016c2b4859d0b3e42ac3cb882304ee4df435580a71e06090412f87ef0fe6449442d8849101e110c58d8ba517420e3c64d8ba9175a134425440a78116349407c806513663e1c7bb87e702423d7c6d9804d10ce4d2405381f8811f0a04771822d0116349414280a101f209dc74d953d0b1a37840428059011e2c6c407912511122dac5ad89a3064a2d9c28c8b62811f2ec45ac8ba10c3a097c3f787f310b621e44248e552a0a50e45d481b71759020614280a10b82170c7c080c90b7a0b0404580f90436017411d8081011e1e0c3c6876d015e20945d080491f0e042c7af83db121644bc45e90631b6610248c189550d0a4da2085c08b0b7a08ec1e28f6f268a127c8b89243121902be3ed9405015e4472040c0c901f202047f7802f1b661a1471340af8c6e2c6c40988b51002203c0f381fd0b7e170c2e087db27f6058c34e88b32abe187c1b088810cba178468085a710fe3d7c7b783c5129d023e14280a10b863e0489c8a71009213b47c3949f248645c44ca8cf518b64e5a045c08f047201dc05780c901161b9425995832c0e2cc2045c08f0116428408980770192043c08580af011e08e4ac19607028210d463088d682830014089c0770192043c08580af011e08e408981b9028210ecac1960718c217520a0c08f06fd044e04780af02260812085c10b011e08e403b80c92566560a085c239015e023cb038b31021e0a1411c80af011e581c4f092b30502044c0c4810b028231840a985d51185054e5398ba311aa2f2a0a0c10f046a0a1411c80af011e581c4f092b30282445c1804113821608e4057824903e624043b1808f02a6560cb0394ad0baa1b82085c077019102be05788c9021e044c0858cf7015e022c0f992432b7a2f14030864314e5044e0898153011e08e40c48f8505022ac471c4153811e490c9594113847a042c0899099008e054a11ec08f0a52389a064c23d06ce34940478201021e0324108c4bb00c103261958d25011e08f4140827706ce080411a810f1b2e36cc11c818901f23a6c7c28e270422503c3eb87970242) (ReplayFast.packedGroup 6 0x2fcca6181511979006e128801b0472043404282ff02671c7406a85d6821b094400d933b00aa0f34086871d01aa442c22c802a821b006c0468235021a0ac42c19328821b006c086909d1b66015400d8239000a04cc3868251079a04348e586ed0462186419e833b04fe07dc1aa8fff194612bc590410d800a006c0468089047204cc3868503021904ce02a83930265043602a86ed021a45bc128801b267603541c2410d80aa094400d83cd01e60eac99d8235265211ac02a86ed003609441d5933b046a20bc2388cff003e4f2c29582a527c1006e128805507421bb49d580d500360f3c88581470ba60d8c0ec401b803608241d0801b0e3e194402a8655021a07448b1827f0cc61592086c3a10036015430982510ca24eac29f910b0caa1d041ed844f14a612c4032931f096e003410c86fc80370e8432886550e8a1d0402a93ab0dda0944496860909e2211432d827f04aa04340ea872922c615240e6801b0552442c8ec42a988de45ac170401b8a92035402a86ed02aa006c15482b70ccb18646d941d580aa09fc391844d067a272c71a410d80aa095442281d503a23c5c8b188370f1e1c8c0aa8011021a260a32dc25107421824278892d00aa4eac37682750cb64e2c286912b033d196e13a83a10ca219543a2874100aa159455b82510ca20e8432a874101aa24b40fb89cb0e460e1656983848c1301541d086090266094449686510caa1bb432d86130fe2199413f897d067a42440068011055a08b43a0819f14a650bc032466584ea198e02a938b0dda094428680f101ea01940cf465b8cb6197e06a8db28cb708ec02a83a10266094449686510caa1d04376865b04fe0cf430c8651062d196e11d87450e82088444d465580aa278462f8ca70265194602a95c6874303541d046259b6600142548061293206b4597441980aa167a1d0cdb3125a3d7c1d084190a1700147c143a180aa094403f892d01d22eca17ec625179d094602a86130bda571c9d580d5125a09446d982fd0dca1d641f48d11047235cc1d0869909510bf606a80550c2617b4285892d04a219441d5860908b20bf406a892d00aa184c2f682510a161944304845927122f3a328c0550c2617b4ae393ab0dda11a49c48bc12b0624fc6908d4d20fa113c1188c9904fe07448b18339067a0aa40e0450b925a094411a82370dca0f8469093891781094606a84530e3e1c741288ab1002a114c75980552756442c06a915b1b660de46b983a12b0612a2229c05527160054885871d0dda1c1406a871f0a162ffc8ad94a704123a2caad8453135a337a285c05501aa1c7488583ab257e0ac4104850b2a8e337c5e28061179614dc765450b841200546714455840a14dc1f183f1028245dc285812308aa13c41c792ff005d193e02a868d0e0a17ac12245418a823d7a297c52f07623252209c4130ab1094e129824c8c930f34977463daa0a21d445a880109d21d3c0b1955f0d923c14a79458d8cd21c040f3441d846a3a6c7138235265210742c6863d1efe093c7c1463da07641246e281ad00c636ca13cc63d04f10c1e88b939f118506d63ab83070369191e2588d2086873d1481c8ec71e4e2cb47de40eb80762662009c01301d500be017834283d700bc0f54101805e0402322c02f110d172e00985ca8a5b00bc29640c180260302188c02f0621190e00992488c7b00bc6cc4579805e15e2319c02f20c10bfe01782fe895b00bc256438b80260e2a1b1c02f06c505e600981788827004c20943fd80260ff2079c02f01e5174e00985d2851f004c147462b802649ba313c0131cf1112e017844a819b00bc066444d805e11320ccc02f033103be01780ee82b700bc0ad45078026141a312c02f13b1188e00989168c43004c34040f7805e03da30fc01312b5186601786ee8c2f00bc490461180262272122c02f0489089e01782268c1700bc49a4609805e252a25fc013097d0436009810c8bcf00bc2f34605805e18f22c0c02f0b01180e01789508bef004c4e445f3802631522f5c013168d091e00982468ba300bc56a45c5805e30422e0c0130e0514e600985388b6f00bc6f345b580263562136c01304d904de00981368b57004c466429b80260a6a2d4c013158502b600980ac8b47004c41e453d802614f22cfc02f1381167601792d08b3700bc6ed459980262b9a1cec02f0739165e00989188b0b004c3da4565805e189a270c02f09c1051e00981468ab3004c909453f8026261a1aac02f06a9047e017811e8a1b00bc2864529805e2912291c0131595146600991788a27004c6e9450980263e9a0f1c02f03c5039601780e484d700bc13545038026148a272c01325f9137e00989da826700bc09944d5805e34fa269c02f164513460098fb2899b004c33944c580263062259c02f2a7512a601789de893300bc6c34483805e280223dc02f219511e60098df088a700bc42c40e3805e038a221c013194110fe0098e448853004c3224417802637e2208c0131d7910360098856881700bc8874395805e57e21c3c01318810dfe00989f286fb00bc4f14371802627b2146c01305190d96017836486df004c4b4436180261bea0cdc01303350d4e00990e8861f004c4a64301805e365217bc02f14250bce009893085af00bca9142cf805e532a164c02f21a10a26009891e850b004c48e4281805e430a067c02f019d)) (q (ReplayFast.packedGroup 6 0x1c7c8384131802600740a88127231a3c5404740d981b2032600c8151019208dc7ed926701d2049c7c48f2f057a389a064c13100324a8408d8f5f019212dc093805502a2004c261823b06be50543d490f7006e09542c040c98032006c08d81511ebe4a8409384092cc63a649f58493000a0322098c0191e2a08b4950811b024e08ccac141278026130c02a85fd014209246099477181503266b0900f0812046c7618f5f0762240a00cc019002604c427680c900aa12b4116931f06ce049a098c0190262006c0648233026755ac4fd85068263006c204801901920eac02a84dd045a4a8474d89031ebe049e04b80fc819301ac02a8705002614f4388842b08f9006600c80c901b3453c9da819281930064047801300d610241e6802a80d7004c02a853d18bd00661d5801900d6011495080d90812024e06a866480d7004c03582370796006402a85d909ba1c8c03784090fe2112a037d2a1163901ae00c801307b608ec8a79091001a003c032805516621374391870d0e32329c28495c72c7a1a2ca2d401980260f3c1e8823e80270064009806b00de024c00d840901920eac119812701b2129c07e412780aa03240098d1109b9032603580c9087a006403780930036046c0a8840900261a6406cd2a127cd032604980132d4a006c78d8506812701ac00980550dbe08cc89b827f0126561c2344093ad4a3c6c31185ef195e232a037c23700d7004c035809300de015413f8013226e0962037c01300d601bc0098019038101be8a7806f00261b947ed909124ce003406480d92b0e12f206cc0f500aa09449c586ed226e1432064c1d900de03240e480fe8193004c00c83a3074a529435889152c3e148c15b8a93160d01be0378093802600641f08fdb038101be009806b803205e2009c71f002644dc00a801b0032015403581510ebe183c8b181cf04ea3f24049857513e219ac91784d1048a0e9c03781e88127004c89b801b0c1e458c0e7806b002a166438281e70bd63c4c1b9406b812601ac0099137046a01543828015003600643af860f22c616640e7827502aa309c06487991f01032621491e3082d004e38f8013015741cc7a840938e3e024c0b9406b802a0f82009c0130dbe0054229860f0b321c7c00c918f141a1a52009c71f003201ac0648045043a036405590731c22463c00981c88157032410e93b5008a1c7c59580ab14e1036606487110e3a0154128938b0dda15740e8850c8193055400c871f00d61c143888055184e04cc204829b0192193470840c99f7631f49ee40ab819217e45fb401980aa0064055801b2122004406c866d2bae049c13f88150c1e18aa093c0190156424400880d92bae19b4131801a81b302ac00c82370dca3f6c11a83e1097902ae36f80d9024e31740558677026102ae3ae801901b244dc02a9091000a0034008855d055a073c0e880ab08221812055d5eb29ba02ac18140e18022007c114894281b3006443280550af6561c309401981b2038400c82ab0ce2575c153805507de180c6538233053903660708019055615ec2ba95d701b23c6c1bf40d981b2038400c82ab0aea575c15390fd00aa00144be827f03ea1374195831302aa4c3c10441f582a2176c11d40d981c2006415595d70ce24c6407b86df0af643f44dd875d039e134406c40f780aa1bb200cc0f70032089407081d90456007c00890fd04d207d42bd926b06fe168c3ae837283eb03dc00c822503b2183c0f3401981c203dc0ec801900aa07d2115c01900aa099c0fac27f04564e6c2ba81f484cf1b7c13a826703ee550a104c0550bfa3e0412d80a115320c2c13c41d984a204b600290b68253045430540f781ee0044850812d01ee135400c80e121fa08ec094869901fd04a621e95b1267903de36f801b01ee344400a87051d66141a07bd2e30dbe04a407090fd00aa17f426e832b01ee09fc7c0825b15762a6413c951f1bc60c2a07bc0e100aa137487e834d2a861b7c13a80f7252a2d22070c0e10dbe006c0ec820904c7183c0f382292316073c09695688413038436f801b0aea19dc28c90cf169107d6002894912f9076607086df0036076402a827f0b3e19b40478815011a0cbc2f341d980aa1b7c2cf8c991a222d22070c0e1041207d40ec420981c21d7410441d988320762104c0050ab907660708c99024e317406c4131a19e0362093c1270bb616bc0c78303039e01544dd93aa81c303840a8801b011e19b44a440e180360384163851881c30384098944325ae5192098c05504ea2744113829c81c30154070951d097903860ec8209000a04c419680111e161fd4070420983b2015413f8005026220541a38c1c83b3054400d80552a223cf411d81d90aca0cfc2cf86030c8a1be438c8523196d07661a6834f04ea19d411482f92bd6079a0bcc2350381057e034859c82a3054402a815f04fe0cf4066871900360434386829b000a1c7c0bc8235265253820afc151021a135416781d90462015438c801b0e1a0a6c002871f02f24c3c9c482091906057c5e04209821a054400d871f000a05e4291837283b31c3438c801b0c1e098c18c92e704ca09d4291843f03ee27da0a8c2cf0472006c002810d046a10240a894c3197905468de859d02a201a401541d580aa074407a916304fd05467af829d0aee01a42cd4147a33237f2086c239010a0b3c26a80050e3e) (q (ReplayFast.packedGroup 6 0x1418282ea8193079c8b7899b0b760e7c0cd8dc2810300fc600801b0c1e004c266805500ce09fc035871905ca1d6411b84bc807f300400d860f0026133402a806704fe01ac00284170e524be404080550036019c13f8631007e05446008b170656180c3078013099a01ac00285fd019257240fa930101d2367c29440c980aa006c033827f102a1854600860f0026133403580050bfa3c7478d823709860b8c33b81750142576c5ed408180aa006c033827f0c1e004c20b8005180213340358729007e054440a860328520b2c3ce8679053612ac037403f80ce3004195801b00aa09fc31888150c1e004c266806b056210241d58081285200fc9f340818036183c0338c010026133402a827f00d60014040842f011301542fe8e2709d63e24285849709a502061d586571802006c3078013099a0154033827f00d60ac47138f5f19923e22035c7110e0a4be431340679802006c0158c01067a458c0e8801b00aa089c123875f000a004c394831509ba1bdc91f80670d0a46f4a3193ce80cf006c002805518020cf48b181d100261d7c18a923f0c1e073c033918b0e521bdc03582b105c24d748d88175003e12646de8eda80eb3054b46401980aa0f1407740138032006c00980d900e9006627b801380ea1c3438c801900360154009833d067609fc07a8631010211440e393fc8103015413f863101ea113c180842119e501d600c801b00aa01d427c80130622022203ac01b03aa183c002864f0ab22ccc1f691ba8033006c002860f001a0064040805500ea0dca044c4dd06e502063498c0f0ab101d626e802b8e0a00aa035c00512fa1be4015401980aa028400d832b001a0cf40358247003201542fe806100920b0403a8bf523ee186c40b8bd313fa2f5203ac5fd175a2ea45d28bb1099e33b2035c71f001a0cf4195801b0c1e01542de806b010202240508abb0036183c0068055067a09fc2b581e71a1616f419d832b0bfa18fc22b88a310f255545948c6b188631e4618811d01be05a40e5406b8036003402a833d04fe183c2b581e71a1616f43868719065617f414d851309861854044806b01862fd45cc406b8bfa01ac03a408980aa17f41b28fa903d501d602a807529fe06246368c7b0e6a30ca03acc3f196a06dcacf8cca80d72fd4a67811d18d631e46a88c30803301ac00d807501121bdc064800d00320fc490487292822065c9dd40c98dee00ac02a920509b900ae20486910bd600aa044c0750036015438f86f70c1e1c6404080c901a60cf413f91ff01c203cc8d9897b075202243ce938917922a02079c3d707be1f1402380890336237a070c0750036036638f860f010213e2069c4f90025032638f8075003601540648013001a0f2c1f880f2819308dc03a801b0756102415880c9078e4f9a064c01b0c1e08e4119823700ea16ac38f80810dee032417184f9094e0f62064c06b003619dc28f8421210902062ec855880eb01ac00d805502a2020411b80150466032479e856b06c20fe406986d50dba42fc2e9855501b209fc135806d022a01bc33b852103a601d4487406f8812046c03740d9803601ac040805501923cf4069860f002a09d419e84730332154a069c01b01020154064856b0a323cf2064c081002a08dc03580c90b9e2cca064c01502a2006c2048055087a089c13f92ef001a0ac417291bd1639020603580810192036400d84090dee1d7c123872909fe1a442f580d281b3006c00985cb09f90326040801b0e3e183c19e855909ea004a040c05504fe006c307841306e501ae2a2801a8033015438887190eb21372006c00d00d61c7c15c8081075601ac391870d0e32006438f800d00260154049840901b21e840d980e101fa066444180c881fb183c1d5926b082e141c21f930b143a560a06cc0810756054400c806b0126183c3868719001a004c06c926b143a48dc0f340d98bfa01540068081075601ac04980a102a2183c1958749227e08ec2de837104ea0362040c06b01fa024c204871f001a0204427868515c5020600c806b01fa024c2048723001a4f9c840808081fb01ac38f800d05710386035832b00aa17f4090406b801a01ac96b8093081200340358019000a0d1c07e86f3050a1be405a80e1055903f6006806b25ae006400980550bfa48143948b810eba1d7c26e810d024e0d7c06491bd26aa2a4c0508b0516020f4c58540c99ebe560c74c823327d61364297406b803219b438280c900d6102401540c98bd601aa006c01900260154848800f002208dc116800d0bda50346de842521a609f464c918b03a6073c0eb92d50a424a8c2be82a3277611b413f80c90a1900369338045212208dc0068fdb229e004c02a80ff01fa4eac6f9862481fb3f6c8a780fc81ff453c7ed801b01fb001421a40c9846e01542f78265063a17cc18985f70e221372055c58b0ef9009e02a8026803302ac11b801901564c04055823501d2006407f40ab82aa03242928019023603f405582b502a5057eac1815f01d1054e00984c300aa13ec86e919502a503f615a80c90032004c26180550ec600143d0855f039e3a0407e81538b02303207ec15501fa02ac8ca413b84721502098c903252102ae064871f0e3a1fa4388855f039a45a40554121970204ec06c85c316e1036606c812104960bec0a940d983b62dba064c0190192036408d8f5f0262) (ReplayFast.packedGroup 6 0x122c0d782bf02923714a4d84e91efe3cbc5b28374812b011c99b933b01363e241c08f8307c63a6c7c28f81012e46f4a5991c31ea20eac7b784090846055c2d08db320e2517c6c1920703621f3c35e86c30bbe17844ea876d110a001c04a88a90711026e7c285871d363e0436081111f0612240c8809701363d420c8c67b1d36389c9948ff8822319ec1c68f7f02220144713418b858a389a0c1cd25023a3e1a0b3c41b1b6505860b0824880f71d542b740798c3a03740f69555028e3e6ca39807510e221f403c807b224a451c33085e50132060c0c881670945060e429877927f6002c3f0416781ba059a016c05d0059059e0c6818b04b900b601680830fbe1e1a07ac42d1b65008e07a822120fa4884180802303ce0a8c2724133800609fa077d4712aaa1cec36640938c2a097a042c3fb00df102432f4011838e00443728011010a0ac409b81830a8e04ca008c09300220354077401182ce07ac27783ab03d2423499e81db010a1a1417f82d50596151c00881c700de10ea0f4c1670a8e07ac27786d503b602140498011038e1d640f48435087617d42b58a77130611bc11b85b483d7059cac3818381aa024c077c0ef14e5059e04280110562050c0b381db06763cd41d5823301a60c049634011810a0eac0e3875903060e0c8de9301214200443038c450c3d060e1588383026d03e60e386e4817f0eec894408581f2024c042818326be29cc7af836914ba02fc32f41838126021453983ab03b6060c3918379030f035467b41838eb2071c3708093010a29cc8be80d5125a2b4a042c1c7010a059c1a540858092071c3ac80850a8e04cc2de857104de2cec2fe89928267071c0998440810b03e404983ab03b60cac0e38061030e501c04285bd0306149c38d861503d62abc56d41eb8126061c92681da8307004c08bc1c70a7103e60e387592d4a3c6c1f483ab01f20eac0aa809306f229dc0e3891481f307d407c4093812601f40e383c30dc903be1fd8db28127024c261811700fa0bdc0ed832b00c2050c5d68c650305024e27780030756024c36a81eb06f208e41d581db04fe03bc132806d2a5d07ae04986d50006076c0e387590a8e07ac4c9800d194e18c413f41eb813e151c04984ef00060eac0ed81c70d720ac419d81e906b610ec38685d30cae0eac11c827f046e01b44068e991fca598a0f4c1db06760ac404f8547081213bc1d581c700c6038c342933d046608dc29c8cff1d3214ec9f58f5e812713bc2618003038e07a40f580930a9a082412385470b49082606a8db307f630dc0508dfb1745024e0ed833f0df2024c0fac1c70eb207d20f5c1db038e1d64158833f0df207ac0fac5470a0e1c920f5c2b101aa36cc1fd89c483d3071cab541178a960eac0ed832b09ce53fc7c08bad030e01840a181c70eb2045c0b38c6e830f2ab453b8061162e050c261801303b60cac0e387590a6e05142a788730f76061c61780bf086212945d54117827a045c3a980a0828704dc261801303b60cac5be90eb00c2076c19581c705060ce40508b6d0a721d4c0c685272b3a143a09bc1430986076c09b940701dd04de0ed86150e92018419e8b17065604dc22d80a10b7a2a745578bac8287050c00181db00c20cec19e84c300260cac0f485271ef2028458b81eb0a9e1d4c439887d0f7620641a48a6f171e04fc8cf41eb975a429453e41e9838e1d64392830f0881050e2ec8759038e050c370869700261104293828304aa2df42788b7914d2130c241854f10ea216c0e387590c82024c2528b7a828713c426181db0656071c16181e9028648ac0f594ff150d07ae58b8c231522262460341e98026071c29385388287050ca7f907e83b7071c3ac83e707fa27920ecca5b00c1075e7378e0d1d9e38620eac43b0932038c1c541c78d2630020e0c28304a903be3fe80ee836f015498b41b38c6a0b0203fc05500fd066e52680128333015479e4019803200fa0cbc3ef15b9064e02a8612831306cc0094179895a004a0b9c055221505a6292801282a701549c5415180d218ca095c0552755049e89b801282432734009411d80264cec4a2411b933e004a086c013156503fe1db885c81fb42fc1c8400187660002079c2870e9503be65384be81c30eac3db407180e2004a06fc0551505036616288c681a70eb434c40c980aa4afa040c5e914a501ae2bd862080cf592c7af83bd222100fe36f801280373d7c6b38fdf09023122009cc010026006c02a860f099a019c13f893300d600fc3a382850e1a1be41fe8d75044a08dc64784bc807f300400d860f0026133402a806704fe01ac01f87590e3213740408151007e1d64600801b0c1e004c266805500ce09fc03580c9251e10f406c81e71f864bac069823a81b300fc3ac80130036183c26680c9251e10f404091bd02a21d0c02a806704fe0014600822513560e7c11d82170d0a137c21a9449279e007c29940d380360154033827f0026183c266822503ce300438c82611b4a01ac8de8005056210242078b3507a9032601f87191802006c3078013099a0154033827f00d6032411682252b560b7a064c01b010246f40a8803f0eb230041588409019208dc21e8b1c819304ac00d91bd02a21c643a180130c1e3004033805504fe001411d82170d0a4bac29980c908c6034c00b839b279d034e00d805500ce09fc60082170e32)))) (q (q (ReplayFast.packedGroup 6 0x1d3435d856d0cb23d1493f882f0c360faa02bd35b085a213c2ca935b085a05d42118409008a015c03485e302da20cc1e8841c80d3394c127902080af4cdc56693290ac64de48104045a04a396c2f1803b02d900e693d9275021d00d61b38000805b151c0ec40238e1a328a010c02d1111007e3838713038e008c0298409083e005c00a801f004200d41f985c10c4e105c4bd84f515b2560c90d40358e3a008c0298427002e005420f80210eea007c15885450812071ca2488eb156200d4760904113323c8201ac023003e071c27f4021803e005c029842700461c840e382db00c22ac427f91c4803f0eac38e87210e261c1c0118053084e005c00a841f0812071c0108d4b12f60f5c1ed823509f20ac4863862f003e3d7c29a890300ad00861d584090c4e177400fc2b100c236cc7af803912062fe476382db1bd5005e00a8053038e4aa444a8427083e151420480230e261c84010801f006a17540a78017074e12c4022859d156247140304045874e12c404c80e6802f1c4c38380530a8a071c9548021003e005c01a814f083e1024011806900e60e6c27a8ad91a42486a00bc407002e33a201ac445288a529200fc053083e00d41f08021038e008c00f81e91d12175200fc7210e26014c2a28021083e00d421380230e0e1c740e392a9008a09d400f4045820e42442229440803f0f840e3801f29c6512200fc4c3038e4aa402291a3003e18c4223866725e203ca022c51722aa45848c7881d261e07340e982f9063d00d60108053084e107c01187210e3a071c03483cd006a551c7db804504ea41cc04689fe808b014c21380210e3a071c38987070046151420f8035016651249528de30cce4c2c13a8002806b01141e681c70812549c0aa959d2a8e00d40eb402181c208d40708053083e109c2a280230e0e1c8438e852700ee560c0e392a907c604dc03081e301da0f5c0828bdb16fa2f9c00f92ef02622e6c1918021018e2072098d2e5243a575200fc4070a2e007c4149447184d041626181e3026e0f8c11f855110e221cc43087bb020a08f410884552baa145c0f9410590e2218406184b905da04149778bd30a2e4b945ca410590ea1ecc5b08b5316d6331453340ed818606e45de84b905da2ed49778b5a81c3014c20f95830812008c39081c707b6038427f83db2b06039e558921a81c3071c34a866d09fe324455881491f6e2e44030833116e1014e06a80528133191c2824053802a02440e3805325521c4c390851100461c1c38e85270cf6026420180e101ce0a242ea40e78c2a030c03095471b6613840f1861905fa17440a2874d1a66311c24e886b02aa4a42070d171020e01140d394892b0612a46d940c79c3613e204cc01f27ee20a4a238db300c218646f58099184d014e06a872101221444011871d038e149c02980c71b660b4404c8deb00c102668b88f5f0072106c2c88bc5002a31dcb4285e5260e02645fc888f215608d41218d170612021a063c527038e1c7439087130e0e008c048851100a60ac4061806103c637ac6d98d970b6e0bf42e884db238a007406380e70c4e352c06295831ebe106c09840c58e4201846d985b7038e0bf426d91c5003a030c3a6871d0a4e19ec1b390f5093a041407081ab027e3b9c7538fbb018a22fa073c4db0e9a1c4c39085270cf617742fa86970d8a170c5fc849d1ebe06ac09f90f51d4e3ebc1a28d30818f0ac44bd89af0c4e3d7c2ee841b240e4a42029d3f305b6470c09c82b10cf631dc0618db306ae3d7c47585b705fa17440c1874d09b621d443880e710aa007424d82f50686106c0898ddf0c6e170c2df80531206459474340918a92008e390871d038e150c2a38f29018e008c9549485080a4584007801f10520e04848809120e60f945b940238a8e150c38387130d22008c313897b0159008e34880c70a8e150c38387130e42071c2b985f10bea008c7948133049203b42004249801e005c00f8a8f124903b6977902d05f20922011c7130bea17c42b98691018e151c2a18f290e0e1c840e3918f01da4e3ca31840102664bbc12481f50045092635b80f3071e56e47c040ed845a008e09981b101da1002001c0030045091e00186448313000c0c441a78006069a0bcc00302f10916001844c82b7000c0ad423f80063ce2115c003124d089e0018be0843b000c301421380061712104c0031dd101c6001807083eb000c2cf411f8006047a0f5c0030a5107a600185b08363000c18041af800632b20d4c1fb0b42161ca6088690bfe1f3a0c8c0dd03ca4ec2050c00301422f2c5ae811312a601e453941838006018405088090ba1055e14285fb03cd05260ed814905a2463a0a4d1550d2904de57c944882230ac409b80f8820f076c0a7409b92e6011a04ac047077e3e0202ac055261e09fa023cf5f0003349411a8d2503064cec7c093371f0a3a6c2c380951eee178c023809704020eac1e48f6f0b42026c0008d83093e128496b92851efd026e74d8f850b0e1ae49c491c327e610248388588808f3ddc2f18e9b008e389c01d90af081205b204ad3371f0a161c74d933b1f02011c04d8f8907023e0c04a814902ae04443e88771266e3e142e381071edd055e68194bd1b6504467138e9b0d7204440d482bf02ad044635c848b00764cdc7c2821329361f5c797811102af1a847a84149a97a13aa088c86d0f56) (q (ReplayFast.packedGroup 6 0x73485b802b00e645f4a40899511860f141139235141d01ce06a86911ade265446190af078a04cc123800f088620544bb815680a3045c01c80d50eba42dc3d0802b05623ca4039806900a200746d9899507f6445c8b883c5268223a46b240518e5a1c9418d8e1328c603540284073822e13ec85b40519b6605d42db40398eba55cc04f85472b0e4a8c219843b03a202a401c81c709e613bca849461043e1144036813280832f641928a768073027c2a38433087602a495181d12b0e55cc3ae8685093215e4a61803900a201fc348862904da010201cc75d22be0cec01c40518056561c04f854708761a1424c84330af201cc27680a929864a8c0e881cd2ae61d7459380810d22007404482dd21ba0cac384808d082e03cc1f9958302d63a6c692805103d5023617994a881132944157927b0b5248fc1174081aae6027c2a3843b0d0a126421985790eba01fea84917d0e4a0b8c10991b080e720bcae982e280571d747d085430dfe157c0e681d100e602a4015833b22be14b406a822307ee091c31340738eba150c2af81cd257a4b147d0807300aa088c34881c700fe13b46018307132901fe02a875d0a86157c9628223003a071c03981cd257a13ec1bc84ab11862a6a039c543013e015421d402b8dee1ca4395869106de00aca06862d12f61142023ce5d091e40fa021c077008e0e5c1d5804300d22602021c2351d36010c03b8047075617344f5404380ee011c1b380691f0208d401f83ab013612340218fa51f263a9403b804727a621ac6df404380ee011c0348f8108ea121c04d8367046a00fc1d580730562010c7518f9d1f22240c9e993f1222d010e1588077008e010c03f890327a63a7203fc4092c15010e03b804706ce010c481886b222e4cb49f88db48087010c9e88e9c80e701dc0348155013501a611a8e9b00d210241e883ab151501c667b8e27178a01843008721232901a606a83cd07a201540cf80658756132a022cb1724b24412020c03b086602a40e380410af61a443358407131e3b6419f907320da02f2020c03b002a0f6c0e38133102a010401287090e2a038c32980f28083071c34a81c700e20104204801d05620eac02a80450d0a00ec24c8f5f03aa10cc25a890307b615e47618e0b1d4e26844eb814c808b1d0402a843b078a0ddc1498cbc80830154099807100e61a4440a801d03b61cac3a58527003e01a403f8041086e0f441bb806501e20112032c367003a130c6d98b170cf608ec0608f5113ce2cd45cf874f11ce1272020c03b01c6185c032804107b501fe02a81330d2201c4039872b003e01a440a874b0d2e076c58b80d51b660bf403f83c5238645c406285d080ff2c5c33d84c300aa445c9ec8ba280e71a4440a801d03b61cfc14286f5044a131427c407182661a4440a80550eba01c43a28707050a1be42af822503a209cc01c825328c632f2038c0490eba04cc34888150cf6076c26180550e561d2c2a3869701aa36cc17e93d90a8e03546d9847b174501a640a8d4b04c2055a02ac0130047000c3f4802302f200fc08d871d0e221c1409981890abe0744013802b02e606dc83e931e804f003431885848047008c09680128047062400980030fd2009c099825700aa3d7c0348235046e08b401185ed1f0a3dbc69280051dc6112c0554069804e004c00187e902664bbc02a81db0eba01a4ac1801d08d234340c789f900e2084c51e406980261fa41588f5127ce00144dc84090162112a02ac0270026000c3f4800d25de04ca013c01300061fa4099875d004e41f422285ed007a0a3c0cd8192807b16e430681b0804f004c3ae81db001a4c74040802306be5314641815102561844172402380261d743f482350326009c95185470056074412383148033006c9f5400382d204cc03483ab007e046c090871f00461924977907d088a000c00c802700aa08b438687191f160c5c235402383120034158806902360eac0998f5f263e008c4818073000a00f2039c11b02663a6c0cf821701c649a430b403d801a0cac03994290111008e08d840901aa00f407b802308b101ce15880130e461c642af81d1025e06da034c133002601a4039808d046e08e408a819900fe0e0c00680af08120ac40368b1c811b1c7c039806902660cac00985fd0e461c640c4855f03a20234074809900da12ac2588ca70c624f140f54099826601a40c4872300261c642af81d1011a03a419585fd25de047a046c133046208d403182cf1a4e4c3cac1800d054a331a039d36f002501a6013801300d21d8c38f85ef04720e1a034c027023a08d438f82cf28ae0c4c950806303323d7c1948e9b27ce4fac0af9194804f004c013815280af3d7c8c98aa726d210248c18955272d014601d8f5f003a3e147b7887b27c500ee9ad803b2676015c0288e9b0062349202bc84f1f0e2b3c2118f511eee005402b85871f09015e204804d04323cbc3f282811e0501469ad84230812213c74d8f87024a05b201dcf8926b6108c216804d109e00ec342822d1fb60ac44ac916728d22d347c38f2f0b1e19749f288a71eee3dbc77185e30b4d00ee1b380510075011637384f880773a6c9ad8423081210b4427898d00ae4ab403480450076394c86088970fb24ca44b7403b807603642b6816c80d3263472f9029208e412c24b82c510de1f3c3ea88271132030c2b386891072) (ReplayFast.packedGroup 6 0x554224402d86ce005411b8c01005a025c045402d80e2005411b8c010ab60f3c99b82330bb2001401f83c70b7a2f24224802d03fa030c540832b0e9a021c30592ef14ea07bc17483e3114a10e440c85271b1a51ec5564087807a112419b8a771eea096a038c08714e201c48de93371791021e99b8071237a2f249808015237a112401e8c01067a0cac30580870252504c83e409b979229c2043c0c314de026c0fe4071846e01c40028367003a021c0a1409b9af229d2043c08725ad026631e8b548123598c913408d92ae0282044c4951c4d01a60348448810f025c9944041974e01045ef40699aae0122025c7911bf9007e02b8237000a007c0888c00803f00140098087011204cc02b822d03ee01a48e4804b087610dc61a8527003e4f1493b404b87b6038c24c840b0096185c1fa961d167258f2044c409030d021e02b800500d20f3c1e28fdb02220eac116813304ae3b8c7b790ed24a1015e0308005002601a42618057079e00ec11d813303ea087410d8261010e00bc6d9804507f63a6c89c8f031f0e04f42c980ea80af015c032c00500260192043c0050eb2050c0e3831680af03540348685000a004c1d5808707b6015c74d408788120eac00e8ae2810b0ce40ed406b83be07740fe4029871e52d4035839b13560f6c1bb81e70b2e119c014408195ba458c37c81cd08bd01fe19e8c0080e70b7c6004071800a13fa02fc237038e080a029c4090966197a027cea303163e92024c2dd180100f61718c0080732f24016c02714e500ae00283390df2004c34f86f90672065c0718015020209d48b181cd10224584ae6839528da175411d85730781009e04281fc8047050c07c401780863492008cd750e4d003e37a82dd126646c2006ca730226056c5d98bcf04ea04645d14005800a027c2a38023087610cc054800d25460734ac3957300562a3419f857929860074012832115ee029a006c005254607442a395730056003c39683ed001a066c01e8450801f1d7401580050a8e561cab981db112a0a14395802702650016015875d000a003c89b92c5216e15842938155039a073c0089171005a071c954935b0d9e1c8400b869509a219b48b480731952309c264807e805b0044015800f02aa42dc29392c5226e001401c806117462f140168a730092076ca0e80728093149c19581c51cc245c472c84771cae382c41782bb1c3900e60078f81001e00ac01c801122e205549628005009220bc06a94011b664e1c13b4049a2e205541b68e9a807300e400780110056055485b92c5226e00140299393009e0cac8b88527105e0e3402f804919524f2c86b847080bf0554a00404980922e0413784e304820acc52a4053801e00443ae92c5277a003c015815504b500e6008800f007203e2027c64b02aa07c201cc5d906f1004600281870022003c0158155122a2f12008c02b001e42dc002801701aa445c4e2400f805605540408071000a003c7af801111ba197a008c00f00e200140088039222e014c461403980e200149e595d30a86460a008c00f005605540408071000a03540278f5e801f021c0158155002201c40029171007636cc044800f105e1b3c9c8940109da0582007c03b1b6600ac0aa803922e241a49af89af010e02040388005215e003c75f848505423ec4065835900be023420a94c103521f3c3eb87d12b8a1db43c587710176117407f408d9cbe413c1cc9038801f42bc00780050022022401d802b00e24aa42028005141d0226015875d0a86088c2af88950d9e07343214087810201c41d5836907063d7a040c0d500ff16dc6d9401180e2001401584f3010201fc06a81c102aa021c008837d120d021e0aa80db120d01fe040802b02aa00140e3822309de01c406a807e810313cc1bc407f9186445c2ab807b060e487c2bd93da80f7316446e8f5e80e300ac4e2405190d63d7a01cc043000a00ac81780cd007242dc95980708073001401c88ff005603348178070807300ac817800506f2230c4e240058eba00ac002855f001a014401c81da80a300ac006875d000a157c01c80c901bd00e63f8907d048900ae02a803900a200ac03d8091038e1c8433d80d50a4e1fa403f8061141e030c0d98bc514e626545e7957712c62e1a03fc1c701aa01cc88b8379215e003c04086910b8241f4a6c824d02ad01ee01c80d500a2149c015807b28060cac19d833d00fe01846d985b707f611ec0a081fd03e604fc0e291a103f21ef43dc8a7910b621840bf8122810303546d980610b6e0fec23d8141037607f40f99239027e48748d0407f80e60dac0898011176501ee03d80510e1e076c37986f90dea1d1401c80d50a4e00ac3ae87e900e601fc8b8808a80ff445c6e580ac80f7014438781db0df200e406a8527005601ec1bc87e900e6445c6a18f29025101ce5e2807314e501ee028870f03b61be43a2803901aa149c015875d00f6518c6a39231222e2f1453987e900e501ee03d823505c901ee172936301d2035467b8bb280e7018409f8ba3193a07140d78181189a01ea028c75d0abe073c85b87a1007200ac06a805109da0de44618a7300c22f145d98133027e01cc348801d102a560c258874b0ffa1be41428c9d073e021c2ce8e3680e72f141bc948100e63fac2074073a2fa1304ac184610275014685b811709f61e843ae855f03a2014408b803901aa))) (q (ReplayFast.packedGroup 6 0x1f5c411802500564e3c996402b86ce082c000803d003a003469594a0804b002c012841b00dd0096005836700623004158820d0fae208ca50820b000200f400e803280173d7c1058001001601fc024400b8416000401e800d003a300415880170265000e1b380968003300400180d500160134067802504ea08ac16b828109320004016800d041608ec110868505ca01a42c68326804b000c005804d019e028c86a8499000200b4006820b026600ac342823b00d20a6417c82290ede0d442d4401b800a06f2001c06100060b4c00084ba80070004105808b00150006001820b001600b4006823b059a0b2c19583670516006c37280011c4e3e040be8a81004a09d4010913715610096061821b03ea29bc53582f12861006e19e82b10266082c005802d001a005e57b825700764d3a007c39d2275002e005800f002a005c01f400b804a002c13a8017001e005410582e5051600dc020801b0d0a0192020c3ab000a018a01bc01703b5009600794db052a0a64119800b04ea005c00a820b05ca04e415885bd04ae003401b81db008a013c0bc8fbf15460d7410787cf0fb616b4012883b0592014426b40258ef60094020404f97822e8453888b9177101161d58a5901a600341058fd723da01b201bd4db000a013a00dc0c3036606e45c28ba1178229c433792e12abd003e600800b0416003411d822115ee09d400b828b001e26f402282d30036082c006823b044245fc10d80370416015a00dc04505a6082c006800b15ee005c11d8221001e26f400d4045841600340058af7002e08ec110800f137a0a2c019820b001a08ec110821b04ea00dc67980c3098600140098b1702d638bc9f485270c7244e45c182ef10061ffc43c880f2aaa334201bc0c303722e145d08a7111b64cbc177400f8562002c13a800f02720b4c01b820b001a08ec4f588cf041e1f5444c8221043634947b58f67076a1ae402286c11f0101162618005008900de0068a771a4a01f411e400f8562002c105800d0476089457b8257002e1124336800f006629dc15889eb033a1f3c8558eff006e22841a98f5c806f082c3ba82b113d606743eb87ab0f9e42ac00681b51dfe34947138f69228652ec0bb817b0346001c04e9283167900ce00680e8801f00346988fbb13623d2a005c00b00661f8c00b80370266049c56e820b016a15d40074037806e002c00b81330d0a02943f4820b00ca13fa01bc0330416003411d937d0436002c3f1801702661fa401b86e503920f741034037802e04cc3f4820b001a08ec03081e30186086c019800b027201c4261803700a600bc0ac876880a7082c0068133001600cc3f189fb2ad61d9484680fc807f082c01f4033806608cc00a801700a604cc093806ba2c61dacb2c4053826602943f4863a809f230427c403380160344105800d047608a400b81330fd2004c007c75f07fd002e00b820b08920054600800b05620034047937d001e07241ee8a7100a6240c019400f802e082c2248015180204cc3f4834100c2030c158819d0faa202c005800d00e20a2c2618037009e071c19a802f031a05645c5819117d9002e14b80170416112400a866d001a023c17c81330fd2002c71d81bc80171fa4006820b0892023c030806b00e2030c30e8341056206743ea880b0fae08a410d81b503f6130c01b804f1c0e27bc3af8335001e16a40c6874b0a4e1704072809302ba1fcc8a287bf03962f6c1028975235602e4005404f801a34c471b8fbb1e9604fc4d840378186003410581fd02b229f2012d41b1dbd005e00b82cb02a9005e0128016806700dc6924017980200cc00b82b101aa102403b8f5e806700cc7af8017008e2a9a019cc010562003400b8f5f0066011c9f5854102e226da019c00d006617249f5804788120352019c00d0416131c1de8088802f00341058017098e0154713804f058a04246df841b006606fc7c0403388360034105886b038602441de89b702e23e8a00bc05500663d7c0238077017e005c4f54077922a4faa023c00d092244449f54043939e521c9fc4037a27a3d8a019c05500663d7c48189eb008e230a019cf5f041600340da8aa3042a1f5c41180330086325c0b88037120e4faa021cf8702ce00344da952b2cc605c401b40338006082c0218f5f120627ac7118033008f445c3f5807a808730047af8043001a1724b2593ea808700341de8067001a082c6ee8465026a05bc2558be52a560eba00bc8d910d62442006cc0100ee005c006403598c60232006c2ff0086001401a92b3006a08e47af80d51b66044425485b706d2003201ac04700ee00d2023c2cf2986011a031cb1702ca030a023c063013e135411c82b10812004c21d843709fe545c7af93eb008e240a031c20b00c600f40098098813f0b3ca618231013e0b3c26a8409002608e47af843b086e2a9c6ee95172b06011cb038c610db21b4c27b85f50a2a26ac146409f8026082c01e809988123d7c21d84371bba1fac01b4047808e0ee49bf408784ea01c2010c00500e207f40618a7d004e0eac979861d253e4b7406e861d238e50cc17688710b0e4494010914680e304cc038800516cd01c6038807f03b501c65b5813314ce300419e9163039e1d7c03081e10e9e06142748f8103da152c0618b5b00e203bc13885bd010e0654713408780864bac169810d047501c604c8a66807f) (q (ReplayFast.packedGroup 5 0xc03f875f00d62b7400340018046551c0008f808013030c5de8a7d04f62fb2000c003000208b4043802309fe00247be802e8013002c01180c3046a130c06e800900ea0fec0618dfd10e2210443a885b009607fc006807906b225fca438e5512ba00a44b540098046000c0618bed0e9a002c0f280dd0c3a004c03f8f7d00122e2c9438b9b02c60644a83830d06f5000e00182370001000e001801b01f2000e0018005000208d4261800f1a49004603e8208801b095c01a400b84ae0082004c0811801001e0088c008007007c00280f90379000674d800d1a4a01547c380070002000c54540018002000c07d8f5e80030004003c0070d0a000c19940018012001c119800318020ac4000825700163d7c9f58017003a3be4240857f1de5005e2c9803100ba009496f400b80063004158800d04162c72000c0090002082c00e807300fe04ca004c0070d0a0034001800b00ce00244358db28017000c545800b04160034001801715ee16cc7dd8001001a345c06b934d1b65005e1d58001041601cc600829f0265002e00380030d0a33d4600800305620b9c003820b001a08ec60082d900060ac41d59583108600647af40099ebe000e001800704160034016823b06ce00c4600800104020f7c2dc809700e6470c204816d0bba189a001c0090076082c006802d0476001c018800100063eec8e184091b663d0c9a6816d1e4a178c4d990268013001c004840923850026105800d005a00c460082b10a360d9c3e988930f9e1db40038201078a25c40b685e30012005c03840099a5e4ffc7b740079f0e002c71380070cfe082c000803d0092002433f820b001a000401e808f004e08cc00683e114e1009e00680151a410026013820b001a00b40fe859300623004158808f041a1f5c3c587ab06560004539802b0106016402d80090296077c01980b7009a43542118f3705020b5c2dc8479081a29b453d818d0a621472019cc010562164c018820d0fae1e2c041800903be1eac0a5805b00b24e7401687cf104e40fc6d9848b034241143e4841f108e010c813402b875600b4000800d207e3d0c14881a5091611fc2804007801a16f400580071a420f8404d40078016389c015820b000200f41b3800d0b7a164c0188c010562023c10687d70f161f3c41390ab00920cac5e4884d03fa29cc04a8083000e016402d800903be00cc6d9810301ea0134a5e82811e6e1e6c16b80c30b72201423c840d0c721e8c5368a7b2976485a019c1df034206b47c187c7083e212c0218f76805710240068038804b15a40b6400b80623004158820d0fae208c012800b0056011c0058c010562082c0008031041a) (ReplayFast.packedGroup 3 0x140018007040a030c0438001001207e4006800b03725ad40f18060801b13a47c040098006000406180870c3a001c102801301f2045c03085bd0a4e346a000c003010e001c10280c3000200240fc806103c6042cb5a800b0371002600184c30186001c1028753002600040ed811700c20214195852703c607cc2a8818d10e61eec8a581c0800f000c0038087001600040858060800f000c006808701ba030c0008ab1001208fc6fe814710ee018444f8007021629c2006c05f000217340e393288003001400040078186004499140018026000411b80150466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37119 : (runProg 6 (evenMask 217) (s37119,get4 s37119 0) p37119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h114 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s37119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7765,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4733 u76 76) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z5522,Z1919,Z1919⟩,⟨(R (R Z2775 u22 22) u62 62),(R (R Z7041 u28 28) u92 92),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R Z164 u20 20),Z3767,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2144,Z5748,Z2144,Z2144⟩,⟨(R Z2986 u62 62),Z7192,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4092 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5104 u78 78),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2295,(R (R Z6757 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7426 u28 28) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4308 u22 22) u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5338 u22 22) u86 86),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2537 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3341,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7797 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R (R Z4788 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1956,(R Z5569 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2834 127),(R (R Z7107 u28 28) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z5002 u76 76),Z1273,Z1273⟩,⟨Z2191,(R Z5796 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3035 63),(R (R Z7234 u28 28) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4146 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1494 u95 95),(R Z5140 u78 78),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2344 u111 111),(R (R Z6819 u28 28) u92 92),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3222 126),(R (R Z7469 u40 40) u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z676,Z4446,Z676,Z676⟩,⟨Z1812,(R (R Z5363 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u49 Z2597 49),Z6922,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R (R Z7685 u28 28) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R (R Z7825 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),Z4855,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5654,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7131,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z265,Z3875,Z265,Z265⟩,⟨Z1306,(R Z5023 u76 76),Z1306,Z1306⟩,⟨(R Z2241 u111 111),(R Z5844 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3085,(R (R Z7273 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z474,(R (R Z4260 u22 22) u86 86),Z474,Z474⟩,⟨Z1606,(R Z5168 u78 78),Z1606,Z1606⟩,⟨Z2376,Z6845,Z2376,Z2376⟩,⟨(R u127 Z3249 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4564 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1843 u40 40),(R (R Z5380 u22 22) u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2658,(R (R Z6985 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3458,Z7722,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7846,(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R (R Z4917 u76 76) u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,Z5719,Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4024 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1337 u92 92),(R (R (R Z5073 u22 22) u78 78) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2257,Z6729,Z2257,Z2257⟩,⟨(R Z3119 u92 92),(R (R Z7334 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2505 u104 104) u111 111),(R (R Z6865 u40 40) u104 104),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨(R u127 Z3295 127),(R (R Z7646 u28 28) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4652 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1870 u104 104),(R (R Z5404 u22 22) u86 86),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2705 49),Z7014,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R (R Z7749 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7769 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4741 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1924,Z5539,Z1924,Z1924⟩,⟨(R (R Z2779 u22 22) u62 62),Z7045,(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩⟩,⟨⟨(R u84 Z177 84),Z3793,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4969 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2148,Z5759,Z2148,Z2148⟩,⟨(R Z2990 u62 62),Z7196,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4100 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1452,(R Z5109 u78 78),Z1452,Z1452⟩,⟨(R Z2316 u47 47),Z6774,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u126 Z3210 126),(R (R Z7432 u28 28) u92 92),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z618,(R Z4344 u106 106),Z618,Z618⟩,⟨Z1788,(R (R Z5346 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2543 49),Z6900,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R Z7801 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,Z5595,Z1960,Z1960⟩,⟨(R u127 Z2846 127),(R (R Z7112 u28 28) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z5006 u76 76),Z1283,Z1283⟩,⟨(R Z2214 u47 47),Z5805,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3050 127),Z7246,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4160 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u95 95),(R Z5144 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2349,(R (R Z6826 u28 28) u92 92),Z2349,Z2349⟩,⟨(R u126 Z3226 126),Z7481,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z686,Z4470,Z686,Z686⟩,⟨Z1817,(R (R Z5367 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z6959 u28 28) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7692,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R Z7829 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1065,(R Z4884 u106 106),Z1065,Z1065⟩,⟨Z2022,(R Z5688 u106 106),Z2022,Z2022⟩,⟨(R u88 Z2889 88),Z7135,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3884,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1319,(R Z5034 u76 76),Z1319,Z1319⟩,⟨Z2245,(R Z5850 u106 106),Z2245,Z2245⟩,⟨(R Z3094 u28 28),(R (R Z7277 u40 40) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z482,(R (R Z4270 u22 22) u86 86),Z482,Z482⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5175 u78 78) u106 106),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6849 u40 40) u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 Z3257 127),Z7625,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4584,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R (R Z5385 u22 22) u86 86),Z1848,Z1848⟩,⟨Z2678,(R (R Z6994 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3464,Z7733,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2128,(R Z5725 u106 106),Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4040,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R (R (R Z5077 u22 22) u78 78) u86 86),Z1355,Z1355⟩,⟨Z2261,Z6739,Z2261,Z2261⟩,⟨(R Z3123 u92 92),(R (R Z7346 u40 40) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4290 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1723,(R (R Z5324 u22 22) u86 86),Z1723,Z1723⟩,⟨(R u49 Z2514 49),Z6869,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),(R (R Z7650 u28 28) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4664 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,(R (R Z5409 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u113 Z2727 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R (R Z7753 u40 40) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R Z7779 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4754 u78 78),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1932,Z5546,Z1932,Z1932⟩,⟨(R u126 Z2793 126),Z7051,(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3811,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1259,(R Z4975 u76 76),Z1259,Z1259⟩,⟨Z2152,(R Z5770 u106 106),Z2152,Z2152⟩,⟨(R u126 Z2998 126),(R (R Z7220 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4125 u22 22) u78 78) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1471 u31 31),(R (R Z5120 u78 78) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2326,Z6788,Z2326,Z2326⟩,⟨(R u126 Z3214 126),Z7451,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4360,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1797,(R (R Z5353 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2547 49),Z6907,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R (R Z7676 u28 28) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7813,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4796 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1970,Z5604,Z1970,Z1970⟩,⟨(R u127 Z2852 127),(R (R Z7116 u28 28) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,(R Z5010 u76 76),Z1288,Z1288⟩,⟨Z2223,(R Z5819 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z7254,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4176 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,(R (R Z5150 u78 78) u106 106),Z1506,Z1506⟩,⟨Z2355,(R (R Z6832 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z7577 u28 28) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4494,Z691,Z691⟩,⟨Z1822,(R (R Z5371 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R (R Z6973 u28 28) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R (R Z7705 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z7833,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z4905 u22 22) u76 76) u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5703,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u88 Z2900 88),Z7142,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3980 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,(R (R Z5039 u76 76) u106 106),Z1323,Z1323⟩,⟨Z2249,Z5864,Z2249,Z2249⟩,⟨Z3099,Z7290,Z3099,Z3099⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4276 u22 22) u86 86),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u88 Z1652 88),(R Z5188 u78 78),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2477 u47 47),Z6854,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4604,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1859,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1859,Z1859⟩,⟨(R u84 Z2683 84),Z6999,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,(R (R (R Z4942 u22 22) u76 76) u86 86),Z1174,Z1174⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z7166,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R (R Z5081 u22 22) u78 78) u86 86) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2276,Z6744,Z2276,Z2276⟩,⟨(R u63 Z3140 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4296 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1735,(R (R Z5330 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6875,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7655 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),Z4680,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1899,Z5427,Z1899,Z1899⟩,⟨(R u113 Z2738 113),Z7026,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z7757,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7789,(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z4784 u22 22) u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1942,Z5555,Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z7077,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R Z4991 u76 76),Z1265,Z1265⟩,⟨Z2156,Z5777,Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R (R Z7229 u28 28) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4132 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1481,(R Z5134 u78 78),Z1481,Z1481⟩,⟨Z2338,Z6813,Z2338,Z2338⟩,⟨(R u126 Z3218 126),(R (R Z7461 u40 40) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4432,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R (R Z5357 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2551 49),Z6911,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z7680 u28 28) u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R (R Z7821 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4818,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1974 u104 104),Z5622,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2870,Z7123,Z2870,Z2870⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1296,(R Z5015 u76 76),Z1296,Z1296⟩,⟨(R Z2236 u111 111),(R Z5839 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3071,Z7263,Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4256 u22 22) u86 86),Z459,Z459⟩,⟨(R u126 Z1530 126),(R Z5160 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2363,(R (R Z6841 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z695,Z4538,Z695,Z695⟩,⟨Z1832,(R (R Z5376 u22 22) u86 86),Z1832,Z1832⟩,⟨(R u113 Z2636 113),(R (R Z6978 u28 28) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R Z7714 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z7839,(R u1 Z89 1)⟩,⟨Z1141,(R (R Z4911 u76 76) u78 78),Z1141,Z1141⟩,⟨Z2087,Z5714,Z2087,Z2087⟩,⟨(R u49 Z2917 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3996,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1333,(R Z5045 u76 76),Z1333,Z1333⟩,⟨Z2253,(R (R Z6719 u28 28) u92 92),Z2253,Z2253⟩,⟨Z3109,Z7302,Z3109,Z3109⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4280 u22 22) u86 86),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5316 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6860,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7641 u28 28) u92 92),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4628,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1866 u104 104),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2693 84),Z7007,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3496,Z7743,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2140,Z5739,Z2140,Z2140⟩,⟨Z2961,Z7173,Z2961,Z2961⟩⟩,⟨⟨Z353,(R Z4078 u76 76),Z353,Z353⟩,⟨Z1382,(R (R (R Z5085 u22 22) u78 78) u86 86),Z1382,Z1382⟩,⟨(R (R Z2291 u76 76) u106 106),Z6749,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7382 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z574,(R (R Z4302 u22 22) u86 86),Z574,Z574⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5334 u22 22) u86 86),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u113 Z2533 113),Z6882,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R (R Z7662 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨Z1906,Z5476,Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z7032,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3555,Z7761,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z7766,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,Z5532,Z1920,Z1920⟩,⟨(R Z2776 u22 22),Z7042,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z165 u20 20),Z3769,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4952 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2145,Z5750,Z2145,Z2145⟩,⟨(R Z2987 u62 62),Z7193,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4094 u76 76) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5105 u78 78),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2300,Z6759,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4320,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1765,(R (R Z5341 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6895,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7798 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z949 84),(R (R Z4789 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1957,Z5573,Z1957,Z1957⟩,⟨(R u127 Z2837 127),(R (R Z7108 u28 28) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z5003 u76 76),Z1274,Z1274⟩,⟨Z2197,(R Z5798 u106 106),Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R (R Z7236 u28 28) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4150 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u95 95),(R (R Z5141 u78 78) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2345 u111 111),(R (R Z6820 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3223 126),(R (R Z7470 u40 40) u104 104),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z677,Z4452,Z677,Z677⟩,⟨Z1813,(R (R Z5364 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u49 Z2598 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R (R Z7686 u28 28) u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R (R Z7826 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),Z4856,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5659,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7132,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1307,(R Z5027 u76 76),Z1307,Z1307⟩,⟨Z2242,(R Z5845 u106 106),Z2242,Z2242⟩,⟨Z3088,(R (R Z7274 u40 40) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z475,(R (R Z4262 u22 22) u86 86),Z475,Z475⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R Z5170 u78 78),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u126 Z2377 126),Z6846,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3250 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4568,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1844 u40 40),(R (R Z5382 u22 22) u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2664,Z6987,Z2664,Z2664⟩,⟨Z3460,Z7723,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7848,(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R (R Z4918 u76 76) u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z5720,Z2121,Z2121⟩,⟨(R u49 Z2929 49),Z7158,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1338 u92 92),(R (R (R Z5074 u22 22) u78 78) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2258,Z6731,Z2258,Z2258⟩,⟨(R Z3120 u92 92),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5321 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R (R Z7647 u28 28) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4656 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5405 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z7015,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R (R Z7750 u40 40) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R (R Z7776 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4744 u76 76) u106 106),Z864,Z864⟩,⟨Z1929,Z5543,Z1929,Z1929⟩,⟨(R u126 Z2781 126),(R (R Z7046 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u84 Z179 84),Z3794,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1235,(R Z4970 u76 76),Z1235,Z1235⟩,⟨Z2149,(R Z5761 u106 106),Z2149,Z2149⟩,⟨(R Z2991 u62 62),Z7197,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4104 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1464,(R Z5111 u78 78),Z1464,Z1464⟩,⟨(R Z2317 u47 47),Z6777,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u126 Z3211 126),(R (R Z7437 u40 40) u104 104),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4348,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1789,(R (R Z5348 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2544 49),Z6901,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z7673 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z7802 u40 40) u104 104),Z35⟩,⟨Z969,(R (R Z4793 u22 22) u86 86),Z969,Z969⟩,⟨Z1967,Z5598,Z1967,Z1967⟩,⟨(R u127 Z2847 127),(R (R Z7113 u28 28) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,(R Z5007 u76 76),Z1285,Z1285⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z7247,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4164 u78 78) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z5145 u78 78),Z1500,Z1500⟩,⟨Z2350,(R (R Z6827 u28 28) u92 92),Z2350,Z2350⟩,⟨(R u126 Z3227 126),(R (R Z7567 u28 28) u92 92),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z688,Z4480,Z688,Z688⟩,⟨Z1818,(R (R Z5368 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u113 Z2622 113),Z6960,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7694,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R (R Z7830 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1069,(R Z4885 u106 106),Z1069,Z1069⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5691 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u88 Z2892 88),Z7136,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1320,(R (R Z5036 u76 76) u106 106),Z1320,Z1320⟩,⟨Z2246,Z5857,Z2246,Z2246⟩,⟨(R Z3095 u28 28),Z7283,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z483,(R (R Z4272 u22 22) u86 86),Z483,Z483⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R Z5183 u78 78),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7633 u28 28) u92 92),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4592,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1852,(R (R Z5386 u22 22) u86 86),Z1852,Z1852⟩,⟨(R u84 Z2680 84),Z6995,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3465,(R (R Z7734 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),Z5728,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),Z7163,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4052 u76 76) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R (R (R Z5078 u22 22) u78 78) u86 86),Z1356,Z1356⟩,⟨Z2262,(R (R Z6741 u40 40) u104 104),Z2262,Z2262⟩,⟨Z3124,Z7351,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4291 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1726,(R (R Z5325 u22 22) u86 86),Z1726,Z1726⟩,⟨(R u49 Z2515 49),Z6870,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7651 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R Z4666 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1892,(R (R Z5412 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u113 Z2731 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,Z7754,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R Z7780 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R Z4757 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,Z5547,Z1933,Z1933⟩,⟨(R (R Z2802 u86 86) u114 114),Z7052,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1260,(R Z4976 u76 76),Z1260,Z1260⟩,⟨Z2153,(R Z5771 u106 106),Z2153,Z2153⟩,⟨(R u126 Z3004 126),Z7226,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4126 u22 22) u78 78) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1478,(R Z5122 u78 78),Z1478,Z1478⟩,⟨Z2327,Z6790,Z2327,Z2327⟩,⟨(R u126 Z3215 126),(R (R Z7454 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4372,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,(R (R Z5354 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2548 49),Z6908,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R Z7677 u28 28) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R (R Z7818 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4797 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1971 u104 104),Z5605,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2855,(R (R Z7117 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R Z5012 u76 76),Z1293,Z1293⟩,⟨Z2224,(R Z5821 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z7255,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,(R Z5153 u78 78),Z1512,Z1512⟩,⟨Z2357,Z6834,Z2357,Z2357⟩,⟨(R u63 Z3233 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,Z4500,Z692,Z692⟩,⟨Z1826,(R (R Z5373 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z7711,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7835,(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R (R Z4906 u76 76) u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2029 u111 111),Z5708,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u88 Z2903 88),(R (R Z7145 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z3986 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1324,(R (R Z5040 u76 76) u106 106),Z1324,Z1324⟩,⟨Z2250,Z5869,Z2250,Z2250⟩,⟨Z3100,Z7291,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4277 u22 22) u86 86),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5313 u22 22) u86 86),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R (R Z2478 u40 40) u47 47),Z6855,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨(R u63 Z3272 63),(R (R Z7637 u28 28) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4608,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,(R (R Z5392 u22 22) u86 86),Z1860,Z1860⟩,⟨Z2690,Z7000,Z2690,Z2690⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2137,(R Z5734 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2955 113),Z7167,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4068 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5082 u22 22) u78 78) u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2285,Z6745,Z2285,Z2285⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7377 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4298 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1736,(R (R Z5331 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u113 Z2530 113),Z6876,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R (R Z7657 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z793 79),Z4684,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1900,Z5445,Z1900,Z1900⟩,⟨(R u113 Z2739 113),Z7027,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7758,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7791,(R u65 Z26 65)⟩,⟨Z917,(R (R Z4785 u22 22) u86 86),Z917,Z917⟩,⟨Z1943,(R Z5559 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z7096,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1267,(R Z4997 u76 76),Z1267,Z1267⟩,⟨Z2159,Z5784,Z2159,Z2159⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4136 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1482,(R Z5136 u78 78),Z1482,Z1482⟩,⟨Z2339,Z6815,Z2339,Z2339⟩,⟨(R u126 Z3219 126),Z7463,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4436,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,(R (R Z5359 u22 22) u86 86),Z1809,Z1809⟩,⟨Z2594,Z6912,Z2594,Z2594⟩,⟨Z3392,(R (R Z7681 u28 28) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7822 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4819 u106 106),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1976 u104 104),(R Z5633 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2880 u40 40),Z7127,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z251,Z3864,Z251,Z251⟩,⟨Z1297,(R Z5017 u76 76),Z1297,Z1297⟩,⟨(R Z2237 u111 111),(R Z5840 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3073,(R (R Z7265 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z463,(R (R Z4257 u22 22) u86 86),Z463,Z463⟩,⟨(R u126 Z1533 126),(R Z5161 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2366,Z6842,Z2366,Z2366⟩,⟨(R u63 Z3241 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨Z1833,(R (R Z5377 u22 22) u86 86),Z1833,Z1833⟩,⟨Z2645,(R (R Z6979 u28 28) u92 92),Z2645,Z2645⟩,⟨Z3452,(R (R Z7715 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z7842,(R u1 Z90 1)⟩,⟨Z1142,(R (R Z4912 u76 76) u78 78),Z1142,Z1142⟩,⟨Z2089,Z5715,Z2089,Z2089⟩,⟨(R u49 Z2920 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4000,Z300,Z300⟩,⟨Z1334,(R Z5051 u76 76),Z1334,Z1334⟩,⟨Z2254,Z6721,Z2254,Z2254⟩,⟨Z3111,Z7321,Z3111,Z3111⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4282 u22 22) u86 86),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5317 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6861,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7642 u28 28) u92 92),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R Z1867 u104 104),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2694 u114 114),(R (R Z7009 u40 40) u104 104),(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3498,Z7744,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,⟨(R u88 Z1216 88),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2141,Z5740,Z2141,Z2141⟩,⟨Z2965,Z7177,Z2965,Z2965⟩⟩,⟨⟨Z354,(R Z4084 u76 76),Z354,Z354⟩,⟨Z1383,(R (R (R Z5086 u22 22) u78 78) u86 86),Z1383,Z1383⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6752 u28 28) u92 92),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),Z7390,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,(R (R Z4304 u22 22) u86 86),Z576,Z576⟩,⟨(R Z1760 u106 106),(R (R Z5335 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2534 113),Z6884,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R (R Z7663 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1907,Z5478,Z1907,Z1907⟩,⟨Z2750,Z7036,Z2750,Z2750⟩,⟨Z3557,Z7762,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7767,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,(R Z5535 u106 106),Z1922,Z1922⟩,⟨(R (R Z2777 u22 22) u62 62),Z7043,(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩⟩,⟨⟨(R Z167 u20 20),Z3773,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4958 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2146,(R Z5754 u106 106),Z2146,Z2146⟩,⟨(R Z2988 u62 62),Z7194,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4096 u76 76) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),(R Z5107 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2303,Z6761,Z2303,Z2303⟩,⟨(R u126 Z3208 126),(R (R Z7429 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z590 u28 28),Z4336,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1770,(R (R Z5342 u22 22) u86 86),Z1770,Z1770⟩,⟨(R (R u113 Z2540 113) u114 114),Z6896,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3352,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7799 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R (R Z4790 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1958,Z5577,Z1958,Z1958⟩,⟨(R u127 Z2840 127),(R (R Z7110 u28 28) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,(R Z5004 u76 76),Z1280,Z1280⟩,⟨Z2198,(R Z5800 u106 106),Z2198,Z2198⟩,⟨(R u127 Z3045 127),(R (R Z7237 u28 28) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u95 95),(R Z5142 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2347 u111 111),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3224 126),(R (R Z7471 u40 40) u104 104),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z680,Z4456,Z680,Z680⟩,⟨Z1814,(R (R Z5365 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2609 49),Z6927,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,(R (R Z7687 u28 28) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,(R (R Z7827 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z1063,(R Z4861 u106 106),Z1063,Z1063⟩,⟨Z2015,Z5667,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u40 40),Z7133,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1308,(R (R Z5029 u76 76) u106 106),Z1308,Z1308⟩,⟨Z2243,(R Z5847 u106 106),Z2243,Z2243⟩,⟨Z3092,(R (R Z7275 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z478,(R (R Z4266 u22 22) u86 86),Z478,Z478⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R Z5173 u78 78) u106 106),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u126 Z2382 126),Z6847,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3253 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4576,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1846,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1846,Z1846⟩,⟨(R Z2670 u20 20),Z6991,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,Z7724,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,Z7852,(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R (R Z4919 u76 76) u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,Z5722,Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z7159,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1340 u92 92),(R (R (R Z5075 u22 22) u78 78) u86 86),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2259,(R (R Z6736 u28 28) u92 92),Z2259,Z2259⟩,⟨(R Z3121 u92 92),(R (R Z7339 u28 28) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5322 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R (R Z7648 u28 28) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4660 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R (R Z5406 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7751 u40 40) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R (R Z7777 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4747 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1930,(R Z5544 u106 106),Z1930,Z1930⟩,⟨Z2782,Z7048,Z2782,Z2782⟩⟩,⟨⟨(R u84 Z183 84),Z3799,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1236,(R (R Z4972 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2150,(R Z5768 u106 106),Z2150,Z2150⟩,⟨(R u126 Z2992 126),(R (R Z7215 u28 28) u92 92),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z390,(R Z4108 u76 76),Z390,Z390⟩,⟨Z1465,(R Z5112 u78 78),Z1465,Z1465⟩,⟨(R Z2318 u47 47),Z6783,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3212 126),(R (R Z7446 u40 40) u104 104),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4352,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1791,(R (R Z5349 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2545 49),Z6902,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R (R Z7674 u28 28) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7808,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4794 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u127 Z2849 127),(R (R Z7114 u28 28) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R Z5008 u76 76),Z1286,Z1286⟩,⟨Z2218,Z5814,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R (R Z7250 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1501,(R Z5146 u78 78),Z1501,Z1501⟩,⟨Z2352,(R (R Z6828 u28 28) u92 92),Z2352,Z2352⟩,⟨(R u126 Z3228 126),(R (R Z7569 u28 28) u92 92),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z689,(R Z4488 u106 106),Z689,Z689⟩,⟨Z1820,(R (R Z5369 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u113 Z2623 113),(R (R Z6971 u28 28) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7696,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R (R Z7831 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),(R Z4887 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5700,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2896,(R (R Z7138 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨Z286,Z3950,Z286,Z286⟩,⟨Z1321,(R (R Z5037 u76 76) u106 106),Z1321,Z1321⟩,⟨Z2247,Z5858,Z2247,Z2247⟩,⟨(R Z3096 u28 28),Z7284,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z484,(R (R Z4274 u22 22) u86 86),Z484,Z484⟩,⟨(R u88 Z1646 88),(R Z5185 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2475 u40 40) u47 47),Z6852,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨(R u63 Z3269 63),(R (R Z7634 u28 28) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4596 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1853,(R (R Z5387 u22 22) u86 86),Z1853,Z1853⟩,⟨Z2681,Z6996,Z2681,Z2681⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z5729,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),Z7164,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1361,(R (R (R Z5079 u22 22) u78 78) u86 86),Z1361,Z1361⟩,⟨Z2273,Z6742,Z2273,Z2273⟩,⟨(R u63 Z3136 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4292 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1729,(R (R Z5328 u22 22) u86 86),Z1729,Z1729⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z7652 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),(R Z4668 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,(R (R Z5413 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,Z7755,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R (R Z7781 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z889 u22 22),(R (R Z4761 u78 78) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,(R Z5552 u106 106),Z1934,Z1934⟩,⟨Z2806,(R (R Z7070 u28 28) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1262,(R Z4980 u76 76),Z1262,Z1262⟩,⟨Z2154,(R Z5772 u106 106),Z2154,Z2154⟩,⟨(R (R Z3015 u106 106) u114 114),(R (R Z7227 u28 28) u92 92),(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4127 u22 22) u78 78) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1479,(R Z5123 u78 78),Z1479,Z1479⟩,⟨Z2329,Z6791,Z2329,Z2329⟩,⟨(R u126 Z3216 126),Z7459,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4392,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,(R (R Z5355 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2549 49),Z6909,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R (R Z7678 u28 28) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R (R Z7819 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4815,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1972 u104 104),Z5611,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,Z7118,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1294,(R Z5013 u76 76),Z1294,Z1294⟩,⟨Z2229,Z5832,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7256,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4182 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1522 u22 22) u62 62),(R Z5155 u78 78),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨Z2359,Z6836,Z2359,Z2359⟩,⟨(R u63 Z3234 63),Z7586,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,Z4514,Z693,Z693⟩,⟨Z1827,(R (R Z5374 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R (R Z6976 u28 28) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R Z7712 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7836,Z87⟩,⟨Z1075,(R (R Z4907 u76 76) u78 78),Z1075,Z1075⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R Z2906 u104 104),Z7146,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z3988 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1331,(R Z5043 u76 76),Z1331,Z1331⟩,⟨Z2251,Z6713,Z2251,Z2251⟩,⟨Z3105,Z7292,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4278 u22 22) u86 86),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1659,(R (R Z5314 u22 22) u86 86),Z1659,Z1659⟩,⟨(R (R Z2479 u40 40) u47 47),(R (R Z6856 u40 40) u104 104),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨(R u63 Z3273 63),(R (R Z7638 u28 28) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4612,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1864,(R (R Z5393 u22 22) u86 86),Z1864,Z1864⟩,⟨(R u84 Z2691 84),(R (R Z7002 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3493,(R (R Z7741 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2138,(R Z5735 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2956 113),Z7169,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5083 u22 22) u78 78) u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2289 u106 106),Z6746,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7380 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4299 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1737,(R (R Z5332 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z6877,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R (R Z7658 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z794 79),Z4688,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1901,Z5460,Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z7029,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z7759,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7795,(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R Z4786 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1944,(R Z5567 u106 106),Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1268,(R Z4998 u76 76),Z1268,Z1268⟩,⟨Z2162,Z5793,Z2162,Z2162⟩,⟨(R u63 Z3025 63),(R (R Z7232 u28 28) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4140 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R Z5138 u78 78),Z1491,Z1491⟩,⟨Z2340,Z6816,Z2340,Z2340⟩,⟨(R u126 Z3220 126),Z7467,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4440,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1810,(R (R Z5360 u22 22) u86 86),Z1810,Z1810⟩,⟨(R u49 Z2595 49),Z6915,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,(R (R Z7683 u28 28) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R (R Z7823 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1023,Z4820,Z1023,Z1023⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z7128,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1298,(R Z5019 u76 76),Z1298,Z1298⟩,⟨(R Z2238 u111 111),(R Z5841 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3079,Z7271,Z3079,Z3079⟩⟩,⟨⟨Z471,(R (R Z4258 u22 22) u86 86),Z471,Z471⟩,⟨(R u126 Z1539 126),(R Z5163 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2371 u62 62),Z6843,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7605 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z697,Z4554,Z697,Z697⟩,⟨Z1834,(R (R Z5378 u22 22) u86 86),Z1834,Z1834⟩,⟨Z2647,(R (R Z6980 u28 28) u92 92),Z2647,Z2647⟩,⟨Z3454,(R (R Z7716 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7844,(R u1 Z91 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z4914 u76 76) u78 78) u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2099,Z5717,Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4016,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1335 u92 92),(R Z5052 u76 76),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2255,(R (R Z6724 u40 40) u104 104),Z2255,Z2255⟩,⟨Z3114,(R (R Z7332 u28 28) u92 92),Z3114,Z3114⟩⟩,⟨⟨Z512,(R (R Z4283 u22 22) u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5318 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2503 u111 111),(R (R Z6863 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7644 u28 28) u92 92),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4636,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1868,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1868,Z1868⟩,⟨Z2700,Z7011,Z2700,Z2700⟩,⟨Z3500,Z7746,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨(R u88 Z1217 88),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2142,Z5744,Z2142,Z2142⟩,⟨Z2979,Z7179,Z2979,Z2979⟩⟩,⟨⟨Z364,(R Z4086 u76 76),Z364,Z364⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5088 u78 78),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2293 u76 76),Z6754,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3163 127),(R (R Z7423 u28 28) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R (R Z4306 u22 22) u86 86),Z580,Z580⟩,⟨(R Z1761 u114 114),(R (R Z5336 u22 22) u86 86),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2535 113),(R (R Z6889 u28 28) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R (R Z7665 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z5510,Z1912,Z1912⟩,⟨Z2753,Z7038,Z2753,Z2753⟩,⟨Z3564,Z7763,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7768,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5538,Z1923,Z1923⟩,⟨(R (R Z2778 u22 22) u62 62),Z7044,(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨(R u84 Z173 84),Z3774,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1228 88),(R Z4968 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2147,Z5758,Z2147,Z2147⟩,⟨Z2989,(R (R Z7195 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4098 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,(R (R Z5108 u78 78) u106 106),Z1447,Z1447⟩,⟨Z2304,Z6762,Z2304,Z2304⟩,⟨(R u126 Z3209 126),(R (R Z7430 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z591 u28 28),Z4340,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1787,(R (R Z5343 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u49 Z2542 49),Z6899,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7800 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z951 84),(R (R Z4791 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1959,Z5581,Z1959,Z1959⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,(R (R Z5005 u76 76) u106 106),Z1282,Z1282⟩,⟨(R Z2212 u47 47),Z5804,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3049 127),(R (R Z7241 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1497 u95 95),(R Z5143 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2348,(R (R Z6824 u28 28) u92 92),Z2348,Z2348⟩,⟨(R u126 Z3225 126),(R (R Z7472 u40 40) u104 104),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z685,Z4460,Z685,Z685⟩,⟨Z1815,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z6945,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7690 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7828 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1064,Z4874,Z1064,Z1064⟩,⟨Z2016,Z5675,Z2016,Z2016⟩,⟨Z2886,Z7134,Z2886,Z2886⟩⟩,⟨⟨(R Z272 u22 22),Z3882,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1311 u28 28),(R Z5032 u76 76),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2244,(R Z5848 u106 106),Z2244,Z2244⟩,⟨(R Z3093 u28 28),(R (R Z7276 u40 40) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z480,(R (R Z4268 u22 22) u86 86),Z480,Z480⟩,⟨(R (R Z1629 u28 28) u31 31),(R (R Z5174 u78 78) u106 106),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u126 Z2388 126),Z6848,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3254 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4578,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1847,(R (R Z5384 u22 22) u86 86),Z1847,Z1847⟩,⟨(R Z2671 u20 20),Z6993,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,Z7726,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,Z5723,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z7160,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R (R (R Z5076 u22 22) u78 78) u86 86),Z1341,Z1341⟩,⟨Z2260,Z6738,Z2260,Z2260⟩,⟨(R Z3122 u92 92),Z7344,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,(R (R Z5323 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R (R Z7649 u28 28) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4662 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R (R Z5408 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R (R Z7752 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7778 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4752 u22 22) u78 78) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1931,Z5545,Z1931,Z1931⟩,⟨(R u126 Z2787 126),Z7050,(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3810,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1247,(R Z4973 u76 76),Z1247,Z1247⟩,⟨Z2151,(R Z5769 u106 106),Z2151,Z2151⟩,⟨Z2995,Z7216,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z391 88),(R Z4116 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1470 u31 31),(R Z5116 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2319 u47 47),(R (R Z6786 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3213 126),Z7448,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1796,(R (R Z5352 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2546 49),(R (R Z6905 u28 28) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7675 u28 28) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7810,(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R (R Z4795 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,(R Z5601 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2850 127),(R (R Z7115 u28 28) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5009 u76 76),Z1287,Z1287⟩,⟨Z2219,(R Z5818 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3057 127),Z7252,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4172 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R Z5149 u78 78),Z1503,Z1503⟩,⟨Z2353,Z6829,Z2353,Z2353⟩,⟨(R u126 Z3229 126),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z690,Z4492,Z690,Z690⟩,⟨Z1821,(R (R Z5370 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u113 Z2624 113),(R (R Z6972 u28 28) u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R (R Z7698 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R (R Z7832 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),Z4898,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5702,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u88 Z2898 88),Z7140,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z3976 u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1322,(R (R Z5038 u76 76) u106 106),Z1322,Z1322⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨(R Z3097 u28 28),Z7285,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z485,(R (R Z4275 u22 22) u86 86),Z485,Z485⟩,⟨(R u88 Z1647 88),(R Z5187 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2476 u40 40) u47 47),Z6853,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨(R u63 Z3270 63),(R (R Z7635 u28 28) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4600,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1858,(R (R Z5388 u22 22) u86 86),Z1858,Z1858⟩,⟨(R u84 Z2682 84),Z6997,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3488,Z7736,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1171,Z1171⟩,⟨(R Z2133 u106 106),(R Z5732 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z7165,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R (R Z5080 u22 22) u78 78) u86 86),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2274,Z6743,Z2274,Z2274⟩,⟨(R u63 Z3137 63),Z7365,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4294 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1730,(R (R Z5329 u22 22) u86 86),Z1730,Z1730⟩,⟨(R u49 Z2522 49),Z6874,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3319,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R (R Z5415 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z7022,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,Z7756,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7788,(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R Z4764 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1941,Z5554,Z1941,Z1941⟩,⟨(R u63 Z2808 63),(R (R Z7075 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3817,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1264,(R Z4981 u76 76),Z1264,Z1264⟩,⟨Z2155,Z5775,Z2155,Z2155⟩,⟨Z3018,(R (R Z7228 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R (R Z4128 u22 22) u78 78) u86 86),Z406,Z406⟩,⟨Z1480,(R Z5127 u78 78),Z1480,Z1480⟩,⟨Z2330,(R (R Z6811 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u126 Z3217 126),Z7460,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4424,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2550 49),(R (R Z6910 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R (R Z7679 u28 28) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R Z7820 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4816,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z1973 u104 104),Z5619,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2860,(R (R Z7121 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1295,(R (R Z5014 u76 76) u106 106),Z1295,Z1295⟩,⟨Z2235,Z5833,Z2235,Z2235⟩,⟨Z3068,(R (R Z7258 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z455,(R (R Z4254 u22 22) u86 86),Z455,Z455⟩,⟨Z1527,(R (R Z5158 u78 78) u106 106),Z1527,Z1527⟩,⟨Z2361,Z6839,Z2361,Z2361⟩,⟨(R u63 Z3237 63),Z7587,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4534,Z694,Z694⟩,⟨Z1828,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R (R Z6977 u28 28) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z7713 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7837,Z88⟩,⟨Z1129,(R (R Z4910 u76 76) u78 78),Z1129,Z1129⟩,⟨Z2084,Z5713,Z2084,Z2084⟩,⟨Z2912,(R (R Z7152 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3992,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1332,(R Z5044 u76 76),Z1332,Z1332⟩,⟨Z2252,Z6714,Z2252,Z2252⟩,⟨Z3108,Z7297,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4279 u22 22) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5315 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,Z6858,Z2493,Z2493⟩,⟨(R u63 Z3274 63),(R (R Z7640 u28 28) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4624 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1865 u104 104),(R (R Z5394 u22 22) u86 86),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2692 84),Z7004,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z7172,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,(R Z4076 u76 76),Z349,Z349⟩,⟨Z1381,(R (R (R Z5084 u22 22) u78 78) u86 86),Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u106 106),Z6747,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7381 u40 40) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z567,(R (R Z4300 u22 22) u86 86),Z567,Z567⟩,⟨Z1751,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2532 113),Z6878,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4696,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1905,Z5461,Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z7030,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z7760,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7796,(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R Z4787 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1955,(R Z5568 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1271,(R Z5000 u76 76),Z1271,Z1271⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R (R Z7233 u28 28) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4144 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z5139 u78 78),Z1492,Z1492⟩,⟨(R Z2342 u111 111),(R (R Z6818 u28 28) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3221 126),(R (R Z7468 u40 40) u104 104),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4444 u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1811,(R (R Z5361 u22 22) u86 86),Z1811,Z1811⟩,⟨(R u49 Z2596 49),Z6921,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,(R (R Z7684 u28 28) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R (R Z7824 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1038,Z4822,Z1038,Z1038⟩,⟨(R (R Z1998 u40 40) u47 47),Z5647,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7130 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1305,(R (R Z5022 u76 76) u106 106),Z1305,Z1305⟩,⟨(R Z2240 u111 111),(R Z5843 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3082,(R (R Z7272 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z472,(R (R Z4259 u22 22) u86 86),Z472,Z472⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5165 u78 78) u106 106),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R Z2373 u62 62),Z6844,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3248 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4556,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1838,(R (R Z5379 u22 22) u86 86),Z1838,Z1838⟩,⟨Z2652,(R (R Z6981 u28 28) u92 92),Z2652,Z2652⟩,⟨Z3456,(R (R Z7717 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7845,(R u1 Z92 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4915 u76 76) u78 78),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2107,(R Z5718 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2926 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1336 u92 92),(R Z5054 u76 76),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2256,Z6726,Z2256,Z2256⟩,⟨Z3118,(R (R Z7333 u28 28) u92 92),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4284 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5319 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6864 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4640,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1869 u104 104),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2701 49),Z7012,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,(R (R Z7748 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3765,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1218 88),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,Z5747,Z2143,Z2143⟩,⟨Z2981,(R (R Z7181 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z374 u24 24),(R Z4088 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5098 u78 78),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6755,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7424 u28 28) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z587,(R (R Z4307 u22 22) u86 86),Z587,Z587⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5337 u22 22) u86 86),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2536 113),Z6891,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3335,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4724,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5514 u106 106),Z1918,Z1918⟩,⟨Z2756,Z7040,Z2756,Z2756⟩,⟨Z3572,Z7764,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37119 ok37119)
