import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 1026907586123563038) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1112510067393658948) (lf 106115691421857) (lf 106115691421857)) (node (lf 1053968771944571074) (lf 792721502595579936) (lf 1053968771944571074) (lf 1053968771944571074))) (node (node (lf 112160656195725) (lf 3424599) (lf 112160656195725) (lf 112160656195725)) (node (lf 12684992653) (lf 9297933718055750565916) (lf 12684992653) (lf 12684992653)) (node (lf 13490512069) (lf 6493893499862860808200) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 8781650081564498575420) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 138551552508028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 8265096213702441074752) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 8190993956846249820172) (lf 16443482325) (lf 16443482325)) (lf 16443416757)) (node (node (lf 14832378013) (lf 1116999922454822970) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311925) (lf 78073312411662) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 882783599538503694) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140203773386943))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 15302230184) (lf 1116991673299042356) (lf 15302230184) (lf 15302230184)) (node (lf 9445602264933595545760) (lf 1153030368271532102) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 87968178634784) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583343) (lf 8265105201110486532124) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 9445426594857286320136) (lf 1925327) (lf 1925327)) (node (lf 8657952849) (lf 9445723865418042146884) (lf 8657952849) (lf 8657952849))) (node (node (lf 1319065) (lf 1116999920441557020) (lf 1319065) (lf 1319065)) (node (lf 2023575) (lf 806241099449761800) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 7305703363693911605260) (lf 14430134471) (lf 14430134471)) (lf 8389615675)) (node (node (lf 52228882915343) (lf 1144024264971190283) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 891811143248035872) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 1071934784022609934) (lf 1826911) (lf 1826911)) (lf 70926889590849))) (node (node (node (lf 40134926082057) (lf 3309885) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782921) (lf 1008922874427998292) (lf 2751782921) (lf 2751782921)) (node (lf 11953868501719538221060) (lf 135805658841168) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 7305793455477668479024) (lf 8121016361) (lf 8121016361))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 9371846796239801221150) (lf 97318524526737) (lf 97318524526737)) (node (lf 5302181903) (lf 846751502105542664) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 9445732873716808532038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 1112467182681440268) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 999876089399083020) (lf 15101239449) (lf 15101239449)) (lf 70926889361469)) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 98418102501424) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161129118) (lf 8781442897289941483546) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224555201))) (node (node (node (lf 900812294115631238) (lf 3342663) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15704998060) (lf 6641539521041959993372) (lf 15704998060) (lf 15704998060)) (node (lf 8486466157489772093634) (lf 130849266565171) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943843) (lf 8781641067768174051376) (lf 16040943843) (lf 16040943843))) (node (node (lf 116558702772370) (lf 107212853870620) (lf 116558702772370) (lf 116558702772370)) (node (lf 417811) (lf 9371909854331165917228) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 990866690986868744) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1071977664976093276) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 1035935128356700206) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325083) (lf 999897532962947084) (lf 12819325083) (lf 12819325083)) (node (lf 6241869851) (lf 693632415188598798) (lf 6241869851) (lf 6241869851)) (lf 1153060609606975676)) (node (node (lf 53330676293661) (lf 810733704497758236) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 103366106153020) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 999883785980477466) (lf 15101321437) (lf 15101321437)) (lf 3326217)))) (node (node (node (node (lf 548871) (lf 3326235) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 1026913083681701928) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744801) (lf 1071964470836232243) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852630117) (lf 8191201133424225517600) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3195229) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702695) (lf 7379535384781250838556) (lf 11879702695) (lf 11879702695)) (node (lf 110514207752328) (lf 8117206978352254140424) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144045712696983758) (lf 8117459212916736180292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1261025489527685128) (lf 900827138058944536) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515699) (lf 9371954905720602493000) (lf 1515699) (lf 1515699)) (node (lf 2007253) (lf 5903651734897633214476) (lf 2007253) (lf 2007253)) (lf 974935)) (node (node (lf 12684861581) (lf 963877535526600768) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 882803943590625306) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441811996) (lf 8191246159524894654478) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 1008908580776837178) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 120954265763920) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 990879886200242208) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 97316511015049) (lf 3309933) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 9371954881531346681884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053962173398220994) (lf 8117288043145546956808) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 893009) (lf 1153029265337188420) (lf 893009) (lf 893009))) (node (node (lf 101715631349897) (lf 878307491057238046) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 1112497968739041288) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 7305757406889440149516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599019)) (node (node (lf 105014166282395) (lf 1008922877850550356) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 1112511164489383968) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 6936696432321592819738) (lf 69825364418591) (lf 69825364418591)) (lf 8658034785))) (node (node (node (lf 9740205152083657170950) (lf 3440961) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121824393) (lf 1135030261064368224) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026932878649893058) (lf 140754065293392) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 827433) (lf 882802291236175920) (lf 827433) (lf 827433))) (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (node (lf 106114751766697) (lf 8486403086197690269736) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972615) (lf 7305793433487435923464) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 999920069864292432) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 878300894926897196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 806241099718197260) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 8191345237617185357836) (lf 16711950537) (lf 16711950537)) (lf 114852675792889672658288700)) (node (node (lf 8191210140627843104918) (lf 1117018065000661092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 999897535378866224) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051153) (lf 846761399589240858) (lf 53332690051153) (lf 53332690051153)) (lf 1157564759124213952))) (node (node (node (lf 122891) (lf 3342667) (lf 122891) (lf 122891)) (node (lf 59927477755949) (lf 9371657643955939688476) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466157489704943750) (lf 5239505895649074839560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 1153018270220910640) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 107214061830190) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 1152996279988125704) (lf 64327672045637) (lf 64327672045637)) (lf 7852564565)) (node (node (lf 10805813403) (lf 878307492533633076) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846135515) (lf 720654011073822734) (lf 16846135515) (lf 16846135515)) (lf 1153060609204125884)) (node (node (lf 87046201075363972919820312) (lf 1008892088102420508) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325151) (lf 1112510066856788028) (lf 17114325151) (lf 17114325151)) (node (lf 15101321377) (lf 8191345245313766752282) (lf 15101321377) (lf 15101321377)) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1008900884195442732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197728433) (lf 1153057307447263300) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789637) (lf 8191237162221244547104) (lf 15369789637) (lf 15369789637))) (node (node (lf 81605370723245044522893318) (lf 3342685) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 9298023790048298139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 876635) (lf 9445372551661757775880) (lf 876635) (lf 876635)) (node (lf 1144045712428351662) (lf 9445624786226239815748) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1261038684137005064) (lf 1116999920173121560) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 8191048000041778364428) (lf 16443416773) (lf 16443416773)) (lf 2023639)) (node (node (lf 8117414157133615939724) (lf 1116999922857476160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714816837451367415836) (lf 990890334647713818) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053717661) (lf 990869989521752078) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841377))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 1116998270368809024) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 135804584968272) (lf 811075) (lf 811075)) (node (lf 843877) (lf 8781650066171335786528) (lf 843877) (lf 843877))) (node (node (lf 97317584773261) (lf 3391859) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288719405) (lf 9372062967922403770396) (lf 3288719405) (lf 3288719405)) (node (lf 120960037978252) (lf 9445453616455050592264) (lf 120960037978252) (lf 120960037978252)) (node (lf 7315529777) (lf 108858899562566) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 1112510063367127048) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 882782500026875916) (lf 14430150809) (lf 14430150809)) (lf 17114816731)) (node (node (lf 105014166282383) (lf 1135023667417153620) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472861) (lf 135800424333344) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 720660610022637594) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002361))) (node (node (node (lf 92919001325703) (lf 3195205) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222793) (lf 1117019161089736806) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 120958292426844) (lf 56630687899719) (lf 56630687899719)) (node (lf 991305) (lf 891809490490933296) (lf 991305) (lf 991305))) (node (node (lf 12147957907) (lf 3441021) (lf 12147957907) (lf 12147957907)) (node (lf 7084346957107568115856) (lf 9150611973642008690728) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14966972559) (lf 8781532959386884407304) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 122053039210576) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 67624059232283) (lf 882803942651101196) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867253227720) (lf 8781650055176219508748) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224768221)) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 135801498075184) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 882790196608270362) (lf 53332689952801) (lf 53332689952801)) (lf 3252619))) (node (node (node (lf 1206988890263601156) (lf 3260753) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12685025453) (lf 8264898035527627112476) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 630578719991365640) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 891816087560699964) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 12685090997) (lf 9371846808334429126708) (lf 12685090997) (lf 12685090997)) (node (lf 1531287650685304900) (lf 9445723832432693313544) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712114405)) (node (node (lf 10537361549) (lf 1026927929504596020) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504365) (lf 693632411363393550) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070875) (lf 792711605111881742) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 106113677910173) (lf 774706006990356510) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 891820483057057843) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345474209) (lf 8781650062872800903194) (lf 141302345474209) (lf 141302345474209)) (lf 3211535)))) (node (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 15369347241) (lf 864790094165835828) (lf 15369347241) (lf 15369347241)) (node (lf 141300197695649) (lf 999907980940656710) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927779) (lf 8191246169420499304480) (lf 7449927779) (lf 7449927779))) (node (node (lf 927828394321764486) (lf 3318163) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131403519221903) (lf 9150485866255372320796) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 8117261021547782684680) (lf 1794253) (lf 1794253)) (node (lf 7449976881) (lf 1071964470836330564) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520954929289) (lf 878296495806578716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 9150621013826612281444) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 720652911562194956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018041)) (node (node (lf 52229017165851) (lf 1026930679290298440) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 1112519960179884058) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 990869990595592206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658083937))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 1008916277358231624) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 16576774224) (lf 1859779) (lf 1859779)) (node (lf 991335) (lf 9445804910420125663264) (lf 991335) (lf 991335))) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477613) (lf 9297933719155262193694) (lf 4362477613) (lf 4362477613)) (node (lf 7449747535) (lf 8117360100739585015816) (lf 7449747535) (lf 7449747535)) (node (lf 8657707057) (lf 8781641079862801956934) (lf 8657707057) (lf 8657707057))) (node (node (lf 85232590831888008332066826) (lf 864783491928686632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1071955126732570632) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 891789699281633292) (lf 14430052505) (lf 14430052505)) (lf 2072701)) (node (node (lf 122606218076311) (lf 1135024766928781398) (lf 122606218076311) (lf 122606218076311)) (node (lf 7084401006900703232156) (lf 891809487940640816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699514015) (lf 7305703371390492999706) (lf 140202699514015) (lf 140202699514015)) (lf 141304358969537))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115117) (lf 7379508360984463310872) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821732469624815622) (lf 1112519964609069148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1071953475720052784) (lf 1925227) (lf 1925227))) (node (node (lf 12147990681) (lf 3383707) (lf 12147990681) (lf 12147990681)) (node (lf 864788446778294416) (lf 8265006130714777223212) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839167571) (lf 8191246156226359771144) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 140746079174736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 878307492130979886) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 76973800554508) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253129368) (lf 9445804899425009385484) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719037)) (node (node (lf 53328528793625) (lf 1144052856904466556) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 882808893070671932) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313249) (lf 8117459189826991996954) (lf 70925010313249) (lf 70925010313249)) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 3490133) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992653) (lf 9297915703657241051164) (lf 12684992653) (lf 12684992653)) (node (lf 5436416069) (lf 8781280757807751200776) (lf 5436416069) (lf 5436416069)) (node (lf 8523735147) (lf 1071960072789819452) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642899) (lf 123158389719136) (lf 14429642899) (lf 14429642899)) (node (lf 1548469) (lf 9371846811632964010042) (lf 1548469) (lf 1548469)) (node (lf 1745107) (lf 1071931485487726600) (lf 1745107) (lf 1745107)) (lf 16980549845)) (node (node (lf 121506572230797) (lf 878307492936286266) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 98415820800014) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 7231970431693979353102) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887647)) (node (node (lf 88521223381137) (lf 900806796556959774) (lf 88521223381137) (lf 88521223381137)) (node (lf 96718788228421268288241696) (lf 107760126132292) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181475939) (lf 7305703374689027883040) (lf 7181475939) (lf 7181475939)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 1134993977180651550) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744829) (lf 999906881429028932) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 7231970441589584003104) (lf 1876069) (lf 1876069))) (node (node (lf 112161729937549) (lf 3490135) (lf 112161729937549) (lf 112161729937549)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 6936615357632695353352) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 1071960072790048828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 139651064135806) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 9298167925027583557696) (lf 466967) (lf 466967)) (node (lf 1810645) (lf 639588120148426764) (lf 1810645) (lf 1810645)) (lf 991351)) (node (node (lf 103914654638221) (lf 1144021520219095098) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 135799216373774) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839366271999406669852) (lf 8781532962685419290638) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106302))) (node (node (node (lf 1543626759) (lf 3424565) (lf 1543626759) (lf 1543626759)) (node (lf 15302295720) (lf 1135006071808557108) (lf 15302295720) (lf 15302295720)) (node (lf 9445602264933595480224) (lf 1153057307581481030) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 1071944679627030560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 88520417992845) (lf 3441003) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452239) (lf 9371909845535072895004) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 6493974564656153624584) (lf 1794243) (lf 1794243)) (node (lf 8657952817) (lf 999906876664299588) (lf 8657952817) (lf 8657952817))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 846775145363636232) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038151) (lf 792710505600253964) (lf 14967038151) (lf 14967038151)) (lf 8523833403)) (node (node (lf 52228882882575) (lf 1144024264971190339) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399599773) (lf 98417028759584) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 1152999578523238414) (lf 69825498701911) (lf 69825498701911)) (lf 8658067553))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 1135023663994601556) (lf 3288670217) (lf 3288670217)) (node (lf 11953940559313576148996) (lf 140746078945331) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 882802289357127728) (lf 6912811049) (lf 6912811049))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 9297996775047603634216) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 8117414143935113560072) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1071965570348187718) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 1116999921246863400) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 806229005090111500) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 76973062357004) (lf 16711852233) (lf 16711852233)) (lf 68727329366109)) (node (node (lf 122608365592719) (lf 1135030264486920288) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 96765009854512) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 7231970438291049119770) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956119745))) (node (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15704998062) (lf 7895918118056491204636) (lf 15704998062) (lf 15704998062)) (node (lf 7896134315035445444742) (lf 130853897093228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846282987) (lf 999895881548021808) (lf 16846282987) (lf 16846282987))) (node (node (lf 116560313385106) (lf 107212988088350) (lf 116560313385106) (lf 116560313385106)) (node (lf 1482931) (lf 9298167914032467279916) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 999873890375827464) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1153042459476721756) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384602653) (lf 1116999921649516590) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845856923) (lf 1112511163147206668) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 9445426598155821203470) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345000124)) (node (node (lf 53330676293657) (lf 837755302262030364) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 103362079621180) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 84669643751450) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 7084274890716363292816) (lf 1035920282936459304) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557171361) (lf 1071964475467087940) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 846764698124124192) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 3244381) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243183) (lf 8264979100320919928860) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 8190993954647226564616) (lf 745551) (lf 745551)) (node (lf 1144045712696983726) (lf 8191246189211708604484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261038684137005078) (lf 954870333587488792) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 6936669403027247153164) (lf 134705007206597) (lf 134705007206597)) (lf 2040055)) (node (node (lf 14832345229) (lf 1008913531800387648) (lf 14832345229) (lf 14832345229)) (node (lf 68723570745373) (lf 891811142845382682) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 891790798793261070) (lf 139103053766869) (lf 139103053766869)) (lf 2105473))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1026922979286351930) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 135804450734160) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 8781641058972081029152) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 97317584773263) (lf 3285391) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 8191075019440519381000) (lf 14832738501) (lf 14832738501)) (node (lf 892977) (lf 9445804930211334963268) (lf 892977) (lf 892977))) (node (node (lf 10805780617) (lf 900827138461597726) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 98415418146824) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 846753701128798220) (lf 15101255893) (lf 15101255893)) (lf 16980599003)) (node (node (lf 122606352326811) (lf 1026937276360065108) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 87968178397216) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 7231844337501482516506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658034753))) (node (node (node (lf 9740205152083657170948) (lf 3522881) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416589993) (lf 1035953268285292644) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276696404162) (lf 999920075568562268) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121000009) (lf 8781532981377116962864) (lf 8121000009) (lf 8121000009))) (node (node (lf 1728659) (lf 3375485) (lf 1728659) (lf 1728659)) (node (lf 97318390276241) (lf 9150485872852442087464) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040714439) (lf 882780299124572168) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 120953527566416) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 864785690951942188) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 1112485874379390988) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 990868891083964428) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672121417788)) (node (node (lf 8191210140627843104910) (lf 1135032463510175844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 96764271419440) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329693) (lf 882790194729222170) (lf 70925010329693) (lf 70925010329693)) (lf 1157564758855778496))) (node (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 6346436651858344083484) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 882808886426894396) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080579607) (lf 107214464483380) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 7379562419573154644020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262509879364) (lf 8191345235418162102280) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852564533)) (node (node (lf 88521223397517) (lf 900827139937992756) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026797) (lf 1112519959240359948) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853147) (lf 720654012952870926) (lf 14832853147) (lf 14832853147)) (lf 2089087)) (node (node (lf 10625756967207516225564) (lf 1026906486611935260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 103361341259827) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 990876587665358874) (lf 141302345490593) (lf 141302345490593)) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 1135001673762045996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728417) (lf 108863664291910) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443547845) (lf 882793495143153696) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3162463) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 7896107269240841109532) (lf 131403519221927) (lf 131403519221927)) (node (lf 12175328519692063621130) (lf 6936669400828223897608) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372022478413690945710) (lf 990899676335702084) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 1135014318682636312) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 9371981927318366765128) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 9445426597056309575692) (lf 1761367) (lf 1761367)) (lf 13872528070710259515448)) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 98416626335770) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053652125) (lf 78072573984782) (lf 139103053652125) (lf 139103053652125)) (lf 8658083961))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 11342766215) (lf 1135012668878323776) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 7248412723) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 9445732852826087604256) (lf 8121016421) (lf 8121016421))) (node (node (lf 97317584773257) (lf 3424627) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288719401) (lf 9372080982320913285148) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 7231916385199915925512) (lf 1695823) (lf 1695823)) (node (lf 1056849) (lf 1071965570347958342) (lf 1056849) (lf 1056849))) (node (node (lf 32437673631771) (lf 1026927928028200990) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 999897532694511624) (lf 3825541145) (lf 3825541145)) (node (lf 15101255881) (lf 9445615748240659480588) (lf 15101255881) (lf 15101255881)) (lf 17114816699)) (node (node (lf 122606352326799) (lf 1144030866671910996) (lf 122606352326799) (lf 122606352326799)) (node (lf 103915996946589) (lf 1153057305031344160) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699612319) (lf 8781370839695903424538) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002337))) (node (node (node (lf 110511187370119) (lf 3227973) (lf 110511187370119) (lf 110511187370119)) (node (lf 828759099802173576) (lf 1135043455203901560) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768226848834) (lf 120954265895004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 991273) (lf 990888681219424304) (lf 991273) (lf 991273))) (node (node (lf 12147990675) (lf 3506557) (lf 12147990675) (lf 12147990675)) (node (lf 797232803100295312) (lf 9150620980841263448104) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714383) (lf 9445615746041636225032) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 1071978764487606352) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 1026927928967725100) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091634) (lf 891811141905858572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008923978503880856) (lf 9445732841830971326476) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224768189)) (node (node (lf 18144022470681) (lf 1144040762276560998) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 1071955129416925232) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329633) (lf 8781532969282489057306) (lf 70925010329633) (lf 70925010329633)) (lf 3416479))) (node (node (node (lf 1206988891270258698) (lf 3342673) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686285) (lf 8412471988117571960860) (lf 11879686285) (lf 11879686285)) (node (lf 5436416071) (lf 8117197971152999383048) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 990895278289190972) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671562903) (lf 109964250185800) (lf 10671562903) (lf 10671562903)) (node (lf 12685090997) (lf 8265105214304626065460) (lf 12685090997) (lf 12685090997)) (node (lf 1531287651155091524) (lf 999873891315466248) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16712114389)) (node (node (lf 12684861595) (lf 1116999922052169780) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 806229005224329230) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698569883) (lf 8117360104038119899150) (lf 14698569883) (lf 14698569883)) (lf 141304358985967)) (node (node (lf 88521357598865) (lf 810734804009386014) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862567457) (lf 891820490371940420) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248821409) (lf 1071941381092376602) (lf 17248821409) (lf 17248821409)) (lf 3244303)))) (node (node (node (node (lf 4630618117) (lf 3522863) (lf 4630618117) (lf 4630618117)) (node (lf 15369412777) (lf 900818891184865332) (lf 15369412777) (lf 15369412777)) (node (lf 141300197630113) (lf 108863664521286) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024071) (lf 9445624766435030515744) (lf 6913024071) (lf 6913024071))) (node (node (lf 927837190414786694) (lf 3342687) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 9298059818845317169180) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 8191047997842755108872) (lf 1925325) (lf 1925325)) (node (lf 1056879) (lf 1153029265336959044) (lf 1056879) (lf 1056879))) (node (node (lf 10268893321) (lf 878307490923020316) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 806221308240166920) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 8117288045344570212364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1153058410315284664)) (node (node (lf 18144022421519) (lf 1035937878545055816) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 806241101060374560) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811278492) (lf 8781641049076476379150) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658083905))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 1026930675867746376) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 130849266335795) (lf 1613893) (lf 1613893)) (node (lf 843849) (lf 846773492338098224) (lf 843849) (lf 843849))) (node (node (lf 792721505079378060) (lf 3375481) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4362477609) (lf 9371720695450234617886) (lf 4362477609) (lf 4362477609)) (node (lf 5436465167) (lf 792708308456046600) (lf 5436465167) (lf 5436465167)) (node (lf 1007733) (lf 9445723866517553774662) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957989897477251082) (lf 878307491728326696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 1153019920025387016) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 8781541968785162420236) (lf 16711868569) (lf 16711868569)) (lf 68727732019293)) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 891811144321777712) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 792718202181648410) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483674284) (lf 8265006119719660945432) (lf 12483674284) (lf 12483674284)) (node (lf 98531217821735768159698950) (lf 1153057309057876060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 1153018270220681264) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295670937) (lf 3441023) (lf 14295670937) (lf 14295670937)) (node (lf 434227) (lf 9298023798844391161900) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 891787500258377736) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 1153052355081388112) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 900827139535339566) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528627387) (lf 135799081926668) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867118911640) (lf 6493947546356924235790) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224522429)) (node (node (lf 53330676293663) (lf 810731505474502680) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 882808889044140092) (lf 12953575583) (lf 12953575583)) (node (lf 70925010214945) (lf 891797395863027738) (lf 70925010214945) (lf 70925010214945)) (lf 3178761))) (node (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685025453) (lf 7084324429206577840156) (lf 12685025453) (lf 12685025453)) (node (lf 44535120437257) (lf 9445363544462503018504) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 1153024867290447932) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546503) (lf 125357412974692) (lf 10671546503) (lf 10671546503)) (node (lf 16443220149) (lf 8486511182484352008250) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1152996279988355080) (lf 14832804051) (lf 14832804051)) (lf 16980549813)) (node (node (lf 121508719730843) (lf 900827140340645946) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 135799216144398) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 846754800640425998) (lf 53332555767837) (lf 53332555767837)) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 954849992085504030) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288176160) (lf 135802840023108) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181492323) (lf 792721500716531744) (lf 7181492323) (lf 7181492323)) (lf 3408153))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 1144001176435408926) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 107764152893508) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806341) (lf 846764696245076000) (lf 6778806341) (lf 6778806341))) (node (node (lf 112161730035853) (lf 3539287) (lf 112161730035853) (lf 112161730035853)) (node (lf 61026184060943) (lf 8264952078723155656732) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 7305550239107557474312) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485287) (lf 1153024867290677308) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619768329) (lf 878294296514854936) (lf 18143619768329) (lf 18143619768329)) (node (lf 516119) (lf 9371900862525073948744) (lf 516119) (lf 516119)) (node (lf 16443416773) (lf 8781289767206029213708) (lf 16443416773) (lf 16443416773)) (lf 1040503)) (node (node (lf 121506840682637) (lf 900827140743299136) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 806241100657721370) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861148) (lf 9445615749340171108366) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099733975230))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (node (lf 15302295724) (lf 1144013271063314484) (lf 15302295724) (lf 15302295724)) (node (lf 9445602264933327044768) (lf 120952453726259) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 1153009474127659040) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 97316511015053) (lf 3178861) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 9150593952646429409308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 6936696422425988169736) (lf 1925315) (lf 1925315)) (node (lf 7449747505) (lf 8781650085962545086532) (lf 7449747505) (lf 7449747505))) (node (node (lf 1253513) (lf 878296495940796446) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 882803942382665736) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 8191147079233580695564) (lf 14967038103) (lf 14967038103)) (lf 8255266875)) (node (node (lf 88521357615255) (lf 1144024269602144328) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 135800424103968) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690001951) (lf 9445804900524521013262) (lf 53332690001951) (lf 53332690001951)) (lf 8658067521))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879653543) (lf 1026943870007279712) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910645915652) (lf 140749501890640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 991333) (lf 8117450194722365145136) (lf 991333) (lf 991333))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 97318524493969) (lf 8265042157312772997160) (lf 97318524493969) (lf 97318524493969)) (node (lf 6375989263) (lf 846751503984590856) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 1153030364848816198) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 806232303625043980) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 1071933684510752780) (lf 14295834777) (lf 14295834777)) (lf 68726792364093)) (node (node (lf 7010483411371519295630) (lf 1144037463741677664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 135801497845808) (lf 4362592315) (lf 4362592315)) (node (lf 9371950412022486253726) (lf 846761397710192666) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1157564759124410592))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 135805658841196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 8781650074967428808752) (lf 1958123) (lf 1958123))) (node (node (lf 116560313417874) (lf 107213659177000) (lf 116560313417874) (lf 116560313417874)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 74774039101448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 1071978764487721054) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 1144021519413788718) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 98415686811660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 6493974567954688507918) (lf 14967087323) (lf 14967087323)) (lf 1153060609606779068)) (node (node (lf 10625612834976808796184) (lf 864776900026302492) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 135802303152188) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212065) (lf 1071941381092147226) (lf 123710025212065) (lf 123710025212065)) (lf 3195149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8264866511433774596240) (lf 1116985076229275688) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197728441) (lf 1112519962998456388) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 882793493264105504) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105863866925062) (lf 3277149) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702671) (lf 9297996768450533867548) (lf 11879702671) (lf 11879702671)) (node (lf 876623) (lf 639585921125171208) (lf 876623) (lf 876623)) (node (lf 1076488969238724782) (lf 891820485607211076) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1261038683667218440) (lf 1008913529116033048) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515687) (lf 9150611991234194735176) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 693631313797922828) (lf 14832804037) (lf 14832804037)) (lf 2089207)) (node (node (lf 14832607389) (lf 1026927930309902400) (lf 14832607389) (lf 14832607389)) (node (lf 95507501207548606221221916) (lf 98416626106394) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053766813) (lf 8781541969884674048014) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841401))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 1135009370343440442) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 122057803939920) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 9445723845626832846880) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189365801) (lf 9150620974244193681436) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 720650714417987592) (lf 13758931085) (lf 13758931085)) (node (lf 8657936465) (lf 990900775847329862) (lf 8657936465) (lf 8657936465))) (node (node (lf 12416458905) (lf 954870333990141982) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 135798813491208) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 8117414146134136815628) (lf 14430150857) (lf 14430150857)) (lf 16980598971)) (node (node (lf 88521357582479) (lf 1035944475614822484) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 98417028988960) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186910) (lf 720660608143589402) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70926620958785))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653513) (lf 1117018061578109028) (lf 11879653513) (lf 11879653513)) (node (lf 1026937276964839618) (lf 1112511168515915868) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8120999977) (lf 891809488611885104) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 9371846801737359360040) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893165199) (lf 8191237149027105013768) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 1071977664975962192) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 878307491996762156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9150449853405299277976) (lf 846775145632071692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 9445723834631716569100) (lf 16711950489) (lf 16711950489)) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843072142) (lf 1144039662764933220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 98418102730800) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 8117450182627737239578) (lf 53332690051105) (lf 53332690051105)) (lf 1157563659344150720))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 6862945485923151052828) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120453701) (lf 6936606350433440595976) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 8117450201319434911804) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838675991) (lf 107214867136570) (lf 5838675991) (lf 5838675991)) (node (lf 1387172460663054386) (lf 8265006135112823734324) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1531274456545771588) (lf 990866692060708872) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 7852433461)) (node (node (lf 103914654638235) (lf 954870335466537012) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026781) (lf 1153019920293822476) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070931) (lf 9445453619753585475598) (lf 14967070931) (lf 14967070931)) (lf 70927023726687)) (node (node (lf 10625756967207516209176) (lf 1116978479159509020) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 103366106382396) (lf 35738222010401) (lf 35738222010401)) (node (lf 17248821469) (lf 9445723842328297963546) (lf 17248821469) (lf 17248821469)) (lf 3326221)))) (node (node (node (node (lf 13020315782) (lf 3326241) (lf 13020315782) (lf 13020315782)) (node (lf 8265006124671490523280) (lf 1144008873016803372) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 135802974240838) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370116) (lf 9445615759235775758368) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 96217938927759) (lf 3211615) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 8412616103305648078876) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695949) (lf 7305604282303086018568) (lf 1695949) (lf 1695949)) (node (lf 909421) (lf 999906875724660804) (lf 909421) (lf 909421))) (node (node (lf 10268893321) (lf 1144021517937393688) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 9372081006510169096264) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 6493974566855176880140) (lf 52232641470535) (lf 52232641470535)) (lf 17249018101)) (node (node (lf 18144022454287) (lf 963880284506996808) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 135800021680154) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344076) (lf 1071934784022380558) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808609))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 1144019868133081152) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 12013371472) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 1071944679627259936) (lf 6913040457) (lf 6913040457))) (node (node (lf 6493974569610265067656) (lf 3506547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477615) (lf 7895981169550786134046) (lf 4362477615) (lf 4362477615)) (node (lf 5436465223) (lf 7305703361494888349704) (lf 5436465223) (lf 5436465223)) (node (lf 1056817) (lf 1153030364848586822) (lf 1056817) (lf 1056817))) (node (node (lf 50029859676187) (lf 1116999920575774750) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 98415418376200) (lf 8120639529) (lf 8120639529)) (node (lf 16711950551) (lf 891789697402585100) (lf 16711950551) (lf 16711950551)) (lf 16846119099)) (node (node (lf 122608365609119) (lf 1008923977362178134) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 846775148047990832) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579599) (lf 9445453626350655242266) (lf 140202699579599) (lf 140202699579599)) (lf 141304359002305))) (node (node (node (lf 92919001391241) (lf 3260741) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550791341) (lf 6346382606463792283672) (lf 12550791341) (lf 12550791341)) (node (lf 98530627489893313900199942) (lf 135804450865244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 598057) (lf 999895880608383024) (lf 598057) (lf 598057))) (node (node (lf 14295474323) (lf 3539325) (lf 14295474323) (lf 14295474323)) (node (lf 864788446912544912) (lf 8264952087519248678956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 891787498379329544) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 1153043558988234832) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 1116999921515298860) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 76971183071244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867253227672) (lf 1071933684510982156) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105067049149)) (node (node (lf 53328528793629) (lf 1135043458626453624) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 1153019922709741616) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 9445615755937240875034) (lf 70925010313297) (lf 70925010313297)) (lf 3514795))) (node (node (node (lf 9887652997285959254020) (lf 3375445) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1548461) (lf 8486258964412544385052) (lf 1548461) (lf 1548461)) (node (lf 44535120453641) (lf 8190984947447971807240) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590572) (lf 999902477678149692) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893319) (lf 116561319952468) (lf 10268893319) (lf 10268893319)) (node (lf 1515701) (lf 9298167918430513791028) (lf 1515701) (lf 1515701)) (node (lf 14832804051) (lf 8781650052977196253192) (lf 14832804051) (lf 14832804051)) (lf 16712114357)) (node (node (lf 14832345243) (lf 1135014320561684532) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860085) (lf 806241099852414990) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846119067) (lf 8191147080333092323342) (lf 16846119067) (lf 16846119067)) (lf 141304358985951)) (node (node (lf 106113677910169) (lf 837756401773658142) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 1112497972765573188) (lf 70922862469153) (lf 70922862469153)) (node (lf 1153045214564941984) (lf 1153006175593005082) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260687)))) (node (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 15369412781) (lf 954862086713409588) (lf 15369412781) (lf 15369412781)) (node (lf 7121298999747529801888) (lf 135802974470214) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927751) (lf 990879885126402080) (lf 7449927751) (lf 7449927751))) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040452263) (lf 9371846795140289593372) (lf 16040452263) (lf 16040452263)) (node (lf 1695939) (lf 693629116653715464) (lf 1695939) (lf 1695939)) (node (lf 909393) (lf 990899677409542212) (lf 909393) (lf 909393))) (node (node (lf 10805780617) (lf 900827138327379996) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 806229004821676040) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 720652913441243148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315)) (node (node (lf 34636831121423) (lf 1117002671837872200) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 1112492472791433248) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 9445723835731228196878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658067577))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 1135017066924834888) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042054213) (lf 130853897093200) (lf 55531042054213) (lf 55531042054213)) (node (lf 843817) (lf 8191201142220318539824) (lf 843817) (lf 843817))) (node (node (lf 792721505079378056) (lf 3408249) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11215908654132681343016) (lf 7379508364282998194206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 7231970428395444469768) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 999907976175927366) (lf 958547) (lf 958547))) (node (node (lf 85232590957988797898440714) (lf 900827139132686376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 1153057303420731400) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 9445624755439914237964) (lf 15101239497) (lf 15101239497)) (lf 70926889492573)) (node (node (lf 122606218076303) (lf 1026943873429831776) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 891809491229130800) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 8117360110635189665818) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751841))) (node (node (node (lf 756688309946753158) (lf 3211591) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15704899756) (lf 9371846792941266337816) (lf 15704899756) (lf 15704899756)) (node (lf 127008023060679) (lf 122057804054622) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255283307) (lf 8191345257408394657840) (lf 8255283307) (lf 8255283307))) (node (node (lf 14295670941) (lf 3539327) (lf 14295670941) (lf 14295670941)) (node (lf 483379) (lf 9371846803936382615596) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 8781541966586139164680) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 999920070803832924) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 954870335063883822) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107355) (lf 990890333708189708) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 7231817309306648477710) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 35736342732825) (lf 1134990678645768216) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 891816092325429308) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695200) (lf 9445624763136495632410) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 7379472334386467536924) (lf 11879686285) (lf 11879686285)) (node (lf 4899512329) (lf 5682236760618164142088) (lf 4899512329) (lf 4899512329)) (node (lf 8523735143) (lf 990895279363031100) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429708439) (lf 126456924602470) (lf 14429708439) (lf 14429708439)) (node (lf 16443220149) (lf 9298167921729048674362) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 6493893502061884063756) (lf 14295916741) (lf 14295916741)) (lf 16443547861)) (node (node (lf 10805813389) (lf 1008913531397734458) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977645) (lf 1112510063769780238) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 882783597659455502) (lf 68725987057693) (lf 68725987057693)) (lf 141304358756543)) (node (node (lf 106113677893777) (lf 963857191340261406) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268019740704) (lf 990899676335603763) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 8117360113933724549152) (lf 15504023779) (lf 15504023779)) (lf 3424537))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 155655) (lf 155655)) (node (lf 123708011454617) (lf 900812294115098664) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 135802840252484) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520133) (lf 8117414157129253093408) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1171471) (lf 3178845) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 9297969746852769595420) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 639585919246123016) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 891820483728162884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31338296188937) (lf 878307490654584856) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123072213014) (lf 9371909869724328706120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1745093) (lf 9445372553860781031436) (lf 1745093) (lf 1745093)) (lf 974951)) (node (node (lf 121508719763613) (lf 954870336271843392) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 846775146571595802) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788973043740) (lf 891790796914212878) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881518900173848766))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 125356406571176) (lf 864793392700719162) (lf 125356406571176) (lf 125356406571176)) (node (lf 9445602263833815416992) (lf 120958292295760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846534) (lf 8191345248612301635616) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 88520417992841) (lf 3195245) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458745999) (lf 9298167905236374257692) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 720650712538939400) (lf 1925339) (lf 1925339)) (node (lf 1056877) (lf 1071964470836559940) (lf 1056877) (lf 1056877))) (node (node (lf 1515673) (lf 878300893987373086) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 891811141637423112) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 792710507479302156) (lf 14430036119) (lf 14430036119)) (lf 17114833147)) (node (node (lf 88521357615247) (lf 963886881576763476) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 1112510064977739808) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 6493974574551758274586) (lf 69825498701855) (lf 69825498701855)) (lf 70926889394241))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342766217) (lf 1117015862554853472) (lf 11342766217) (lf 11342766217)) (node (lf 954875284611965122) (lf 140746079264848) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 827465) (lf 8191237171017337569328) (lf 827465) (lf 827465))) (node (node (lf 1237139) (lf 3187075) (lf 1237139) (lf 1237139)) (node (lf 106114751783057) (lf 8412616109902717845544) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731087) (lf 8781496930589865377800) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 9445804931310846591046) (lf 2007267) (lf 2007267))) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 1112477078286237708) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 1152998479011381260) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419772)) (node (node (lf 8191075032088930599054) (lf 1035953271707844708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 990890336124108848) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 8117414153830718210074) (lf 1843297) (lf 1843297)) (lf 1157564759124410560))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 9297870667660967264284) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 140749501890668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925347) (lf 1071953475720282160) (lf 1925347) (lf 1925347))) (node (node (lf 116560313417880) (lf 107213927612460) (lf 116560313417880) (lf 116560313417880)) (node (lf 1466515) (lf 9371846805035894243374) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1071931485487497224) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1153052355081388140) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020239958042) (lf 878304193998700596) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548349) (lf 135799082156044) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 6936696425724523053070) (lf 14832853203) (lf 14832853203)) (lf 1139548161054572732)) (node (node (lf 10625756950164884652056) (lf 900805697045331996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 990895284127760444) (lf 17114325167) (lf 17114325167)) (node (lf 17248821471) (lf 1153006175592775706) (lf 17248821471) (lf 17248821471)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 864785696119324716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 1153029268759904324) (lf 106115557105825) (lf 106115557105825)) (node (lf 64328745918533) (lf 8117450185926272122912) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9961593105864873598986) (lf 3293533) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040468655) (lf 8265006121918684200988) (lf 16040468655) (lf 16040468655)) (node (lf 647179) (lf 8781289765007005958152) (lf 647179) (lf 647179)) (node (lf 1144045712696787118) (lf 8781541999571487998020) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10330428900450345598984) (lf 1026927927625547800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 9371972920119112007752) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 8117261023746805940236) (lf 16443482325) (lf 16443482325)) (lf 2023655)) (node (node (lf 121508719730829) (lf 1035935129564659776) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 135800021450778) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218653) (lf 9445624756539425865742) (lf 139103322218653) (lf 139103322218653)) (lf 8658083965))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 1008911879311720512) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 122053777408080) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 999887085454999584) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97316510998665) (lf 3359091) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 9298275991627431346204) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 8781370829800298774536) (lf 14832738445) (lf 14832738445)) (node (lf 8657936433) (lf 999907975236288582) (lf 8657936433) (lf 8657936433))) (node (node (lf 12416393353) (lf 963877533244899358) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 990890333439754248) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 882782498147827724) (lf 16711868629) (lf 16711868629)) (lf 17114816747)) (node (node (lf 122606352326807) (lf 1117009268907638868) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 87968917061664) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 8117288053041151606810) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8657838145))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524425) (lf 1135032460087623780) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 120953527566387) (lf 1630279) (lf 1630279)) (node (lf 6778593321) (lf 8117459201921619902512) (lf 6778593321) (lf 6778593321))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 106114751733905) (lf 8486529186987256873000) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 882780301003620360) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1153042459476590672) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621714) (lf 900827139401121836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 1112492471449255948) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 999876090338721804) (lf 16711753881) (lf 16711753881)) (lf 114852675792886373586534460)) (node (node (lf 8191210140077751713934) (lf 1117019164512288870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 96765010083888) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329681) (lf 8191237158922709663770) (lf 70925010329681) (lf 70925010329681)) (lf 3162371))) (node (node (node (lf 1206980094170578948) (lf 3244369) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1450157) (lf 7379454319987958022172) (lf 1450157) (lf 1450157)) (node (lf 4899528773) (lf 7305541231908302716936) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 891816085681651772) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838725143) (lf 105562780491840) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460931489842) (lf 9298023803242437673012) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1531287651155091538) (lf 8781641045777941495816) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980582645)) (node (node (lf 121506840682651) (lf 1008913530995081268) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311931) (lf 1153057303689166860) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846151899) (lf 7305703364793423233038) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 88521357631633) (lf 1134992877669023772) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 103362079850556) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101304993) (lf 999883786920116250) (lf 15101304993) (lf 15101304993)) (lf 3162383)))) (node (node (node (node (lf 872488965) (lf 3440943) (lf 872488965) (lf 872488965)) (node (lf 12148121769) (lf 837768496401563700) (lf 12148121769) (lf 12148121769)) (node (lf 141300197695665) (lf 990900781685899334) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 891800692518862880) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908614) (lf 3277151) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458762415) (lf 8486403079600620503068) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679555) (lf 693629114774667272) (lf 1679555) (lf 1679555)) (node (lf 7449976913) (lf 107759387934788) (lf 7449976913) (lf 7449976913))) (node (node (lf 1253527) (lf 878294296783290396) (lf 1253527) (lf 1253527)) (node (lf 1564839) (lf 9298194964217533874272) (lf 1564839) (lf 1564839)) (node (lf 52232641372183) (lf 6936696424625011425292) (lf 52232641372183) (lf 52232641372183)) (lf 16712114361)) (node (node (lf 34636831121435) (lf 1008916280780783688) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557187757) (lf 1071955127940530202) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265136760400524181660) (lf 1152999578523009038) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023808577))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 954873081829687368) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 7986839632) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 1153009474127888416) (lf 6913040425) (lf 6913040425))) (node (node (lf 720655664502898824) (lf 3539315) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288703017) (lf 8264916051025648255006) (lf 3288703017) (lf 3288703017)) (node (lf 6376005711) (lf 792708306576998408) (lf 6376005711) (lf 6376005711)) (node (lf 663601) (lf 990900776921169990) (lf 663601) (lf 663601))) (node (node (lf 85231410240267290920763402) (lf 1144021518340046878) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 135798813720584) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 8191246158425383026700) (lf 16711868617) (lf 16711868617)) (lf 9372081034554964132026)) (node (node (lf 87421577519247) (lf 1035945575126450262) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 882803945067020336) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 7231916395095520575514) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969569))) (node (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016813) (lf 8264852997332330070040) (lf 15772016813) (lf 15772016813)) (node (lf 98531217785703672605851654) (lf 1071977669606621276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120770601) (lf 96764271657008) (lf 8120770601) (lf 8120770601))) (node (node (lf 14295670931) (lf 3359103) (lf 14295670931) (lf 14295670931)) (node (lf 864788446912512144) (lf 8264979109117012951084) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1513262256791076936) (lf 8117459179931387346952) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859763) (lf 130849266565200) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 1135014320024813612) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819341499) (lf 98415686582284) (lf 12819341499) (lf 12819341499)) (node (lf 1117010369560772760) (lf 1152998479011610636) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719069)) (node (node (lf 35736342749209) (lf 1144050657881211000) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 882808885621522483) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 891797393983979546) (lf 53332555735073) (lf 53332555735073)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417357) (lf 9150341751067296202780) (lf 1417357) (lf 1417357)) (node (lf 4899528713) (lf 630578721870413832) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 103361341423676) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 117660831580246) (lf 10671546515) (lf 10671546515)) (node (lf 16443187381) (lf 8265006138411358617658) (lf 16443187381) (lf 16443187381)) (node (lf 14295916741) (lf 9445732839631948070920) (lf 14295916741) (lf 14295916741)) (lf 16980549861)) (node (node (lf 103914386186381) (lf 1144021519816441908) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 1112492471583473678) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 792711606990929934) (lf 1810525) (lf 1810525)) (lf 141304358985919)) (node (node (lf 106113677910161) (lf 864777999537930270) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241712) (lf 107764152664132) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913040483) (lf 7231916398394055458848) (lf 6913040483) (lf 6913040483)) (lf 3326223)))) (node (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 12081004712) (lf 1008905282241953844) (lf 12081004712) (lf 12081004712)) (node (lf 9445602264933595545776) (lf 1071965574978715718) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 999887084515360800) (lf 7449927719) (lf 7449927719))) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226767) (lf 9150539909450900865052) (lf 12819226767) (lf 12819226767)) (node (lf 1794255) (lf 8781343808202534502408) (lf 1794255) (lf 1794255)) (node (lf 909361) (lf 8781641078763290329156) (lf 909361) (lf 909361))) (node (node (lf 12416458905) (lf 1026927927893983260) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 806232303356608520) (lf 2023591) (lf 2023591)) (node (lf 14967038163) (lf 9445453618654073847820) (lf 14967038163) (lf 14967038163)) (lf 8389615723)) (node (node (lf 52229017165839) (lf 1135017070347386952) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665309) (lf 882803943993278496) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 999877189850349582) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590881))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1144024266179592264) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 130849870561360) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016393) (lf 846773494217146416) (lf 8121016393) (lf 8121016393))) (node (node (lf 792721505079361672) (lf 3424633) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 8265006123018195828766) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 7305757404690416893960) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 8781650087062056714310) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 1026927928699289640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 806222408020246540) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 990868890010124300) (lf 16711950549) (lf 16711950549)) (lf 70926889492541)) (node (node (lf 122608365592731) (lf 1035951072684589152) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 96762392371248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194654) (lf 792718204060696602) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751809))) (node (node (node (lf 900803498022609030) (lf 3227975) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128655344124076) (lf 6346391615862070296604) (lf 128655344124076) (lf 128655344124076)) (node (lf 127007083520135) (lf 135804585082974) (lf 127007083520135) (lf 127007083520135)) (node (lf 13355992209000642732130) (lf 990888682293264432) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 98966516727954) (lf 107212585435160) (lf 98966516727954) (lf 98966516727954)) (node (lf 417827) (lf 8265105209906579554348) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 9445624753240890982408) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 9445732885811436437596) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 1026927929101942830) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1112510063635562508) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376104027) (lf 693632413309550606) (lf 6376104027) (lf 6376104027)) (lf 1153060609606975708)) (node (node (lf 53328528777241) (lf 711654512695427100) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 103359462211635) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976450596896) (lf 990876586591518746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913))) (node (node (node (lf 94568470151309) (lf 3408215) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915728511117) (lf 8264916049926136627228) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416009) (lf 5903597689503081414664) (lf 5436416009) (lf 5436416009)) (node (lf 7449927727) (lf 999902478617788476) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642887) (lf 136352529252472) (lf 14429642887) (lf 14429642887)) (node (lf 2007221) (lf 9371846814931498893376) (lf 2007221) (lf 2007221)) (node (lf 14832804037) (lf 639588118269378572) (lf 14832804037) (lf 14832804037)) (lf 16443547829)) (node (node (lf 12684894365) (lf 1026927929907249210) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977629) (lf 98415821029390) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 8117450176030667472910) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824415)) (node (node (lf 123705863938193) (lf 1008893187614048286) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228420168508112928) (lf 990899682174271556) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15772459235) (lf 8191147090228696973344) (lf 15772459235) (lf 15772459235)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p35411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426e0b880c901c942668028ddea12f01dc56d509585464062849c1551a194246132901490770e3c09d8f05107541b6257873920d9423e1b29034a11b165c27d90810db1422e219850d0899422600d860b0fa1421e816886c889706f4802404b8866112a024c04b00020122842c01f2049420e3f4881303d922064608880a10310e433384a8a0ff19a483ec6670db141ee2579079831640c283bc5e3095e159483650758056028404d5073854640aa838c779203920564218814a0df198c33086d8a0db062c2cd506b83663f8a834c3ef03d5419e090820ca0cb0ce420e5063847e088a830c2f50645417e4578eb309863aba457c4b9096e3afa43bc8af10ed3dee2b290171ef6170282ec56f0cc612a279dc4af1e75416e00984a8a0b3040c07050578ae2052a7f1c5eb1fc541561a7825ea0a71e042e050518d8e1b443b3504f8ef21a3a826c6ef0ecd3d0e2558f42a09710e436c50498cca411e13b825ca08b0d3c131483d919220f2821c343083941062e58584a07f0bd4071503d85d2407a81dc571029d40e6455883e8fdb210c3f6503781c2040c02250358546401a452c48f0916054c452503382a240c613b8084a05f140c07348139156204a816c8c9111140261519008a057199434750298a06165a805c2a32015409e151809ca04b090c02350238cca12a2810c32305ea407e13b821ea03b179c2e0501b8aca170280cc09d013e00ac05f50178aca1de42f185c0a02b0a8c809c66504b9404601580a10131403e0648764a01b00ac0538098a0170e3c804c34f200f19941315005819215c40a45003802e01c2800c7110e1a17127ffc499092a3ff6388870d0b753fee24b8495090a3cd27fcc3130dae18a27fbc12f049e018a401c06f0fc61f9446388c910061f7409c8007008d3fd60558ff38532026a7f8c5010e2e15527f7c41504253fb600b80469fd703841d480e29fd30be407148079156201a7f3c503031a16627f2c5230b753f8e3bc85c08ea71d4c3ac86d89fc300c424184649fbf1c642ac4fa584ea0882454c28f04b9229645288a9118e226440187eb1f493f7628380e09fb703240704fd98242141c0bf80e09faf102420c83229fab125c7e9c2e700293f46150868e9f9f06b477c4fcd8546027a7e5c2a301353f2638c8554903b226440e4fc78ef21f127e2c231013d3e7600d8f9c9f4312ac7d041ad835a06c41914fc3913222a22e1c4ad010916fe2e1849f0b7d3d6e38683e31eb51e1638687849f83121c2254fbf8692094a3f7c7ef118e1f6a7decd1502b637f27ddc30f0616073a434c86909253ee6428886c9f6f006c7dac07109ae3ece3f6884310e53ec61ee841e8fbf22e43ef48a79192229a7aecf5d05d53ebe0b08dbc86ab0b7409983549f5b0b741aa4fab861e0c2c0e248d9908a235e46c88d68e371c2c1a4871a9f53158c0d081389f4f3e6c0384fa580de000c09c4fa38fe2214646488509f4313fc2234f9f9e0a1f8a7cec06f08823e6e3f6884310b13e6642f88b90fe5043e01f810e9097212c42688d49f2f049402f48239182208a41ac8d910693e5619d82529f2708d43154f9181de136428d4f659eca0baa7c7c70b0e351a8e35c86af0d463b5a7c6c12b00bd3d5e3858f569f17148c2de4f898256083a7c3c4f50db13e1609080de9f071c2c1a48f569f030f9c346487d824a038a41bc0db0b2d209e41b887c8faf1f5c41342eb85b60baa7bfc8cf10ed3d7e3878f5e906f236445d47d38fa620dc1a948bf9092230445f4f7d821e230e3ea88c29ef71c9c3b04f79904222f27bbc3e90389072e28180e4838f071c18c81ca9eeb079c7b9c7e51ee323244074f6f8fae212a7b6c5fd0c293dae7ac810e8ffb23043fe4f698e161bc47af830d0e353d9e38586f5067e1c6a7b2cf61021522be46787fa8fb31f6445786c09ec73d1c3fc4f6190421fea7afc5fd0c553d764238821919e20827adc7330f093c4e19382db04823c4c17648298fb220a41834f1182160c1c78887f89e2f3c5c77f4f598ffa23044244f578dde1c6a7aac6d506453d4e39386d89ea304ac0314f4f88da2c9a3ffc10106451f563ea87fe9e9b0b9438687330db13d2e09280629e930f34390835385ba0d4a7a3c8d910f93d1639387828ed317bc090818104291d962b58148884f1da436287648847109c18584229e8706047a0c50d0b2d3cfe0d58f3d8192052279dc18501013ce637e8614868f0d1c1294f3782fa020220bc417080e0c8a79ac52308c5214e45c88528a3b1c2428e4f33895e062c0404465886a1192798c4ad010522b613e8082903322b440c4f2f847217f43144f2d8132026c030805f01fa0f941a38efc9e3b11dc78e4f2b8856182c00c84428fa301c43f387d110a6110a794c7e91e4f22ac4464f25823a037a791c28501193c862b884a89e3f1d1433a407180ce01c278ec021008d0236034808c9e370a3404d4f198a323c5e360887f1e2b233c458485b918e216a789c307103e3c4646c88289e1f09340304f0d804e0232785c7e31e13231c3f74f0782320c8a782c8c710053c0e40288c90fe13c0645488990fd5227644f889c9dff136428c4efd8e1e08d41914efb87c61ccc1b24ef989a6027a77bc4ad08913bd61e481db07f93bce38686871de308e43174eef8c6219245694eed846a18a2775c03908d13ba6192836907ed) (ReplayFast.packedGroup 6 0x1166216845888af10b422b413980d604e2047c069011d0bbe16d82ee85db0b6c176408980d20222048c0690121022e034808a88ab10b422a48b1878a3ba2037c06700dd01ce033807280eb019c03a48af82d24302431c8631a2d228e2699072913f00c47fd4863896a22ba426c4cf202d20e642688389037213440d4801909a2002421c8c110c51f3e46087ce9013210c40447f790861fda418c8c91061220e44f888290f3227c43c480b913e202a44cc8cf1161224e46788cc90832264420485f9172217a417c8c7105d0036463800c90cf231c44946c1916e1b02432c8b50d81218e45986c08cbf228c32f449390ce124a418c865092520be4318492860f20c4183482d905e0c1a3e7c82d060d00363e7800c9e1b13040348f0c9f8310cc7e04f938e1e3e4a7a2c70d1e893cbe3878f2e9e5711f47954469886a11a2230c43508c13bae21a8eea8f131c343c447838e1a1e0a272c43709c9111e21984468f0f1c343c3462b8e1e18aa778c70f1de118be387862e8c4f1c3c3134eed8e1e3bb2314c70f0c5118b6387862c88cf10d42334463886a118a300c4390c011136219844c8a531c44294450b8866142a7fcc4d3211d1b3e3678ff89def10cc77b4f1b81560a340d3809d09420972455c0ab006e133478d48979156225a889c26f04b94446018811d221f121402f510d8646047c885c2f501bd442642887dca20f09bc110450b8956142c309844ca20b17bc7a05103899612a26e3c5691b8d440611f90ff8c0608827d0c43509023e8287ec0b3006243ee08e90f9849a017287bc47d1cd53d062558f40a1eb13247c550f3892a127c2cb50f185220c8a877c4ab211543b6137828d04b60974250866906ca0272875c4d321d30a643464ff389a63fca873c12b04294396255843309fe121c22350d3823a434a871c41521b543863968260a1bf01a43ee87f1008a022c08181930419436e01690daa1bb093411050cf8166433a79dc0ad1e75436e0178322a1a7434c07050d981623cea86bc4871981205e183882d1182205c14350d5899e15942f285bca1a7003c02e50cf8256093403247e190861f82866c16f0ec94266141825ca12f1ca484ac6f70ec1424e2198fa091531994454506b8e8a161278ac0211fd939c61f587ca891f123c7388e77096639bc25f8e790d5e39ec25e906b1ce920ae18386c11e2a20aa738c4b50d6239c2847c035054a026a846c6f70ecd41de20e906d86720d0c06f505f836e0c8a77dc17101bd371e2b386d895b73bec839448f891e2b6c6e384bd204f1aac7684dc795b61aac7584d17a0be12f425f8ed295b712d425b86b11d79123e56d90d3091e345c25984b5097e41cc8464d17896a12fc84684b30efe409c0de8365206920fe40681ea9077371c68b48339066057c84948339a3205646d647e5860e2134419448f891e1f9441d81b301462b6c86984b5097e41dc84c908d211e42448369035069e0e3c41f88ab0fd201cc86c506d896a0fc4805c6ab1db12b6e259900b15b641ac6e3504d8f9241343e54adb89662b6a805c4b3096a2b6e8358d1690771f9415584b31076434c25a84bf201642341f7909120ee423c0b18423084e2b6c83680771521423e3a087451db141de76586af1d9d41b684a81bd206a430c839483b896620ec835c77920e520164648804a03b09dc80a4e079c0e05740b18dac9c0f38740aa8dde9077381c41d4f7b8cce098a7b8c1ed11133dc4444483b8966345c3bc883b203a12cc04a902a907712cc25382a30d1d1f963f290d3096a1aac35a8ed88fcb12cc2b287e520d643323f2c7e520ee0aac21190d3096a402c2f084b5097e423484883ef0aca12cc83687391ef6064c0de883b02aa378c3578de69077424484786af1076378a847c83b1bcd3dee257856520a617047bd877f0d921be42cb8179211d41b6257906d212d42363518edaa0ef12cc86787e51a2e12d425f8c41187a178c2578565096641dc3ab8751031642323f2d0d5096a435c80587e502be43666a186af1a8d402e71086af1c491f9686b90cd21aa12d484884b3091e1aac7108d431db20fbc03987eb0fca22644648841101e43643d1900aa1b30aac83481932129435e86684b3219d435686684b321a6433e33290cea1a7434475886b91d89434635786b11d69433e3bc9017012a1a3a866cd171c0f12d46e3c4bf1a5b1aac76b4d179a2e3ac425c8ec29a2f1a643588eb29a17371c68b8d0b02ae34b26e3ce0702a605846e34e079c0e056c6d450cb8fba432646487e4a18f1f9446487dd218911262198448a18b005c84e50c385ca3bea446c88d115621526a4c00f013134468618d4902ba3442861c15902ca37a2860c1a7201d200e00b8802a17f0a7c1914daf80560172687c77b054e1a3a1b2c2e507c20d92684cd0902be05540b18d0e9a370a8c77c4d099a3605940ae8d089a37346c0ac8daea17b15bc29b85baa1771d1451950b98da2198c3158692a12f425c2cd50b78bb2161285ac2e506c942ce39f87451b3942c633486d8a00b056c8028dc4a15f0d3c33290a4a15b0a0c80350ab823a0832833c17d20cd42a613b8f30a14f0a0c82450a584ee098284cc151213234fc0ae90051a1942660a8815902ca4262851c2f5043d42860b28ecaa13f137436c50298bc240a284ec2431e3922c645886c090774024247848b1075)) (q (ReplayFast.packedGroup 6 0x1469589390162462e71d86ab1ced4626241803100bd461e3bc85baa30b1cd41b251838646460607b917f81f600528bec4ad206124e600289391a5545ee784808aa2f3201c3fa808aa2ef1fc48bac8511e5545ce007805ea2e302b479b515d84e622a2790c4cf1e41456e141808ca29b121c2235145806200528a0c52308c144de0c284af206144c62359092a157442422150058256019249cc9391e613ea644385829f3b02c456d4f8ba1b60172798c27700fd3cb6139807e9dd312b40404adb84e63cc24a5c17d00fd24e6002817d1a55206e20d8210885f007c79140059cee2b6c7398005096610bc40d8e79127235ec0d98e75097a39bc01b8ff5225124e640d8e7922a6123424584c1098a39bc73a81ab1b8a056c03989392251206e26184c71cea06cc6bd442f800a12cc56d8e731cee206c73c9153085e252c6bd900d2261252e262807322ba39d2217ce77000a206c73c8adb1ce6252c2178d7a9297206c73c848d091613042628e6f1cea1aac71d915d12731fa479387e70fbe1fac7e19153228a19d42c384e71272180c3058e6b0906012a49cccc1002e23be00f843090371a642638e3b1dd235ea002ce7715b639cc8559153103600145f08be5200601cc660815b1b8a06a40d29129023a41cc059805d21b6105414782d6903742ac002819315b639cc3f1915b1af606cc0d38e751b8a157c89b40059cee42ac002842fa24644a2002ce771f3a00148018cc1023a01cc0a886ab1c763ea4059841b041500166bd90ab1cee2b6c7398be117ca1f8c3f48f091e4e001424886590cd6206c0a8815b200a371473a8f3d0192128c0a38361085e330408e80e109ce16042e385cb041e453473d481b8cd619642488585085e330440d8e75099e196435386ab1cf638ec3bc828f0d1d206e2e385cb1cf604ac894873b883602cc109442fa23e0a0c35591131c7500163f387df0fd63f0c3f190ab1cee2b6c7398f9d00ce3cb48a08e6f1f1620bc2158005001239ac21786750a0e180c0258483198210c63238649008d10be73b80670fc62b6c73990ab1e5a45047378f8b105e10ac7358431085e3302218c03109061aac71d80b31e1d10be73b80670fc62b6c73990ab1e5a35ec8a08e6f1f1620bc7848f9d007e447c89783d322522f8c5ef842f08621cec3a186c11ede206c39e8e7b0cee0744155841b07f623bc4a582cb127208ac1434f8b8aba157c73a85e91f1545060338e7715b639cc85587e3085a20bc8a08fa8a2df05a479e516d8bd216f2796c4cf09963cb28b5c28b064544de56d8e7302b639dc0338f05226e04ec32d834f206a39e28b4c3612219459e34985bf22cb185c22dc51308b5458e26884cd1e5b39d4737855f1e594586146809ca2bf157c434515d82a240128a2c73d228a17ac73d515b83262b6c73987e31e123c14047808b050600740138e6f200e10d41a791571b8a056c8acc5610275455e0648014a2ab14f410a48dd88360b5a41cc83911b9454e13591271c7545462488584a29f05a47ed514d8832452e86d8014a293184430986d8a28f15c445c51458e721cf473d841b22871de43e44119823241ca8a0c55d0abe22e473a513f8c0644f61269106a26f3c142b09137027144ee3e788daa2733c142b0813d226f002c41751358c3a115a88acf3d1b89426684c8f0ca1c710148714fcd99823d0e00b806e95b739dc8948fcd15b612cc7a18d7b036639d426184bd1cf239bc01b8ff49e872b6c26384c51cf239d489385e50aca3d0c735801b222a01c2899c11d00b9445656d84c51cea15942f28e771e8639ac0c087e710a644547f1cf2b19813f3656d84b31cee3f8c71d86af0d3239ec73c884d1cea131425e8d7b1cde00dc7e64fe395b639dc7748d7b098e13147f18e78a263400c6604adb8bde39dc8948adb030239dc85591272006445466050ab9f2239da56dd0ab030239dc5f087e31e121a5473c91311af6134c0d38adb206944c60c9912f2252445688a90e78166439a897ccc12243007c04550ab830239dc85591210be23ea2896c26b200544ae14c809ca2434484894c6ab1c75448634a8e79224e400c8908cc0a24f0994454411f8226047c19150ab8bde42aa892c4cb08c542ae73b86ab1cee38ec7c890ab1af6448e055829909a60272890c0b30422445620d8fa8a15739dc0c091151f2238ec3f19121016642aa890cf091982007c04581a11fc5447e00f808ca23b133401b8fcaa237212c3a45119899a00dc04f51178a1a12ac7a1850b089a159c2b486110db144568078dc4a1830a1478650b9834222cc847c007011542267958e6aa0e709241288322a0a7009c80bc4550c76116a7fdc4cd006e02627f1ce75109a3ea63538e7a9f3b09941358e3b11523e4634a8e789e6b007c3f18f0901193cb6216882e9a2f132468b4f1b80623bfe21a80149dd312cc055809d01320a6401b8e79097e39ba68bc5651f15343e0158f2c919f1b2c85c48cd80ce3e723e8c01b0fa123262159088918f09bc78d48c189a6343a45cc4cf1fc522de2679052916b1c247c848b380d63ea23b8c4c91e6911062158440888b10ac222443f885610fa221c42b0885146638485188e271c2477f47038e061c4a28dc7090a351c1638287708edf1c143b7445b885a116a09fc06b027d04de0358136827b01ac09e413b80d604ea229c42d08a5) (ReplayFast.packedGroup 6 0x4e40c98197033207643f28e750b0622142688713013e47bc14c8e78a41b11ac0028e051a5620646bd920d1cde10d401b84811cd648dc91cc15322ae371291bcd2b246b474473b486589de21e4432520d998239cc0028e051a5620646bd8be117ca48340a881531b8a15ac0648f3d0a0606ec0db80e1024e152c1918597006a48b624b8014a41b34ac73b8e73002e01bc906922ca467136428c84ef1efe21fa906cd2b08d600843f387df1e2a1f8c42d88191af62f845f28fe31cea12f480bc63d08ad3f8e87786110a16371c25584330a0613442f084a90b2a1ca48a480cb225d3f360228047020e08ac3f248199a5600147028fe31ce6058473b88191cde483404390171f9a00c4844c1252451405e69580051c0a3f8c73981611cee2064737920d086a2f7c5f187e30fd23c2443388131e4e405c01887711cea13140cf85cd0abe487c2d585af011e079c0f58583004a008c1ea832f09b21f94442851aa02f1f8c80b87e710a63c2469580051c0a3f8c73981611cee2064737920d086a2f845f28cc1003e487c73a84c90a461dc4230800f007600e48448507009617f491981bf0646049c071833f0aad48ce2b8912f029e17141f18f4d06461bfc09380e2a02f3c147848d2b000a38147f18e7302c237142b08195027604e41a78007011602242638283200e39e251bc561032a45e409c48199cee206469580051fc6021c5f08be5146e005c00d8cc11cd604948c88507009648a424d800f01c2038c0c882f5043a436c1b08260946f39dc40c8027098234ac0028e051fc639cc0b0921700de37143f18f0910b6022c90f81931cea15c451b80c9029e405c9164f21a0de3c8280bc12517c22f948c88507092a012c07192330a26405a919c6ff0b7a155c2e285e70e360cfc1f1922fa1b6018a51bc0051c0a34ac7f18e73004e058403787e31e12487c260808b033a066c78687e70fbe216c40c842d010e2f7c5f18cc1016e48bc7358471146e48c627388cca45f01bc3f387df0fc6216c0028e0517be2f8c2838477146d489e0938117064528de22a8457008a489c51b48199a5600147028fe31ce6058440c922da43239aa913c713045e464e08387e5110920662358027098200147028bdf17c6121c66091931f9a005c3f187e71e12216c3ef808b08ae0114862819b033a08bc30e8107102d0a1e40c8286a443487c88ac1e721af204c3fa4fe39a56435c88a8e6f1cee48847f1801f198200147029227222a39bc21a8d2b21ae39dc9108fe3003a1dc473a8007003601bc3f18f05116637143f38853003e3304305844509ce0494915c1751fb548a602f8063049a02ea913c15102a648746e25225822a0c8a7f1c01b086a00147028be117ca3f8c281806f02a2054c6e2856b01923cf40a680e501c200541f082f5022e488e01d83229fc7001470287e31e12487c73a87e710a610d43b880311fc5487e262921ea443435c8498e6aa43f067c045521d8192486e281812501c144be28f84e4a22b435c6958e77225e424c735802708de445290cc46f23a1485e01384c1032a054c908c08b1e1601ba897cd2b1cee44bc735846f242144be8978d2aa2a7196c73c512fa25e439466050d79a5639dc0028e0521ae39bc21a920d02a637140649153242b007400a5153a1ae39bc9068151090239ac23591158036182c464844322a6213c73c8f09098e4452906c46b0902474473551eb803e01128e8c01b0c1644d68f5806ea1af009c260846b21ae39ac00d860b1192110c8a9884f1cf2216c89a50d788d6485401384c1086612ac90687e3222a1fcc42f84570c3a39e48a9900321ad44560028e0523a2022c0c98195222948562359211804e13040028e0524221f8c784885b1e1a022c22b8283033e185c30e8e751cf2133c909c6650d1948460a8802709820014702807322a605d473c8dc50c3a0654907c4571f32022a906c027098200147028f0910b6022c22b8195033e18746e28e751cf2482e3328f20a25f054426080051c0a00fc7e687e31e1244bc0ca81751b89482612e826104620f7c15452078b961602902c0a31e6d480e26584c91cf239d414291fca40347a478651ff851209728fec4c50342023a8fdc0df0e0203828fcc72d06c940360d984d1201947de05384d31ff206b480651f5814e47ce01591f189a63f2a7fac4d31fe947be25f861d08a547b60648f1aa3d73e6c22151e98fe2479e8648070a3cb101420a90db21f1478e22b82830c2e1a328f0c7ed10d1477e3258a76a3bb180c22151db906222528ecc52109c9475e2ba836302994756262911ea3a7151c10a51d18aca15ac73a8dc5237f13148df51cf819613928e6c4571f323c328e5d00321963fb28e4c12d0429471e0d3809ea38b15cc36c51c3a38643128e0d1c100dd470e8659002a3831f9c3ef8044a37f068404548438ade1b6232fc8430cbd46f64598dc4a3771fc48648072a3731f8c03a47898e4e1e228dbc09b03de027a8dac3e30e661e228d9c02108e246c625f9134a35f17f431451ad813200cc19151ab8a0e1132217c4c7085d46a6863806ea34f13442e051a589ee141436c51a38ac204f28d0c55f0b053c1e0948f06a33f21648cec7ed00dd466e2358f8ca3331f8c037519790b6213a8cac3df2169464e6608f351f994646283914ca31f21748c6d0c900dd24e637c8762800b))) (q (q (ReplayFast.packedGroup 6 0x16840028e05032a10ac0348bdf17c6022c51b87f10fe6000c06180c5100a2144418885f02761c9423784410886115422b84e90bee3c62116c50f1f0d041e0548005108635ec0348f411cd633040028e05003e205c73a84c5033e487c3f887f30fbe217c3fa88130ac6201409d88b30182030c0628107112e10ac4188725045a39cc2e685ab03d6146c1e287d310fd08b600280a90316425c799410780320014702847108ae0114023822d0206041c428842b015200147028bdf17c620c422084430e4a17ec27386e901c21b040c587e51ce60f142e681ea902f02a40028817108737140b8925e902f00147028d7b032a490473985611e8239ac6608f171cde1324215806917c22f9429188170a1213e473c8461140e132421a906f0c46210c2544e7989ce15840028e05003211ac29e85430882215493f8f27098e160c2c38e790bb21ce47e38e7a940f39e426391210fe249a441848179af63d047358cc11e2e39bc21a8005248239cc94087710076148c2b0847d24fe131c40b82ab048602f450383471f7e155a940c561003e0064235927f098e205c121804725021f7240bc0051c0a065400f881701121fc4940c85113cd205e0028e05032a007c00c8bdf17c6279c42788591e0a1f8409c813b008a011c06183cd020e090440b527f8ac200147028195085601a405491210fe22014418813b24fb196493dc34f2149490681480a89e2f001470281950b42007c00c842b00d202a45ef8be308e2130489087f10fe6201442887df10be011422a8457020a40a47398561146e20c4220813b018a1c942fd84e91e2d40a62b2818b20513d067a08e751af649048c88cc0a48302a4283844d248237140b89279a13649de10e85c2a483001470292491cde13140cf91210fe6217c3ef87f1100a22cc001801f015211dc78e91b1048639e48ae8e3a9e8346440028d7b248202a405e808102e23d02920c0a924ee05c49205277815248947a0cdc51e82492628392489e83330400f80051c0a0654219806901522f845f28e6f085a11dc26091210fe21fcc42f91b11cf2133c7a08e730ac220c432c84a90ade15b428391ee9e8315940c58f40a4eb40441f29074a4e716ac2898462a4e30a14047488d911a1102687c4cd006211946878462a4df00c421a84850ee13c8e2638f22911b22348d0526d850a3c34935c7f310be46c2934c65b1ced499e291862908d149964338886a4c7166c2cb86f90e521b621f1c73307c61e0a930c3e10299497e0409097a12e021292bc0a9015e495c041512b814a44aa92ec7db10b646c292dd1a1243e49663fb8890a4af09cc05452558cd212a284bc27301793d0621984a909fe3d04226859d0bda425a929c4c1249f065489052498902111a920c4ad247709cc0425225895a462e05788ac9f5317842ca4d2b819205d490d4819825e48920cbc561247e17347828fa881532f945f088191af6065c69584cd0152462a91bc4c3105d02a601580a924824922878c09921e2026a695d24f019239bc91d8e6b032e34ac0028e05246e05440b0921b1ce548de2379236a4a310f44c6524f9cde48ec73580051c0a34ac6e28153243239da926c63108a50a9615282a70645492e0929249805602a487c50bf853642fa923c1c103860c8a920c0990136048c08a90f187ca43c291dc197103235ec015843322ae48ec92080050322141c0cb88191af600ac09292458096018c10d80e6a487139c8d0c5cd234149062438196a47743940cb523982ea03240a6520d8fba43de8648f429f2317342af8f90832f43dc0cb8e6b1cee34ac6608017000a38140b0806f22a71f9c81bc8531e55065e0cb8d2b1982005c0028e0521ee058403787e70fbe20646bd9037001e007401b8e6f08ee01140818507247540de0cb843322ad3e4626185aa832f43dc6608e77032e39ac6958017000a38140b0806f0fce214c4f3cf2b1ced065e87b8577000a06446958cc1002e38140b0806f0fce1f7c40c8d7b0a0e065c007801d006e39bc23b9036832f065c6608d2b002e001470290f702c201bc6e285070fc63c143f488130aee06447c88e7508661dc44f384771cdd3e460028e050b9a066491f81e7018241624f3ccc11a56005c0028e0521ee05840378dc50fc6454c2b0857703223c140cb89e7017e3e4421988191af60a6404f8193002a030409c51539a5620646bd80670966454a87bd20d1982065c739909321ed48366608197241a39bc40c8d7b006e10d469580051c0a48e47399093246e39aa91fc1990ac604e2906c477241948d62f68594a41b39cc8498e6b1ce620646bd8d2b17c22f949068dc50ad648d40a8850301923cf4070814d01ca06ec0db812705fe0c8c01a8015086e10e424b86d90e5a167291ac021085a005c466806f09ce1f9c3ef8045020648aa906cd2b000a38140a99234a07f049c81f4197998211ac9068d2b000a38140b08197246a39aa91ec49d0029458e01980350645454e269915322c5065e6958017000a38140b0806f0fd23c9c3f387df0fc6216c782846b090239bc0108f15218a011419982411c76040c0828507032e032491dc0e305ea2f945f0923b086620646bd8015006600d419181bb06c2053a91dc4990aea15cc8f7d1490899417e0dd905e832f040c69580051c0a05842bb88191af62f7c5f18dc503221584070800f0182) (ReplayFast.packedGroup 6 0x129c24f858b0f7e1ed434480ff0aa94bde5bf8f0d183539be07380e105c639ba97ac6510caa191c56852f3a5e619243298b0ca5e72b2c3228ac681ff159c2b284a308ba03e607f80f900291176294845d0ab54a962b4856b05464a9410792b320694bc632d84b9105d4bbe335882ea5db007c8bdd17b0fc54bae0c985bca5d300dc3b852e7a11e04e2972c15b0ac204e2971cf290b054b7624c85e725b94b862b08584a5bf157c25b8830a5bb148c8c350e78836439a96dc52f08c5167e01384568b33166424c859ea5b3054c1358072a593432478492c900dd4b5e00d9286a5ab017c030823110311db63b685aea5a7009c22a52d18ae206ac2de4d0f8906343a967c5f308260852966c46d23794b2e17980dea593000404552c789364b161ae82608cdb19b42c252c380421152960cfb908814afe00d806e91430324400c35d02991fee26990748ff32004450451981da0ca408587f90ff63d1c41085190d7a0baa395c7290e5612a20f9c1f3012a073295ec3d50edd4aee15381b101394ae623684d6a56f10cc25584a8a56b199488952b387ae42d2958c20107521082957c037099a026a949c6e5065e0e0417548c38dbe042c461870287f30f241fc47978dbe1e5c9498702a55b05041b248bf8f420cc438188bf07f141062af90409cf701a40d085631cf6022a955c565099e12a2954c4cf20454a9e000806e9fb704847ed4843885a210a952d185200d43b646390eca54709bc253856b0ad20974130828b21694a860b0907923794a7e3ef85faa4c3498479e529d8042006421587dd10ba21b4022845509ae04142e881df00de23343f3923310a61ba4221529b815606cc10952998aca416294bc4a70b2d4a560198416a52722fc1fb45e38bc6461a948c18b01094a3e2b8928d82e23cf2945d2891f6646f2944c017250f058403751a7a34e135a8c3c4cf230d4a168bd87daa50715842c14f3f82d23cfa940c4d10366026293fc1b3042149a620d8214a4bf45ec43552578bae065425d920309ad49563fb8872a48302c479b520390d63c2489051e7832a022a8dec5d709ad210e8d8865b1085469e3f08872a2ff1de42df4e059c0a115a82ac4b520a93f3625a801723ce3f32894c85f10dd41e67d9806e9f9b00843ee885d1f99416626885bca0ab008403790338fc61f9c42d87df1f9b115c7e3c63d1e293e8e2b088309f0f06cc8914f178366469a739c0ab22460a640d6841504960b42702c6371e393716262819f011d330642789e79e1220fa40bc00f00c502a62b881cc80fb12b48c840058152279c660807d02a20014702903104ee3cc424b849b095e09741308e7307be055c6e280c9002a013440b4e6b815e3cb26bdc21d01cd279e03e8151000a38140548f17095e39cc24c81571b8a3cf40c980c90936125c13b8f3104ba00541418095003a35ec0448fa301523c5c25689e71cd53d0613b8f3104ba005404a823701f600f278cc85108813c5e054903300f939ee3fb88689cef0064260847122423e8c2214e75849e091c00a8e6f818e0c8a71dc12701c12f9639690b497c7040c0714be18a0e038a5efc24f00b901f603e8e7695270054069822480fb01f40549129055f0294157489f847e0b4a157c273055d13a63f08046879b003c07142af851a020c24d825c820f15bc92a407d815200147028d7b020e12bc73983cd055e1fc4402902d00fa13a473a91a109ce049407080c1019246f2274c07d079a041c24c849709d237140648f3d029a0f84092881797c22f9406f82f5229513a603e82af0fe240b44288805079a35ec27480a9020e12b4735842b1cee12bc73980690ac204e40608003024a227c0708e6f09ce13042c384450cda20c203ec2af0fe220146bd84e90152041c2578e7302e201f46e2856102760d3c24d8260855f02a40838499092e00141578dc502e2032479e814d07c2205c8bf81cc907f009c5f142af879a35ec27480a9020e12bc73980051c0a04c45ef88171cea071c2e6921f23fa2a4c00380af00f622cc71d8a5f1e0a0abc41f4e79898e022a5f1c4c101152f7e6bd80a9020e0f3403c8817152700147028e75243e00740138e6f140f0494887484390be124a40bc843020e0f346bd84e90116130440b4843820e0f346bd8027102f227c73743cd8152041c73b84ad1cd633048bb83cc8fa7149c23145fb803211042fd8044879b35ec660801f000a13a4054810701120a0c1e68dc502e21f4c05e8f308fa702a424d827d04b90f3666087d31af6001470284e922421304737848b003e487c73a80890152041c2568e6b003239dc2578e7317be2f8c23e8f2b109e216478287e1027204ec02280c101860f340818fcd0a4603844428e790a3a2a4a3e9c0a9020e01f46bd84e92242007c0448283091612b47358e7709363cac4278f0520aa04ea274c0051c0a06542748dc48bf7139c82c44e9815205c40028e050326067c79e85711ce9041e08380a91af63d0473584e91b8a17de0b8903089d300fc2158069000a38140ca84e91cea13142b185f71ce617342fd87f10fea20144188813116604ec0f381eb01861c941e2832f021a1fe441a83528bf70014702819509d239d42fb8e730b9a158c262921f003a001c013923f1cde201444a848524ae16ac71d85132406118a2fbd079015113a69378e6f0982009c9208e730ac2)) (q (ReplayFast.packedGroup 6 0x192a20c27106ae0a2c12d526d804e49b222dc61708b616f2a1fc02b014e3e32a1ec6b7000950ee26484a8a8730d4c2d75437898a0a0c88f54359e164d1a86fc01f21bd50ce0688014a86312dc2e484d6a85f19249065411896e5042830d40520c150b600f921ea857157c2c2504b886e412aa14c26b119113a623e84e8a10b11f484244e9848613a479554278d620012225c171089550968538f0ca847478c3ed54218cd20d92742c0050d523a12a0fc03725c5227e141889ea83b005c86290cb26f1506e216855f097a20baa0cc5b10f09505e23b88429e7f15c479f51058ad605bc88254158abe161aa09c4c524e5480e2418446a30b12ec90191bc828b05148c254118ba2135a9d7c19f098a17342af93aea81f148c2a9540d897646f2a05c4c5011513a62748858a46f157c91b540988e646c29c1c477236148860cf92209073233c85a469183ea0d0a1a9c3d10e460d4c41c876e8d171a44250868aa5e3172497888872705501e0648146a80b10d401d8014a56b14942de4e09851e4ad26d4cda903423822a01c7210e91342e37187210cde1d1a375c6eb05d534266848d0aa803169418153ff8af64d629fec0fd039d3dae075832f1ed60fe29fdc845106a212441182eb0d760d4a9fcc6e705d54fde07981c486571b8419553f589764bb69768f42a7e7235c3b748d991b20fe27accf59021122fe36e88bea72b15849ca8f9f9f3e01ca9f8c4e708894fbe3ad859a8e0b1c8c382520d802e007c9068046a7db0f6c21051e38982478a81cd0390fd14fae47c80149f630d143dc8fb0a7d3000c09c526b804e49aa9f3c6f10e354ebe9d785aaa7cb1fdc44d53e3875a108a9f0c397218536be05391f70252093c6d753df82c201ca3fdc2a30ff50bc6178824f043d4f768488070900315ac40053c78eae4f1a9edc75d0db14f6619190bf06ae096a9ebc35d028d22860b988a0a7ab08fc9d053d3806e00529e8c5270c4a0c8a9e7c17101014d1e2629346a79b063c25793c8a7970a0404153c9850202129e3c7510db14f1626680371ff6118c0c985130b5540a62579028a28313248a053c38a464d9a802c0b320094f061b0825aa77f0a6405292aea77b040c0f65087a10e16129b1d11f0456007c0458017008a03ac1e99362a7770be406480dea773129400a53b785324aba974c43525d1008e011819b01154a1694280449ce73fe473953b5897e4dea9d9c6270c5a1b447bd9081062e15c485a53b1806211929d7c89b0fee022a9d6c561032a04ea92ec02108ee497478e53ab8352082a9d4c18304fe01fa9d3c0cd034a05229d2c279030601fa9d1c16320d14e8617c821ea73f09d412e5071899e41c29cec17308954e6e0bf841307814e66123821ea72f031c08a80e2a72b056c09c53938b0a4e467948072a53b12d494e47e585ba0f3c3f2538f833e4cfa9c6c19d22414e2e00c886d10d621bc428885b0fbe3814221538986ba097a82dc57506be416a969c4c125a5478e0138f0910b6478c04653878ac2055c09c514d895a45329c2c1630b9a4e0e2af906aa703057c03a52d5803211ec2205275a0ea49d496a537f80361102939c55f10ce3c242e6921f033e007493952d390b63c2401392d301164df628992eaa6f7008422b537984d601c29bbc01726eb05848d453738132084c01980351fad46762c2919d11214b8e21a84810ee13e561108225046a3e5235ecf9f00dd13ce971807289db13cc35e84ec82170ca4085430381de1c4a088c5790dca13ca084c11106060422195c32b0e054dc600b935ea44700e4911536f895a111a9b6d0b90fc54dae0de814ea6d309dc11253678aca13242dd536588f6007c25d87e30fce3c243ef808d0116011c99880eb07a608ac9b1c3331e214d860ac90b8a6bf007c25d91a7a34e01129aec1250ab54d6e010847100894d6626c84ee90f713bc43d87d705d9440e21a9102a6af007c25d91210fde4cc29aac153257d4d4e01b84cd08c50d0e1a18420a0b7416c0a6535188f6135a9a7c2cd08454d36255844ca697130496953498976135a9a3c1a122414d1613b8082a687063407353418dbe1c0a985c4af031e0212565d30b159618e4564533f803e4a1402341cb85c60b9c0e5533d998a056464e43bd830e0ef299dc5a524654ce609580b8a66f430c3475335803242ac99840f5a1861a4a078c0f501e20052999c1810a1a0392998c47b00320112997c27900094cb600d8070a65712ec046532988f211fc5924a098ca62822993c2e305ce039207fc12101fd4c9614e82a106454c8e0c393218eb6166285ccf051e12131485c531f8c1611e422140ff830203fa98ec7110e16155298dd1091e3944d600d9134a54b14a4244855281ff03fc952875b25f94c663118468a62f1aac98ac6b71d2d022600f8088a6230f941f090068a0314046e340ff8aca15ac07f84a30a0616643ad9185262246040e7531381ee0052988c3e5200d4c3e01384c101214bd666492f5199611bc66a52f588fa11dc7434cc988f211cc23f8cc8a5e74bd4979530d8dce0e24175874f0fae2352985c6530c7a2c42569c63b0ca21954569530980363e9c2205307894e127c982c70f0e1a1a2265ac027003e32d2981c01f008d4c060ac8072a5ff031c06f47d188561f4207fc0ff25fb140c2cc52fb9e123c3297cd1fd0b173c0c45940ff841e) (q (ReplayFast.packedGroup 6 0x199480a809b255e09d400e8d39091e1ae4451868d1aae1de430b8d4f08ae44a4a084b4b83ce03045f1412f825e2d2c77c8b5a969704bc5a58ef98d96028413b8f310106125424d9011214a06249564b4b825e2d9c3588b4a924751b425388a0825f41d4491812f1a45248e09789228247048c8854923a0ea543c49192752a39248ea879075124647cca8e4923a0ea543c491951d024a134c6a08d1900560a8c77c8193216a34fc2e6901504ea52ea85ac50329ca48ac8039311216a430c0e4831d119d248e83a950f1246547634c8d449247134483a8b571a32543c015843b024a54742588d3f05463be4a4781c3037a53ec686815729de401c0028191028a42d43a290230e5a248aa8fcf05270d547601582a31df206f428194e5012a537ea6f9006aa1f41d46a187fb26271a7c76b5075a9fa04be989907500560284097811b053e5472989c02b01420174127824720ea0a7ca8782770106125424b931320214bc62af92f0a0eb41d42509046aa3b0a6ca87c32304ee543aa8dc0cd002954661718222aa2f0a04a85551585ce0b8c07155138bae3972a88c003270d543e7ea8082aa1b1a74733550b831201faa84c805270d541e17186c90dae18541115505822a031c07055038056346aa80c6a51aa953fe17c92fea9fb1aa435b8d26a9f7093c1238322a9f3143c36c54f782e60532a7ac0f3064553ce08a80c7020153c604d849d0942134400a8263012e52f607b94bca9df09d49d054e38332538aa76c275202953ae82f900e9ef33de419554e9a17e4462851c24f2145539e13a9472a9cb0be49a154e382aa41a2a62c1c3054f0a9c88c4143899a3c6c151911901ee050a830c175201e032407281b70376418293ac435090a133401584630a4e49bca624b29a4ea538ca4c8b29165a11c460a4b2988f611b45945499899a5262a71d2750e1e1c44235802b08ce11e42378c14a9c31de445154dfa186228a6a4c4d1037a35240a745818abe17342c054dd88fa3392a6cc47d196d52de23c94b6a9ab1584a6a5275a4ea11e4a6c8b2b08e2304ca6dc435006e3f4aa6cc02b1fa610d4a6bc46f18250efe14082f903120efa916c17105024f2403f8499251a024c91654d582ae160aa69c0e701be139c0608196a45b032491654d181e603343b254cf87ea174c0f554cda836221c9c254cb85024e82a64c35d04ea096a2d5c1990ac616aa963c27902ee4b1c04254bb800a4e1444493a2a96303240b880e0a90f03240b980dea7ff01aca4353458ae24ffa931d263095149d693a8495099a11e4a5b94b901424d1293ac46b087652ec01b846508f249d4a588f9584ee40547ca85fd1dda531e30a86ff043d49d623c9274a98b050c00a527588d649d4a61cd430d56348aa60c3db0839050e15190072032050c98881c8a97f446412d94bd87c2050c0e454bb88d611e4a5b9275297311bc23e8cd4a96f11bc69a52758056028493a54b582e2501aa59c1630b9a4e144449068a96311f463854af8a02165c3ae8dc6a95b14043ab8dc68a03166c2808598a957057c0f552398ad648e2a54c3f303d5529e0158fd2a94b0a5404e83db05a9528e17182249497292c31c8a4ca943057c0b28e1ca93f4ffc0c8549d8ac2056c2c2549b886a122447950f1806a43c2a4cc70f0e2200dc234549780ea3e6c22054958ac2157c64d5493897212d466e54918b6216dc2aa548f8066070429280c7022e0402719c5c90baa38caa46c70f08d1522e0b091a0a71700849c55461a8c25042a44c4b7290f158c41754858ac2157c6f054838ac6066409d448b8b0a1624245843d09ad520617382e502993b7e2e885db1dbd51fe2f9820ea8fb15ac450503980ea40e41c6547b819205cc17c80e4a38b15d48e2519584c2465412e547985ea42faa3bc1bd201d4f5e0bf81a727ad51d62358770a8e70be4112547183525014886546f89a206cc04e53ff8192053a91ec323235a00cc063923ca35b06b48d653fb8e2203f41914fb988863ee4a18422785f2089a08cc0b302314eb61b893fa9cf7131473d479786621e5a51bc157146d44e60359138a7531bb49ff4f6b83ae3daa9cac15b27294e3e262938ea59b12d4966533588f64cd282ac01720a9230e19b88c2a4f349e4a35419782ae065a933c4c924cd4e060ab93aca603005c9c04ad384da4c02565cad3159503fe2f880fea1db02ac8764fcd88ee3f32958c339256107ce1f281f28d230f6c348470581624ea22cfc4c10b3d0f461e88704a8db09d4962531989964c62991c5f126454aee26992baa25f15b4897512b89a644aa8a3c1ab228d4a462579290a8d712b422654698cce1802a33c46f088551968fe8f039e0604faa31d0e3042946c623791b0a8c33ee4221545f81e60732a2ec3d90551516e2af85aa8d071a0c2d754598d0216baa2bc8a106ba09c42538260a8ab172c3b652cb824e4b2a9d5c1690352501c1eb820e9f1b1bfc30a4771886a1dc208ccf8d023a05a408c90e32755514e1479388a8a30be40734f81823a453a16ec2e105ba468a630cf810d1130ee6308c3aa89f10d48ab4eed8bfa3bb29ebc0c927ad51362b2944b8bca165aa24c4851e9531863548c60919b10ac466544783021662807c175201d51160109330a88712d423a937a9f5315947d44f078ad605ec2ce41199e0e017c08c80609e0f00bc0168f0720e6) (ReplayFast.packedGroup 6 0x424465d8fc71ca21a7473386b31cd210342f984cd179a2f4400d807126121f9c27387df10a6110c3248049020611a429385211f9e117483a4fcf8a42149c26680370a6e1c6438a846520de1894460832288d317cc266803708d21554312871905463f3a83ac2a324253f1e00d90750886213c42c885b0fc23f1ca215075804210c431887db10b6510a7cac12f02521adc03680bf0d5254343548ff919763e5488e8e509f2b2f345e88e01096a41d4945815102be054c72f8e3f1b7e53ac28181271f29442600e8fec827f201409f50b58cd20972206c5f3081941e619c832282531aa435b9079179a2f44053802b025247dca865079825e006c884926f0d6e1aa47008e63216a41e4a08521d896e3b928bad26f028701b40a15109825e1adc3548e011ca242d483a950ca16b05440a981611b7e487472f5075896a380400d806f226a1f8c864885b10da135c96694110b8e176c72f8e631cd215948c38fcb8a2649327cac2f301cd2f8e26193fe97bf05f406f412f825e2f7c5f14f7189a206cc04f414ba8da0d740b684a702952f8e5f194c29e8b0064795824326353d0628482ff01c5381627392d49853144c0c9945a984b0bd40734be3825e53f45efc0a3129709dc4a54839a18620e2594c7110e1a16fa447c21701cd22363548d2681eb0a8c07a901491170604070440d83661032432c121107b05fca2848118e8a05742c2460f804200647024607a186401a206c7790a4616fa201c7b51e890fc60d390cc8783214421f429f878209541dd412982522f7a0d6c02b014e01741278247035a025c14f923c877f0e641d68260827b1c2c2ac412f965204bc5f1813d1f950d469638dba827b04f472b8bc5178237eca9b801906a2395483d8e53077e36ec0648171258e00140b1888d09ce21921dfc42b00d6055c1df8005270a221c7829483069e40748528e590cb248da1dfc1990b9a00640c494ad05f2534c42c81030fc220421a8c13d2a6e40a47298e57107a395c2258dbb0ac201ac00c843b085640747ca8e591c9a523c010884f2a4504f609e86ab1c4107b61f88e24827b54dc20181ed003204f4002840d0fba40b440288510882110c273860f0c0e41ec1df9385185630a46128c2706a2377c064817110cb426c07082f5022e543a1a8c155247e520c1a880c510c91036a9b840303da04f400283ef04d2006483d83bf081a3dc40818f41270a058c3a2888f11162104429839308860ba430193689e8330ac6138ddf019205c481e91d7206247ec825849909363d0479e503d81923f1621a93d29ee30fbc022801d004216046ef944f1d5916062e6938502c63dc2206c005033252cca9e43bfa03a1a64769413d80320624a56903d2792213c42a8859003a001c24d8f051e4e1f8409e9075245a54ec273818927923f5424a828105f24f345c78ddf0b021ce439e83bf0782379c1eb840d216a040c06f94cb018e52f47e28322a16b54cc02450758332158c93d813e827b4f34764922d1bc2055c09e483da2ea1f72408c157008a079c0039509101d07b6768801920f63b2c2e6883d000a0fbc0b1888d09ce41d46f180c902e2038408181ed101e204442887df0bf600740108eff1d6141d600c94e3101e204440288510fbe48fc22180072a4120f600c922d295a40f46f1884f000e0664a8f4403907a100c34c901d1c4540f600c94ad221254e4023413d8ac204f242bd10b088520f683a84032a6e10ec814844b1bbe3e5400c8dd7004220f442b885910821f84023823f2996001413483ef0e8a058c81e8392907b375c00c94ad08860014301826907de1d140b190b50fba20f41c982e926d142d60108019216941d6a9b84030876550483a8857109e216442087e11f2a3c142b0815700d60064215813d000a123c13483ef0e8a20bc93e838e827b0624a7793c9047e126c02390a5000e0d3c09e507588763e5400c94ad000a1d141f782690886180c0ab8699203a09dc83a8eb3044a08fc01082e9008e0e4c41e87dcaa83100c814953da03a1a64766548f8cb612fc41754798cb612fc41850b5a16a011a201d5371c4240a4765844b1bc61584035948f187230d400c843b085654f4427885510b23c1479387e1080609dc7ca8eb1091e008441780470cb208fc12e9479043d3e562688f94880715840ab8c39186a0a040c482f92a764f2427384970b0e160c39c85d9077e0f0476c834f081a100c09e8323018254fe01a8014aa7b523ca938c39186a110c3018277044a0bd417f90bf20fe411aa9dc2f90312039c08180492a7308fca655537996e339480e869919cd54ce11f94eeaa3b54746a14fcb97c6350c6918fcb2a39549e27c9526a04b140ca7240f584ea03d48034fcb825e02fc5f18d2318e20064594953310b21f8481284d31f9554ce0978be318e23cac6a14fcb803a3f2a5f1cbe30d5254caa9ac2830d1554ce35b9531a03a5432a97c1990ac616baa96c52f0f8954ae3128468aa5303240e45527819644baa92c18b0b2d548e2219521808e180c85a4885818e4f623f2c7e51109543e81890bf2a03126c82354bf8a2616aaa5dd0bf297d52b62218603202149d628185ed295a165a8f9c5c919553e5601b8f950a4611a2885c60320e942d611f907584ee0882808c28128e52f8e3548be29df313644154be39a4e54042698d27025e347405f8b290546))))) (q (q (q (ReplayFast.packedGroup 6 0x6843b6514b833e20fa2ffc26f049a54a489e821f21461bfc30a86cd08721b442ff919504ba0324145914aaa672324a99954184da50aaa9ac6172a6954f6191829305ae54e61ee868ea1ff0f840e64297a1fe110a149c293052d54de0b98f3caa67548c024552985c6087a14bc2970645548e12694eeaa4350347d9cfb325ad547e221950f8c06543a990c28d264120060bd8800a9bf3c3433f859ea9a7057c0b08cc2a7b33fb48d9c23f220d41e617190789dd70a3c8034135a9a61fc2024d3bb0d520124653801b0c16110c42c87ed23a24b5c0af815329bd012679588590fc21aa49dd801b00da10ec8e888c902a209941368005026a054c0248eeaa0bf0a34a644049a7420be411f8245049601240818f9501be2e3c5c688849dd702dca4d93a1047e011c00e801f22ae357a09ac26d000a0994795884f10b64eec2158ba51746382471194410cb646cc70b81351ad20a3482f84cd2232444c122824b0cce4f649fd86291dd504d67848067003e131c417911f01160a0c09a94c91b59543e13d9472aa133824a75c69d195d53a62f39186a0571de4815522d80e2432443687e31e1212ec916912103b24d22815c28f2055537e0028c9728fa3382a6ec85b0fc54e2645084a727113dce7b9806ea9b309ec9d054d7851a446282fc26d20bd534e42891dc83a712ec436886b10de432478487df1e8644840e991eaa98711e4a5c54bb88f2535a66fc47d08de337aa56c47d19d151be1728262a63705940ac8ddea53705a498d4415815651bc14a85e903662ca4940803509a210527edc1691fb5105608f91ad082a4a6aa4bc659051a444aa43c0ab28e30a34a374b99815643b4207828d05a12e5e5cb8b990645519e262882ea77738249dd545184e222a29ddd3bb08d6514434a90cf08fa339aa28c4792775119e0188466a89f091414482d0a777232413693bb28571aa400253bb9c12099417c817f0d2a103c1dc86a927754f76126821ea7770b9417c817f18824eeca7753d183021b3a9ddc24b048a0d5c08f92ff06454a1600f9284a6d31c34345532184de0b4a98dc0c922194c4e1378260a5fb060486952ef8a4a06bc2df525d81922072926c2f5244548f622192378c06441a916d003219647aa909c56b274e484a113c27b044d484e0c0856b22de0324a3851f789ce453a8fac17f042945fe385870d0f9545d63668614a18f132c3e687c90e321dec911846327a2119285bd2230ee142c670486a90d2a365283ac1ab0295417ea7780049e33139c78c50198326083a7e7c1611f8f1cf485b4b4b857a06645a54fa5803616542cd84e702a2525a7cac2f9290d3dc61318f7b21613c6e15194de9ce31734a154899893651b20d6c2311f7d050e0ba8598825f05640a98e0a825306349904029825e04a40148e57028622648e8846b287e53620a1c1ad006e10d409480291cae04bc6fd814304ca09b40028015019236ec0a984cd006e2f145e091d108d6536423187711e360bc429394ba828704a401481ad1cae04bc01b88c908d653643b881431005226609081511132394c0ad81651b764eec002489982424094457800502b236ea43fc01b0c16519a0d6c1290052395c0d688038d2a39620d6d091025e04a40148e570c1a3932014c6ab025204bc01481ad10fe4c4c672801b29ba090c9ee90910fce4c243ef84e70092040c151914f1bc6133401b806722323dc48db81931da2039c2b182f910060564002482b878a20aa43fc1ad005204a4097806d017e1aac43f488b818e54a243fd11d26251b3e2f792fc835b04bc0d6826b005204a4367481d8242140c44547d188e23c52367d4b9119106b60148129025e006c6728eb1035a3b5c0ddc24324b906b6758801b218e4f72014c1bb005204a436787d1035a1a6461e47d18d3231020d6c12b03591b3e8fa8028837704a401491f5262500a609480291c421f4434c8e22805304bc0148485099a00ac231852724de04a43e881250d56133401584650d9e006c768802b293210d40318015049e53ec06086bd1bc606eca7446bd82a61af415e47d1825e45d4014460d8c1611bc3e846058872005226dc5e722fd00a63558028891f11bc7594029825200a498941b7847218b2014c1291d6206dc01441c18ad6053a0dbc1b7097a134c33b812f02523884015801b00da10ac23793dd21221f8c3f3930910a6110c3068605054640647a58c39186a30dc6198247049e417c0e041b789a604bc015806d0546406404d805708d606da15ec153247d06de097801b025238849ee87e710a6110c302860d0fc6424498484bd0cee30dc619842b036e070615e8de2836f06dc0dd81c0857b3c140a9923f27fe520c26d87250cbd070609790912612139c2d081c9019203840a09034805304a4758802902523b440978c39186a11bc848930909ce1ad476c81250bce00ac031855b0aa6091c12787150a4a147c191906f118100a60948ed109a604bc758801b00da11ac9ee87eb0fc61f9c40e885326fe110c301860d0c0a424435a86490c623b640148779091e0af40e0887e857b179c80c85bf050614dc73882bc90ff30e461a81c329f63e92014c85b1da2134c61b8c3308a6115c26c80290e2621fc44c871d0546405480c900704ea11a60de8364825311e4094445da5de1612206c125204904a609781290d6e3e54354869d1cce) (ReplayFast.packedGroup 6 0x262c1b98371151e556c56c436d85ca0b8c173836d15d225f41bf837d15162b5c03b80bb017e00ac00a436d85c60da41b6836b15aa2a144b7955b80ee02eca5380be97c7054c5f14ccd88f233325a6cb6116ba4e145a6555588f654caa7bc037099a5264122824b2aa948fe40681e697c73c145f1800b247d0d7e064835f29ed16260b18588aaab491ca31550f9d9e173476a550b88f254caa44c47d2a654e2629080cea11f1a7402486951c413e6e3f6807280931a740244f55831a1672024c04924961a54672466990a245a229cc6a918ed0126157869d0091139639687628093012433485391f360a3413893891eaa13927cdd09308d609c47cd4539809214e400244e5802e1392334c049249609bc29c8005211e3e6a29cc01702be1396a44806e809301246978433051a2d5c5ad826f2226096c24d84a70cd246ac1a79149270613f406584e510ba111c00a8805006a00cca93903f0a720c8c6a080e1052e0544a418d0ca7b3127c2ce4f9ba70621843f08e7fa7aa3c52024c2af0d3a012413d84712496542ca878f9b2aa9012634e84710042492caaa80491cfe4afc89a87e70c061f7c9ec5555a276350aaa4c0a525813e6e9448f9b003245a2a87cd3f00923b2aa85c01908e2547c42c87e1003211c4010804502064092a5cc01908e201c4864929ca11f113ca5c84771995033e067908ea0b315c40de9058a25f033c89754898fc6216c9c1c0212705518e04f82c5013151267d4912f0ea950fe0de9344a85f0324a7b54178ac2055c7e35213804212fca0b51978e7e484a89dc0212362465c79545898e8a16225ccc26f17310fb61f6913aa7bb121ca1f53db82e23ba29e0c4331fa5130e2b1819902a6019c26186bd00de002c3f18867291219e42d752c184fe542a951cf27270948c623c846f1d6147760b0955aa367318c63283228e7704ac2f9873aa27f063490d4fb3975a2ec41914f5582a605846ef4edf9f664b323aac75527b539f62eb8ede9cf317647644dc984e20972662c6cb1ea9314e0bf82f90771313e27d80cb01c12fbe3f887f310a21f7c2188442825f1b3c097801b227d2fae018944891df23bc0ac81651bd523be6e4815b1cf91b3e09791b32ad654cc367801b00e21f9c42984430c06477400d80710fce214c22188ef02be059473c8ced18a6313c9b248ef80e21f9c3ef88ef19891b3e00d953300e21f9c42984430c062fac3678bef23bb54cc7049107047e48346728db18d3a33e25f7c0710fce1f7c4778db08d9f006ca9980710fce214c22186030fd6210498484e703022fbc0ac86cf02421ce407382e907220e4c1a783eb220e09bc12d82c50ed12fbe00d80710fce214c22187df0fc6216c32486312606167c59b8b35193a477466d4beb97d62fbc662955f0009484e1f9838ea27f01c43f38853227e110a8eec181242546ce13d812f003601c43f3885322d3110c3019472a20302a40a650a18766038a847c4f509c91d761258245064504be0978265087655b42ff412faad654cc097875d21410a5e14593c0826b06548479386825f0994ab58135052e54cc6d8812f1c17382c0af81651c51382e70581611cf936c6656815f198904bea998135025e55ac1328db11cff00140af8e209b63007c00d84bb285e36c48078193267e022c11f95550fe10a5e14b950f05f254cc00d8e7f2a921f7442891dc9cff32b40b08cec852f54cc00d951f2742216411f87ed0fc24c0c0378cad02a651f464e413584ca10ec09a824d21ba4f74a94860305fe44d430a81510d9a518a09ac2652ad648c4a998297026a39fc850cce5226a180c8d9920c9cff54cc73cd0a1000904d6ab5829704ca48c4a998ce5003e4404a99801b1cfe04d473c5101a26a44049064e79800a05646f18e09201e3b5c0c98e789cff0994a518181000a30e40ac8de32546441c0649239274e09148b4429784ca48c4a99801b0eba054414b956f02b605946e4812101923cfc0708e7f09ce4b04a18556faa665536704933d8d3a3b823aed533003644d403787e70fbe1a7432493031c1233e214bc265246254cc00d81210a0648ac99e85030302048407386cf0df617bc25d843b2a9a088414b86150eba1b4420d8760aa9b08fc99f8193041e0b3c1065231aada48c4a99801b2a3e21643f0954919c948c60bf956d05f2103ca99801b08565534ab78ced02423e540739231193955be3ae91dda3ba0892aa6c121204904a62818128a85f5534a179134aad754ccab58d92aadb09349d0550faa1e44d2ab5ce090d3a368295cc4b5257141f6067814ca033005411b83228ebb007c427885910a63c243f0886f20310ef62b5818706ba0ef40a687550eba033c83e8260aad3056c85c50e1a1c24652788c333003e447c045822b1e21512e2b281812895559e3a09040aacb50c4645540f8bd2503aab1c4b50c1d5586253859ca3cb04748f252fd81664bf2aafd003003648b49b24f1181d60f4c788555da46e44d2aadc1531bd55566064955782d2037aaaac851052d554e714815b1b6155460ca938687430e840725463823a02cc02e9463023a434c29e8064aa9f15c44504115822a3e2aaa6c4bb0036074c9a8954b83aa077c942523182b648c2aa4c01b2a8f4e8411f9302a03347ac25d93490116040c2e39018913f4c0c44f911eaa8b3c2488f5543aa4e1b623b6c4c70ac6)) (q (ReplayFast.packedGroup 6 0x16849458a1d14424e14512905f1699289605293db25822f62510cb65014a4f6c6024a1d831e235c1b68a05096e4a2ca6d943110da214417282e325aa139c84d8a1b96a60124508c9db16d128161738a0508ea11ec7e282e305ce2fcc283909b01ca306c5a9815102e63d0c5ee92a30fd1281692582e529b62c9c02489e99672276e14c900691af0b9491c437188fe2c6a1b6c18f06da0dc45ae80a502e2020424c948086e3492c59785d1096e005c26b886d219201bc0af905f17cd0db6925847f165d063e0c784351fa62e6c0c7844b16420dc45e4836d0b8e007401b8b75243e3c24435847f2691112e21a82e72289063e5dd818f08ea11b45908bb70a0e287a0c7c37117922e6c17182e7031e2c841b98bc72862287c092886d09ce037c816815123410dce2818a1e831f0dc45e4836d17361b541888309062a0b9401f818f178e48e45c281c9033217b4281842517aa1e141b980bf13ee1e6c502437383164c9a0c7c371179212dc0c78b9b05c650c494589e910da2d245ba902d100a2b545da81631ce246841ba84e72906426c5c24371831e0db42e38b9b06e22f1c46b8b2113b62eec25a847506e64a2c8de8b4910da21cc816881515aa112c5da8b8502c615842c1858509ce0e049de951493b72e6c46b8b2106e22f1c4ed803716ea11fc4f4c4bb05ca4a2c8c28b4903260654a5a8b8493b710d47e948d7951611cc1b9802b27822a3a1b9c4b506e22f1c5cd8b75237a21cc17282e706e51e5e2b88d488ec700ac9e043d1864a0da47ae88b086e71fdc4048135107e2e140c9903a86e317841b6418f86e60f445ea8311061210941b68b9b05ca0b8c0c78a171432286c1e283f30a9614f42a48bb513b62874510837103ae1e5c2fa89f3292228920c7c18f06220c241e8842506da2e6c05e80bf11ae178456a8bc717aa1b5436482e3176a1d8c1f9874115dd235e05f85f50b1b062c0e54373831e11fc59043718bc2249c1b8418f87a22f541888309084a2e6c171858d031e286450d83f3176a235c5db846d177649bc1b88373124f05ec54248d7924e4f020c7c58d14220f441888309084a2e6c17182e711ae063c00a8aeb124f00c42398bba91af163450894a70175063e5088bd505c60b9c050801516ea00c40268bbb031e11cc52c418f94220b9c00a8031177612ec00e83f3176a07740eb808b1e1221ac23982e3281a2a0c0c78bc68b1b0db429e8a1e87a30db41e8858d124e02fc59089e90a7a17b45e388d70a820b8c1738efa91af2f245cd8311062a0b8c5c281c911ae055c0cc847508f629845dd8bb700f249224f4c92707a202fc2c6836d13d2152ca8a49e996420b8c9b78bb708f6426c46b49278b1a0f4449389e9142228a45db8fd317922e6c188831505c600ac0188b75039a2eec0cf846d157928a69e0936f005602ea50fc1252a2928461718435086625ac5dd846d176d27a602b9514924f16341e8836d09ce249c2f68bc693c300c49e0492786da171c5cd892702a2055c4f08b84924f2f242af8b9b06220c5417182e70b0622443f689e916ea07340cf925b124e48524f4c0a100562d249e092d7176d2786188831505ca0b9ca408147094e073404a946e91af2f245cd8311062a0b8c5c281c903322af22c6c5e706d90f461b685ed0bce0dce5e382e305ca285c1b685c717360c441848bc906e2157c1b9909b169205844f08173083a2ed450c836b06de4e4a1b9c2e30a7a141c50d8bb708da11ec5dd8b2100623e5a1b8cbc917360c4418a82e3170a07240cc89f286db2e6c188830906da0dc41b9841d084a0f442eb85d10b1a2f1a3d0c6e728050f461888309084a10745a48b9b07a2292446b83ad0f41235e4f4816102a62f1c5428b848f432f343398a1087a31d6c1d88bc702c227a21b9cb9b06e22d241b682e505c60dcc5da83d111ae2f1c2eb81611452287c4f483c5064a1e8452483b7142228d49d688b0946b1b54364878b0ebd1e861718a1f064a0b9451486c9061228bc3d088b0945f1b9c7ae49e390460baa46bcb9b06da0dcc1e88bb505ca0b8c2bb88d71452287c4f187210dce28bc88d88b0945f1b2418487a18f161e847c78a4693c729243ad8bd50d5a2f3246bcbb50bb617445ea858d97921d6c2b28fe687a32ed417282e3144e286451785db0bae17445ea8bc717921d6c51987210dce1d2446588d707a228d43bc869d17a50dce5cd837116920db417282e302be278c1b98a27143228bc47883750bae17445198bc71792164c2c68bcd0d2e4aa45e94a8ba4de2eea1b9cb9b06da0dcc2eb8bc703b60c4418a82e502ea2f3456b8a8b13e92b5e5e68b9b06da0dcc0ed8311062a0b94171836913e62a2e34b81c5206a2f4a1b9c2e505c628a41b48a1e86e30db45cd86d50d920c441848373083a2ed47998bc70bae1d9c1b849e385ca0b8c4f189e106d227921b9d51706db0db41b98a8b017a2b560c493270a0e2a3e0148bb695170b8c1738189024a037a1b9c373178e2e6c17380bb169202fc01593c1176e3b7c77f8bba86e70db41b9818f03952a162b5948086e702ec05f802921ca2eda1b6cb9b06da175c5e385d117920dcc81480be86e743945db8029205202ea1b8c2e505c60dc41b98afd06d22bd21b9c2e505c60dbc1c08ae886e30b941718aed15ee0dd4581436d976a0c44184841d05ca0b8c1b68aed15ee) (q (ReplayFast.packedGroup 6 0xb1410f4139897616340e0819502a64fd409c836d08d627d40e992bf00de2c940008003212628dc597436d897616340e0819502a6227c09c826527ea0c4418a8131038a01b4097844b089e0db41898315016e00f422a444b889602dc5938b25090227e244fc86d259221aa225d411281a227c5f9926f180504e61888315038204c40e2858d02a6065425d80730fc643247848f05217221b4045883f026a001c09c855d03a6112c26b812f0b8e227c5f990f51805227e4f090e5182d112e2c681c102a601cc0e984bb032a1f8c784808b003a1fa44098311062a04c40e2846b089611541658063020613540f3445591c63f4a225c9251fa5074e0e081950b1a054c3f18f0509763c2404580070272157400e883f219221b485c93f506220c5409881c500da02dc5938b3328ea12ec26b812f13f2120446d41c18b1a112c216802703a611540e0801708ea48b20e0cb1d03822cd222ac1d30896009c2c684bb113e1f8c78484550115227e4ed807302a202a222ac58d089611740e98027085a064c0cf88d7140a07044ed90c921ca21b422a445d88da04ba22acb9108e650320e0c4bb00d20b9417380a902a201cc3f187e91e123c9c045921f032607040a7845d113d074e225844f0b1a09940e9845506da2cd222ac26506da11524f4c17301511156189831505ce00f44f48b25086600520e9c06d097600fc00b8475016e074c22a84d72a963d0a225c31306220c2418a844b1726287434b8b968897112c2c680a902a228443f18f090d5228d222ec55d0bae117251acb35003e4fd490f8193140928460a88f4300e62cd40b9826d1645112e2c6844b0fc6276c054815100e627d6132836c93b70db413d8265170e057c03941c185ca0b9c0e0444b9e1212ec17282e713b6022c90f8193089627d2502c2e505ce2e4c81d8c5c93b71634225801d18364f045f994bb2a65163650289db0b1927d65c5903b1831276e13e836c8b1b28d4784858d13ea12ec4ed8b2f003e284489049db93ea28142c68a4702e227d45028313062a2c744ed8b8908663f4c52c803c94c3141c9b74a59895a4922523c0a917222c745238b8913b711ec4ed4a4797222e4c36a86c905ca0b8c77485c304fe0b343b38b870e8a058c5468a8706d22a4251ac58d140a27d44358a35148e02a45c88b1d08fe5032523c1710d522e4a51ac86b0b1a28144fa8a3502e202a251ac44b17222e2c966807d171116362c68a04943712bc8c549f59436281418883150262071435489f4945340b425d80690bae055c2b088310cd61612512c4bb032a44843f8902d003e01a42eb81570ac228dc2c2800b0cd620c24fac19518a227d40578b3508fe495a4fac6d50d920b9417189f513e64b045f6876706ea280a50dc58d14352886139929094372d9450d8a1d85ca3baa50dc69716d102a6188831505ca0b9c0a380a92901279e4f387e29423487c0c9889e93b7175c00c8b73281a4d7c436810310a23814a8a48d785ca0b9c0c98195033e2e2481d8c02913f0b941738b912076312a440c6a9175916ae137836c88ab005c25d87e30fce3c243ef889e86db0934a9440c5831e03141b682af16890db69258b1f06da2e7c23d953317590db6157924b163e0b8c1738b45002e4f0400e8037174211d428389db2a2903160c780c506da115421982e727a6220423f85aa910322042d5c5ab11ad220644084331fa6007450880490b562da2508c2e305ce005c28380e313b703940818151238122062198fd3003a0b945a98c19002e50fc5c581531e861f9c3ef804502061c96283951488ab0db4062818f24960b9444092390e4a2c946018b51171215940a98f430fc6432442d886d08aa2fcc01b94751806159401b88db24962c9417292391712054c7a190c910da135c25c89db1815236e36b83130b8e176c6078523230e499a22ad24b164a012425a802108ea115460584d70a26171c2ed9187181d1c96172888124721c9446d8a058d522d9246dd24b0aee236c4f4d5551e9e54ca46dcc1b166a2e4c236815321ee4a72392c2e511b61c944ed8c5d006e1b5c189926691b70b945b28695142122064408b6511023014440924b05ce236c5978edf1f8a2c9a46dc2e508f6314476f928b0972536c4ed8c1e9103492c34a888117fe2cbcaaa8b5c9103492c17285d711022c946018b5118164a24a1f81610fd22e247938561293a3f1c39c8745181e2f6420887790bce1f22440c2e514221c9692593292a650db6157818e818b063c18883150b420db40e489e9018a02948958ffb1e66315c0248c16818b27a418883150b4207242e884b705ce281406285ab1f8a235a2d5c2e513b5031617280c31436446414c8b690d2a2d92061c5630332174425b801709861af40a9800b018a030c7a187e30fd24324782886727fe204c43694830b5616bc39281eb28220f143cd876f08ea236c440851a940b2e449258b1d16860c4c1888309062a28145cb829922322e2c23a84d7039621b40a890f6940b1a545c949e9a4960b9c15789e91f8a28124f4c2af24960b9402489e9009212dc172847525162842502c5d1096e0b8c5938b5317164a2c0b08f4308f61f8c3f48bf31e0a204c2838b4a91af492c59c8049164d0db60c788d706da2814a18886d2496287459a902d24964e1482f8b22943b063c46b836d140a50c4436902d096e) (ReplayFast.packedGroup 6 0x946889826f216a126c333914923de1b64380822484931aa471f413d8bc21594291877121ea4d9c01c8f7680bf04ac80282510492017c0da81af27f604f4839405f825602cc594821321c6017a930c49b252d386639a919495df15840359212914f40b44538aee95a318f45684e118ca618e43228ace9b5338647178e311c2244ec6554d679b52359a92fc01f09d30064274525789762d34a064b8583122e12922c01b1dd62b62916c83f24aa4ae290ad20d0fc61f9c78487df1e2201128c7c017231e167a8f5c0ad22214626428929ea1ff144c26281612289396e0c08e5a819b403c91c8175019a43fa7bac1531ee9130e2e8801b09853dd685c87e326a939a60cc81531eea4d5272dc121148e4f442f78769041a0eac19c83db083d342e9358af69833109c5244ae580423062570d2d3094e478a56fceeb00dd2aee56c815b26d92ade0b88f30909739a43548e5a8f131e941b783f71096342a3a5c74b0d761d3a19dc2e306760c8a1ffc3e70f110fee1ff830107f52ad655a8adf156e16a45724ab595c22ad42d18aba95c316942d38ae088cf00c4241918900c214c47768466a39b504492a921e969712ac5a551c9890600c40314f858be63e123d0c3750f410fe619783f88093074402451c184de513a719c5d71c6546ce0b89278a34f032493042ed8dda0bb2067c567019d343e2b993888ec71d8c687519f805a53ca5eac66517a907ce07981f2974703145d14c35830a30d28b3c4cf22cd461e76f929c908712fc4214e3f9c7e00128a8c47d025d451693993af0fc64a9a8a1c47f251544ae24081210a0e503a88dc4ad024205f428391ab1af6170a87bc571037a41c2866c0e1001e491284dc25d2842096a82ac47520a9418e0908e838a0e453a71fce3f0d3a38247415057816205ac796504f819205c42b88193029140ee25d801f24be4d4262ec0b118b940ae2d28c1e9fcf009c3bc84cf1f8b1a3c34482830c2e473271fd43d1c7d3e6626280691e1220bc004921e9f2f01948b9821701bd3e1620c91c89e9f219c9e24f01885a523a77fc1bf06c24d1277dcf3f1b853bae3f187e710b6214c2cf863108853ba61268bea9d0311e40024e3d8a0e012a702c0a1215135260b8807e98cf02b44a54b4d90da2d344354ad795ae52e2631c0a50051215e11f885110ad31760be8f2c98af55540144c1f800a307c34e8e8098a3005c9164be789a62f9a625cff31ff24a5260fd43d1c1238f260dc21d01c5306625a8475234d305e238942297db0fd474247658eca213a5f3d1f10cca0a8c00884a9013a05148034bdf898e49c23b2c85b2361033601c80cd08c603f43b24bdd88e24e2a5eac27128a52f4e243805e979b1cf43a28e84979309d41304bc784da099c7344bbb9f324d2a5dad2d30fc52eb624c8495261e4df49a54ba1832605441064b9b87be09825cbc3e505512e4e00d919f08892e460238f1123d52e2e2b581750b2d2e1ea45816124b6224400087ed250d2e1613c85c286bf15d41af43a187423c1a46ec0ab053223725bfc4cf0d192dd601480b896e7527c82b4b658ae210d4a1d4b4d900a3c2409a4b49803610ac033856116912d2e286944a969320bc3f18ad8968b06ac8664b43802e432456c4b39837a1702599c4cf20552cbe2f59142964f139c591c121281d2c86213842314652c7e78093de8c1f00643078442963b056c7a14afd83d60dbc7384af7832a20fa57ac0730fd61fa47e18f2715df454433a43a1831a03241d09238901705f40568ee882cf0bac0b3880b10490fe60eb83f885db0ca41764aeb8a864b6a574c43309564aaa04cc09b07ca026256cc15b00dd2b5e23a84b525152b5600f940a957b03145fb4a9187ba0f5c39b4a8f85ca103c13d8c52951b0a0c545c2e5150f09bc12d4a858d520612541c037099a1192523c181024240ba51ac17d1431289e17182e7023a555a50cc2e305ce3e12492c57105ca0b9c4924a11899e413a502c2e305ce2f7a4edc16f15091c9608e9514830b031417182e7030a2cd43928b6502fa3c92392c725180a061459a86cf03a61adc5e646cfa49600a20c2c725180a031401f847b030a2d9450286cf13b612e425b8c631f0e31724edc18516ca1c946028a05018a00fc23d86cf0156276c0a892bf219221b49a88a11036607c462e85c90ed23142508c18516ca1c946028a05018a00fc23d86cf06260c44184831522461a748d94a05979a00a45028b7f0fc612ec44f954493b700fc3928c05030a2d9423d86cf018a43b417282e3081e09ec1dc418594222f340c282af16fd06160628a11179a02c43928c050976007c50c884f10b2214c78487e110de022c99893510326040c2e38213041a106c0c289da943303143928c0525aa139c0be932694231c94602801908f60b8c155802916fe12ec00f889f011a1fc43f988510fbe110c981860320c5282e924803c940b2d9480182650895227e1418285113d1c9606281210e49236e17282e711b527d631c86531415276e63385d518a124960d5814e91b705b40a3489f85ca401c63140c58d6e0312440c3ef12991636041845589364292225c31306220b9412d82610cca0aa21b6ca19144e0dd4519418f817a42a209cc6d70d920b8c13e8adb0c2a0892062c18f018a04e444041d388f204ba09cc1390d522dfa0e0c2e505c612b4139825b0106)))) (q (q (ReplayFast.packedGroup 6 0x501c12f431f8676299a12fc31f00a6081c21187c102a229d404980db1402097c24d8a2b0109097e0498a7504be28ae10e8053063e081c21187c3042e152c9794a0182a2342420b82628e5312549ec431f82a229041ed8a750126036c0909407063e34249308262863f024c52083db00a6048453a81c90e522a2488c812502a2501c06d8599152e292405e831f010201fc53c821d1456182c5008a44945738fc71481551bd528065158a01149e0dec0ea8d66952f49dca354a89824a054406d87290b32024c52083db280e04840298a89092e12b45248029007a50ca544c1510b32020404280bd043a51ac0148a499512292470781551b992a267368dc302ae380a394d07b0df6024c3b38729214929260b1815d1b550c7e0a8831f149129f664c8c7302b2330a53cc49509321702520c053148129d6029833d07b21cd23cac79515651e365528aa70f1a2aa2537c2892772098a4fac03b099654aa48bc4970946165a20bc49b2ac1101e4198004847716a418141478f861662029c09301b60cf417180530e163d9c2a7854d01b2101c20d84170f7e1664068875d13ea3cb411d8d09029a051c24f90f08477245c537891d0c7a08ec54b49178caa18ec48b823b14e927d619e80530dea1c2c1718f67082e101c3ae82cd0442024c2a7853b0a9a036420d87bf0f72036c2cc80d1024a27d42fe823b14db10cc30a49f5858e0b343ae823d0d16488c01a8a3b028e16fc05b85c3049227d41488a5114c7530c6648e9494a32a6c544837914f927d67038a6314a227d2531ce071992294431e8ac494a329440b181550ba237a2528cda90b921a7471540538126014c16382cd04b5293652686530c7229d2526ca770c7a2ab251dc3db147528262df8291183d27d658b837b15f51906320863f0cae29d2320ca6f0c822a5a0e4c70d07ba41e2029c9f503920b4c53c821d1412014a525c0d10c0a50cc506c4350c5527d602981c9149627d2029c1c900a6292c5068a6294970f64387823920f1283602981c9067a0b8c5258a0d0c7a2942525c70f05263cba51dc1470389117e2fe823b08be18aa029c09300a6096a321ca9914ee190c5564053839229e419e82e3043a27249798a630e1e08eca19805308be18ac316803d0cc2134ca9e41c994f20b3c10d8a4d059e093455080db0126086c16182c9039229e4525865111f628ec536943294970b3c10d8a7914952a8610d82cf14f20cf417184051dfa292a53cc093246e0b0c164825a8c8f132c34784a723b241ba19dc6310c8e191458841c9849a03640688245086611340258481092a12642a58015029a00f4a52809d06763ffc0e44a6d88be1222532c6030c8a2992535caa114da29e41bc8a6a954316fc6888ab507160ddc561464d94de193454c4a6794ce18ec3288b1894cf2c3431c8b0a828f44040a34a65928619244e44a639c223bbc5688b1894830cf439ac121083908ee11d9432868700d4a78431f8afe15f452041e983d20c7c31e865516150c7e0f48ac70c762b3a0f4c6310c92191c5644093867a0f5c090841d04de024c66282892169024e19e83d70242107417f80d9063e036c17181e904360d0c0e6828d2642444c04984a528650d0e1eb81210686298c2f3873494c70cf41eb8121083a0bfc06c831f05c641e482582892552444c33395428e6b036c1eb8121067a107406c831f028a298c39a834294c743cc9308ffd22260a340e647358e161c3417f8a6283d310741378e090686088416782c3048a3bf43ae8f2d22264fec385870d094219640f487c524c21d9a0f4c19306860fac08185c70f82152c2f685e708c21cd453281e916ee2e9a0f4ca6500ce1cd40f4880d14ce317c62a941b1839299e39a869528562a8c62c4a6596ce1a545b5431f94ca0cf41eb8121083a09bc14490b5063e4aca532c33d07ae048420e8343020641e466292b301b2403c79e826f09461264253857104ba50cc91d828d0586007488386030e6a29942e387c115422d8c5a38b5f169e2d045b3819f0e8a299a5b1cb63174e48845be4b6396c648845bbcbb115462e725b1cb8316ee2a8e136874515012a8639a8c1f16c6313462f8a6984da1d1457a4a658e1a1c2c3618a638ece1f1239ac735168e2d7c0b18b4e8e6b1cd45f4815f174d1cd60b0816517390c7e18f82ff05c63cf425187350ae6298ca1986d9043a08eca344a638946129ca19823704b90a461488a63154216a45544a638b4e1694551429194ca298c2d18a68812f00d41488096949327bc521857b14914bae96d8e4b0d2e390a96dc6b125931a6474c52a987ae07d40e694bd2a7d08ce11980148ec708c404a8b96814302843b152a780321314906806f25471f9c3ef87e31e124d8a91fc195217248fa94fc19f0abe12ec2eb87f1112a5164047529d80024732881c0272811410639e90408aeb118423185fd04761b648d785750cc6440a94bc1bd2231422e257908aa52b318c05e42498492001293cc0290175454e00d915315b145162629144a4e701a4784882f0116157497551e9803647a490f52718a1a5492935c63d1e393f1601384c11f89420e9448161210528a625d8195146e022c0058a290fe1499e0cf8bdea1c712ec42788531e12216c4379073907e4d2c2d284d69e233c243ef8f111fd9401611d80148b1b09dc2c64f778a0e4d72380c2310551) (ReplayFast.packedGroup 6 0x2c663588184962f103c13d80ab05b1059e2bd81669623428407043a1895614341d04b0d87ae0f641314b0b9ad61aa46b44afb83124f22568c5030b392b3e2af873d240d183e25d885b0c1d2b260bb827f0b85094e18b830b04a52b1e12e82c529dd013e0278a9900291b061ed81cc8bf31b8c38f85f90d812b1625d808b24aa5032561c0190042011c31e944280bf121c2f4805e956b134c83790e8956705d42b5900f234e0732558c0c902e24622556c47b10b6558a555c7b90f05016e390805a955306849a385631e052a9e2c59346954711b4427885325a621bc2e392b895432a6c68e826505562a8c55082f1170a545c7098aa5805202f2551c2ab15462e147094aa3805253bca8b824701792a865508aa3092e2a7a551c3571f6603c40c494fe9543098424d8a9f8312021254dc26b0d6e388254cd4ef018e53ea27dc0cb031a0be427d80e4952f42e44434a9586ae0aa2539c01921564c0a312ca731b59119601d862508c929ce53986b71b4d2a3e60b9302951b007c98187ef1e452a2601884851e1d2a16057951715b617fa53bc47b00322fba539ca731b5929d6237953294e7382434e8db294d709948b448278e8a46723e0c06928cd1b7e1eb87c10736108211dc6df0476209c3814a67868a3e3a026c04d017d298e1f2918285db0f94a7a410b85da3d8408546bf8ade16ea35dc6bb0d7e13ba528c141149f02540e343ab87561efc20f4a4b81d60764085410d81da0432524c0ed09b2146c7b1810c948b0e945f247498dca0bac41287d710f2235427786bf0e91290607080e305f20642504c1390f2227b45cf82e502c2054c5ff9239171127b61718a4713da2a3c09c879117fe2fdc6028735164a27b436a86c917b21d9c3a28121140a2d4400b826d02ca28240398c030fd224947938b890d2e527460585d5181e106c5974a2d9e122b523c8c791186928ae238937a90d3196c26388688f231e4409c89ed0dae1b2413e861529451e4639a8791165627b4a448b568f2327b406293bb0d2e1e445154a1d803e39ea39ac1390e6a27b209cc9ed0b5604e2505c1a7224528262af85c9233923767858ad48b5b1de4826413993da04e42d647858bce3f92345c153032a277a2d6c31308660c5417282e72626005424d8a0a827327b436b86d50d920c4c1888a09143a134c14c813901563e1c957862b0d1a1a2c24d87850836237416a821904f6112422687670383150c29e87cc827303140e08b2b018a0a642698139145a126c3478c271746304c3b586d325124464a0f84810fc6064c616935310ce173428985ac945b03149248c128383113c0e046d38da6157c6164a1d986a1aa434a8c3c941327b45168fa103830314609908f143a30f209cc13903822d5a4f0c2c5203d04e60628f9d141203145a988ab14122d4c4f08b1b02722d740628a2d85c60b9c999413994122d4c06281390b9244ac5b04139967e007c25d813909ae21ac7848a8d011904e601f8138945728745b44a09886628047e9844f06260c542d5803c94030a3454549ed950a2f024f5c1512319245e189830904a6541a2f2c4d10bca06cc80d43719e6a400a09cc0c506e202c409c41bb802e06ea414c5cd28b51e7e17182e71e491e4651a80c48e6b1b5c3648615049a546231fc63f13911b4e17282e70aba15849b58b8c8c9b288c1b48a2c879f16dc1f480fd0f0a1b4c294435587a603ac414433d803e12ec0388c512546472a19dc01f26690cd66ff8a011bf90a4600d8fa70889097e39b904a83d30f64163842483930f743dc8424828f009c8d840d1a3ba554a049c0291c91013605d804d013d014617c805080b70f3c1aa405386f6500a028c33d00a6014418b873480a3014c04980db067a0b8c0e48a7514820c6c1ed825f067603440a380d900a21bd47b3853b0f861efc2a781251412166412981e9043a016c32a8a6a83d3094c19a81e880a3097c06880d900a60144148405b94a20922028c34700a2016c10d845f09da192c490801489db247c00a445f923a0052148c0d904be29d406d845f0dfe0a4222fd2f308be0724029854b0f8a193222fc0db14ea097c06c86fb00a60a4422f834700a2016c525831e88bf036c53a8a410636097c06880d90df6072404982e3149a0cd67bd86468523072410d8a4d1ebe17f43148f6d086a132c3478a4b0936117c223414781b20a440a382031e65051e148805301b6108c19a87bf028d0cd6148825f00a6108c94883350bda085c3c84335852215dc12f805301b6171c2cc89171e664a44101821d042e4d3c3c587bf2866013419a8a730c8a29da19ac79f09da0cd43248aaa866b0cd49a044ed917a3dfc94a84ec8f3f194c54f4791954a194c538429185221bec06c84270f7e414412f80530f221e7c068825f14820c6c53a81c901b60b8c52686478c56191c314479f867a0154129479181b201fc10e89ed0c8a27aa148c0530522193609084228c831e7c3c88ab08523036c52080d9152e097c1ed81c900a6024c09283470c821bd42a7854d0a7616fc50482912216193410e8f6d010a294424a846114c5193653986551529190606d8a9705fe29143208f6d0c8728ac32646418c82190a522c54b0f8928ae515864f23bd28ae555865714e50cee06c833a940317342e48dfa8c9b193454a433b812629041ed940684bf29041ed809302a2)) (q (ReplayFast.packedGroup 6 0x1d9e21984350ece337c748847519a51d9e008919a8ec310cc21a92f529351d3e21987130e9b1adc74d47138872004421a871322663e4c47e86310c7223ec9f388fe8e2710cc21a8cdf29351bae273815101c11b9e34f8eda8dc350a476246c784862a32360ceab0c3a23f235dcf0b20051a4669e8c7b1ab244ec6ab4647887210cc21b8c0f18221d522fcc7df2139177637b86148a77006c133917b00e1146e268905c8a3302bc6a444f19e124262277c6ad0d42399a084c7f902110a3e147883889cb004c0a483a3029d0ff625e8027033e022c1e6d0d720d10eae1e68f4a87531acc42543a796d63d7c344438b88fe2b0a1bccd3319a6415474843778e1615421aacbc71d090c166a68d1302ae347a180c32f1eb20ff2178c3170ef618a2176c7270dde1ec43b042eb93da1e4409c8b9e85b70cdc370888284a7080c821422984ea0bc20fac72d0ecd04463788614821f2a84700410d8dba22fc38183051ef903ce016951a81df15c42688b3881d33d741fd40d389b2043443b84f080a703cc53380d3049207d43e18b090f7e2c543c580d3022203bc52e841100a62bc41d483a7072a2a7456e8af90afa19cc390874b11a2232c46987fd106a227402d8f4915822b9c2ee85a1147e025407481c7060204c47d640e98bba168436080bd01d2043a029c0ef00a629720fac7c3161203bc52e81df153a07d41d48af100a70ca402941f58f862c240778a5d03b22b041ed8a3f0f7e2c540698111068a10741668add0ce638fa069c36702220d140fa87bf162a034c5788375070e2be456e83d710461072069c1f50f7e2c541b38111068a034c20e83d715f20de412940d397ca07d45668a3f058e2b9c17187bf162a03cc38589a50506192431e8a3f161e2c4c16685fd15ba0e2c54e80dd01a64014323411181e6299c0778a5d147e07dc56080eb03fa2a740e887bf0826106c58a822915e20924088825395ba087410b8b0f0c922b32114c3290dce0e247b24111868a0e2c1bb8b1515f20f5c1d540ef845203bc578811700a103be2a68b0902222b3407787bf162a1b9c193853b0a8e2c1c58284d90af221ea077c0ef02222b34193854d16120d142a384210a762c141b38b070dda0bac412887927524d6454e857907622c52077c111159a0c9c2a68b0907b20f6c1eb8ae715822be411585470a7603bc5828b0728021c243f24111822207d60798a6682230d140888a3f00aa0b3c129841c82231efc58a81f50dce1e2c2a68b090a76151c5838b0509b215e4277887911a61d3c3d0867302222be2120c7bf14cd08a61018a3e83eb0d9c1c3837507122b7457c8a9d05920f5c4f14111872e2b72079c6f515e21bcc58286ef162a1b1438a871701e629740fa8aff02220d9c1ba838915f22a741eb92ad08422b040e880ef021507d637a8af101e6297419486f3160a1c5416d86f1161e1bbc58a824107024a4c40f88250fae3d1c43c83550a6a2c242bc87a70e9103ce3798b0501e62b043778b150a9a2c242bc853b160e1b6c077933a81e71c5438b86f515e21bcc58286db01e608a457f83db03ea1a44212836705d60c9c5f442298de62c1407986ef162a1bd457886f1161e0c941c086ea81e703cc29d8b0709b21bbc58a854d161215e438b86f1161e1bd457886db0d921c2c40f88250fae20d443c88d5275213ac54e84e504522b9c5be82ed162618dc56644e58e2a1bd457886ef162a0f6c1f08aff15f231443d042298e2a1bc458786f515e21bbc58a822915fe0e04628860b0e9508a634883670732302a088cc5915ce1bd457882db0de22c3c58a86e514ba0ca4175881f104a1f5c7a387d510f2235411483550a6a2c242bc81110d76182c3a6435594ba1b9427389a113462c1c2a9870909b203b4389851b26b2171c2fc84bd0abe476c2d742299e8e1bd4578832905b61b1c5ce8a4b16262c2429a8b070e1222d41aa844f045218aa120cf6715e20ca416d80ef0792075c62f8b050de614fc297871b16122c1c56687090b4a139458a83810f4e0fe47b5884904821f3a272c51906ce0dfc1b48a9d15f216442724c5f9ece042c57840ef81d603bc52e853b160d31667b38af10e160f641a28a670d921bcc3788b0518b22b341618231084a0c8c08f81d101d2042c52e4c598c922c3a628c34b0a9a3d5c58487a7162929160a083e11489305e2f98f6698173d2457c49e383f6410a411c2cd147d1d1e1a082c90839014e3c583670f861efc5848b150dce014c56e867318162a741cc8af90e421d1c4f188d080a71b9c1b383ad072e2a7457c857d00a6234441193f8981715f49864c03878e0fda5f7c339074e10725f4cacd17cb0b3c51f48839ef20baa28ec6f314cd0c1e3848307110614725e0d163013d075609981d50c492ec600980de973b1c1c5ce4ba78d8a299a5cec22f06a92e2619c83a7083d2df6387823906452dde7d594c096d71a2411c868e8cf7181431546798abe12ec03485d7253e4b7c33d8679011e4f942d74b699c1200a25b3c28f1b9120e633290071b9220e209ed2e902792d765ae8c9685db08c41764b6380364de25b0d0ef09f645222cec5690e5616725afc2f904ea4e6a5aec6a919392d4e2f893ee8a03121431193b089eb1404a5784f50ea92d4613a9012969f11c40974b479b8e498a5a0c7110e1e118259fd3bb1c7d2c6e9bc8f0b1e45) (q (ReplayFast.packedGroup 6 0x10e421b80a5024e2dbc5b687550946125c56843cf9f2623f2093c095024e139427384a3002650bc0b9839d01c9049e09383cf10ee2184132874d1bce2b5c3678ca089cb1d34132932d0fce214c9bf8877086a1b3c66f4127824e1d3443b86cf0e9a099499687e710a6139c9bf843519bd049e3a6801b04ca4cb43f387df079e004c04a8b1102064d6c2518497087210dc09384f3167a33c459d84e489e7004c04a8125162113963aa8f54824f04943a68265265a1fa4409886110ee0f3c00d87e70fbe040c9ad84f30b8e127425181530b9a13947fe87e31e0a12940088117024e191c04f8193208a4562323cb3b217d13ce0a981030946004424e81e71cd2064c04f84e52002049459d8117024e42fa272c12519ed0f3e3a68095002610d41e784e509ce2c440928cde89cb218421a86471d7605843a6887704ca4cb43f48f27012a522c76084e51bba158427985d71d6913960de84e48c8f140c04a8439086e10d46108c230eaa128c24b8f54879f10d475a874d10ee021c43084350c8e3aec0b083cf0ecd191e21a82650e9a0254430930909ce4cb4864886d28223b046118c210c8d21de3a6809504ca128c24b8439086e10d443b8c211846363c75a84bb10f63aec3aa88831f6e171c7d24883886a21dc75a84790e9921ee21a88771b1e3ad443082650e9a4cb4864886d08f2503243bc87704ca1d3499687e710a621fc6d1487790c209943a6932d0fce214c3f18f090036025490b883f0326139443f8df489cb128c2724861874610d470d82650e9a4cb43f3885310fe38da424cea90d523a6a323c4970872004ca24450f886602946998c1107463854607849702c2054c4248ea11baa412c323850f1e0d212621980a51a660e8c70a84a5092e12740a8815320b63752360c4330d8120e6784885b29bd208e01391e8903f18e431e89428f4318c44c74713a602432c78a42b39f261a32082c2350c5d025604a871304ca04143fe826f1095041605283a3086610d468f8e1b1c2a1bac585801b1dd64cb204ac3a30e2609942198105012a385499687e310b61d3c1d184351c36129424e924b211e32c471c87a1288502563898105074602947428265086a057c03987e92192204c43683cf1096108c1f788f1017e207c35282b3012a24a441192b905463b1a411c4d503b2261402b890685670fbc4788011093a0aca40fc4330e2604141d180a504ca3a140af8073079e212c21183ef11e202fc3f48813002212743528eab05460ace04f895903260acc834893b09aa01644c243cf84ca01cc3f1885b094a10cc24e843524960f3c7488cd30092510c75587a18c2e43a21e7c43519be54cc1e78ad719f50f3e21a8ec4820b0e8c0528713094a10cc008849d086a34cc68f8d3d096a11b43d0924b009231ec6ac80191fe60a649a7809f21d21a3c30b83cf28862174430885f10a21f8443792d50886511495c91bd28221ba408281e3246626223d0c74f0e2702946a384331d360e8c71287130ffa212c09784331d3610d43d047fd9d0a02941d182ab07de108c05d88f08e2710cc74d802908663a6c0528d47086a492c66f95331db102961d180a51c4a1ff4389884b103e01dc13c8e8508460fbc48d816320f63b3a40fc497010a0624389884b014a3b641d18e251d0a108c1f7826912991c4e05287130ffa318c6cb84351d6a12940578ce919be0064139825d05060b1478687f110a248f23fec497010609cc24b8081010602941d18e2510964f8c47883ef265d1fe600c84351d8a129424e8a8f151a3b9a3ebc7f123121fca3ead251130d1e9e49f865313911c4e05284331d35183e03b8260814b1adc425849708661e9c05288ad247602bc307818b02e21f52307c7131d0a1adc4258497247622b405780a50f4e10d43fc87d70ffa05c466f940d10de1f7c436885110d612ec5a68ddd0c1e32823fec5d702a2368c6c790b3259a05c44368d63205a4b823fcc6b71096125c0c5923a8faf1aa477147d59d52334c6c28ea1144a37523e7c4a504c1029624b8011093a029404d808301020afc12a827f11e223b4742836f1202062c21347a7874638dc1d186b71096457434b8e388e27062424b93c88dd70e8c21984351c3611b470a43a38746212c35b900a87470e8c3a68713086a02c405980ab1a8e337c63d8d070f4e0064221860b1aad0e8e21a8713074602cc3e780870e9a337c0974637a41a463c31b913487471f3c3a6801b0e261294251884b0faa130401386eb0fae05440ff81ef257e48443f18f091e1a43041418edb200e09741d1916f094612746f390c30342170476a47d78dd61f5c3e787d5004e1304425874d00361294251849d00261fe495f92110fc6064c78481491e1a43046f382831db60684803825d1daa17a42e093e1041d1fe637587f9000a311462487d7002620748fd8ecf2096056c1af8de68ff31bac0098165103a3b3a375c7d70faa212c3e7874d00261f94375846d00361104984884f05624bea3f2c46d00362b7a3ebc06d0f9e021c99c87128fab10d43a78eb48f9f1d3438987cf1b2e02ac5b486e78dce212a3e7c7130e9e02ac704869d1b491d9e42580290d62368a3a7c6b710951d363a784330e9a212a3a7c4331d361a747048eaa8e2710cc3898e9b0ece526c3a7884b002243ea3d3c4351a7a128c24e90e31546354a3d0c46f1d69) (ReplayFast.packedGroup 6 0x7a405b809f174e268a1d1c01113410e6629f886127ce0b3c164c8fb11e610f447a42018082147404a8201074606ac02083450652292c0e483dd08420b2413d93e727410b2643080950f4625644d442018a9e150c04a82011ece1e8c4b7420185d21d3a0fdc54f03f501060938095008208020fdc54301c50106469812703f625a40208549130901060938535131214fc4c38861087a26349f3874d12761534193890700822922103c1a10c4908169ac8879104907ee7b388d28357049c0d5809503f608063d1898a83f7049c0d589c30356049c3c7853f040a244a0d5c78f0356080429f8013040e03820d5c78f0652128c21b849d086a06ac18c831107ba0f6c1eb825f080227144c189370b821bd4294897713760dd481541ab83561e3c1a2841f094a07ec1308399094a1d9c45a41fb83561e3c1a2841f075a2e2445a41ab835602541948a4b080a1e3c1a28011002607ec5558787059229bc66242c98946127415fc1af256907ee25288a9057e098c0d5c0950652292c2078861094610cc0088013086a430c7ad83e3168a06ac4548149059a0b240fd805d13c612241d14a4b8f4627124f1c9e30e821cfc67684711d6d278e71f80050e7a11b423d8cd6938707fc478478f8f1e1e7404a494587ae0ce41ca841e8f1f02540938991128a10a2194c09506521e3a4a2c20911fd244e00980e084bf1294251831b07ae097a3c7c7930f1e2752194c76b012a278c4e1853f1496289452e897510c210d429a85490a9a26e44cf8913087a0ca44e593e71ed2251422889d0944b14fc1718a2494bb1e3c04a4451808211445244a4b8f1e26c24e1c78f0f32270a51fcf6701c5289638584a50946004c2a686f520961cdc1eb92b101c1278e09380950f1e264a46ac9b1087a272a093c12713c610d446a93e71ed2251431e89d091ab278c4308095139623542a4899f087a14fc4d849cd934a273421e89b293c71e9404a4953886610d497a495192a610f44a8495d92be10f44ae492d926610f449649a387d250624d0c54d00c5256621e89bc9253004c072854701bd246e37785838b0618d246ac7a50f5e270a13cc2792185081610288f091a70c1404a48d1887210cc7c648cb887210cc08840a58f5e0292093c127012922fe21c8a6c916b025400980df01ca081c2a3842887b3129424e83d92a7122763378952910705c40b9817508424fb41eb949e9103125c04082cd010921ee00880610406018a43bc0eb0215218604a84330ff9193e4a2899f0c9e272a3d3ca650f4d0bee17d821e8ffb1a9c3598e968ff30b1c8894767872a09823a7c01301c51d364c98095086a0c147b487a3131e262c228853513110e6e20f839b075e098232bc64f0cae2722375c439086a271c7c9893e8dc3153429f80e28c7f273c32289c68c6b1c34393904a8c6718cc31f89988c6718d431946c1886610d402c84888d2310cc21a8e4b0c3a3902323c54f00b918ce319899c8b070c243648f8e8a1f2674278c6531279139625284a3068a2a442104429885227043ce89c288531e8c3d489d48747265c3d1899e86f327b455e4305824e264c3ce8990824f1eac3d289d4814b1eac4e040958866029404a8d33024e0e8c70a843506f23a140af830486f310cc04a8127014a10d4287830586f23a6a04ac0a5012a0c146ab4095824e1394425843519be0c14214809519f6090c0dd87f91dce40546d144e5803610d40938cdf060a10a41d18ed919f638dc82a918702be2144a8f8e84860b049c21a84e509e20c1466f9532860b10a409380950866334c23b83050b06253a182c4f10852139404a84a5087210d41368e8527422d9c56383048b0710cc21a8127091113ce0cf921089e3139404a88a9086602946998127086a1a42272c429024e0294219884b09ca34cc7a28c7a89cb1d34093843519be50a44254429824e029421984351a7a3a4466f8ec50dc254cc4254127886a049c1aacec50d523ad2182cf930d81049e0528433024e34cc36784e4824f0c14214812724961392093c355024d1396219812508520c1404a843900261ff44258f410c2a4372214c3051d0a02941d18d1f085205646da81651a5638b2214c0a50746347c27284331c2a1f9421443058746004c18284f1227e38b2278c4e5014a0e8c1828d1f0dd610cc70a8bb3018a191c312924508531b3c6b6430589ca0e8c05280c50866004c2148d3316de13c46a685d7259a21b40928647205a344c18285610b06139c52044f1802644fa214c013227e13942148edf00360e8c0628c5b0c8e37b490b86cf1b3910a627284b50746031421980131822143c3238dd5227e3a842b084290002000c51b8d8524961d3a214c5d700ce10cc214806f233a1f8c417866b1d51139604a80a5074610cc6a38e9b09e2212c272927911cd049e42580950746049c74244f1814a351c2198e9b012a12949258d9709e64cb427887e289e702946a384331d360e8c712801b2496365c90b8de7188a31242798647802604940b9835f23f6412a279c0a51a8e3a141368ed889cb09ac76c41278846220204ac127014a13946a684351a7a0e8c68f874d012a004c2798d47259a2c444378103024a1f7ca228c7a89e7139c3a68127014a13946a684351a7a2dbc5b683a31a3e02546a385d7259a1424436904b205a0d7c68983052505139604a818d012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50f216cc10511e2018421c8433086e123c12486d906d21cb447641a3892e22b406dc10500c210e4219843701b60aac47883fb0e161bbc3c980950f62240c1bc83cb0db21d4c38e872d11da22d4475876103460b623b0c24d0ec10fee009801127d6041447882ab00c223fc3d68095065623ac17186fb0c6a1f2a195c10511e223fc19887ad00c20cac4628f6f1dea22c447188ed148a23840f0837f07f52116002884507f522d61b488b1000a211671f88450d2e4fca06dc10501b623c20b3c1f504c1036e06d806102ce0edc12480db02ce22d403083b711da1cb40fa908d0dde23ec32288fe91cb23b412a82b511d122d60b3836911d6085c0d1c21d11ca192447d4167820a1e4c04a917f00c210e421984370346123c3a988b50df607d40b348b58f2622d44658224916b068c082809500c210cc24787cb0c6a1bdc11240a5814a262c3d489908f271d6447c41a38572239a0b3c24911ce0dac47640db8026036c8fd8167020a036c45a821517460184251849d0c6a23e447089030f26068c7fe8ba88f2710e421b87530f261b620b3c8f90eb2025206dc0db020a004400988f111c24fac0f0816714322e8a0b3c01300224fac0b38759012a041447888e103c201842518439086e12743a986351ffa240c0d1812117511d6608287af11e1059e08288f100c21d6437780950f5a23fa06dc10500c2128c008801311e604c4a4091d711e223849f581e101b623ac192837f12021b6c37c816711e92406009801127d601842518439086e127431a86d912063ff40d18c1e81b7004c00893eb00c2128c21c8437093a036c37d88f50c6a1b642bd89031ffa068c62648f3824234244704881802641b23c9c4a300261cb43a8814d1a11191e3cc87931381017602e876088071be431a439b887210dc46f87a70e1e090437b8f5285671e4c3d489c4848310e421a87c70c4d0416030824107ba0acc393870d020a08fc21c843707361b6437b86ef0f4d0e6e430806106121e4415582b7083e0ebc47342418566025403089030f26090447f42b3820a01843df865311fd068e3238880820b018447282b30806041448188fd07361efc0d1439b80c202543c98f8311fd0ace47287c707b20acc1a08061094a1ed41cd42b3894a10e424e843505860aca412c6811049191e2d085a30e0623da04dc85b26f5018604d806111fd026e04d864691bf207c4a08653139d0c9e193881f1281230e4e5897107022632440c5a711c51f1e2528011093a004c21a8b6b0cf61a22030c09b00c11e267c9863e8de718e44aa44ed8022004c33784ec879f25341c08948813710e421a809b119623fc31c83ce878f1c2c38687c68137026c11888fb078e18c447e463f8c7e19fe318863913910f1e21c8a0c81371274252809b0d1e041447e863111f6232c0d1c63911fd026e480804101361ee447f81a3094a10e424e84350565068e3798105887210d4082409b9202010444084a50022127400988f111d20ad404d81a3078e014c3db868d11fa4fac33f8e590ba239921e3c8e9056a0f1c2528439093a10d447f82b3066246d4476878911f63bb4379c63911f9068e440843311e20ad424780410e1a10e421b81a28137220421988e911e20ad4247890100821c3421c84370136068e3bc87750db2179c47882b50082220425184970022004c3e693eb00a61bcc47e859511ea19fc2bc8e60813723a447882b500821274008809b1102129425184970026068c46193eb00a61a3447e91b50cfe23b472c8e6506de1724124874f1cc1230e2f9804083472c2c4408dff086637dc21a8df90946125c00880131bf611b447981a30f9a4fac2a185950669068e21a8df9086637dc23688f30f16171c3db853d0a9648b447f88f511be068c4614703886e10d407e8528866f0cdc38149139d1e11cc74c49078c661bac4cd864b139d234e118945c916b004400988f127d6078c46f48a984622e5a093c1270082264a194c0410652276244ec671113a255a338c6730ce2272a440c761049a191c47f80618ec2004403046478ca62392030c64700c121e62d289ba904b19fc4e947a38cfa25823c7c38106de259a3c3c98107a225ca3b3c63d138d0c9e329832687331e7c1cc476388e2461a12fc3dd04bd13be35c84ee8e9f061c5a9434383de294214dc29b06851d362438f768a03006c221437b8996140202dc37b00b507261a281c88a3b178468b44e5858a1d8a1bcc79106f10906377824088cb132c232440387ba100a247c791176d010639c804088a30dd45174405a2fe431a1dec01926c90e8e2608fe6873302cc8f242c993b60ef20d5c479091d04662169478813f289c08c4053887210d47c94041812a1e7402080950652014c04f83dd03560b24212830d06820c9e21c8435103e18ac4e742c980a623fc16480410403129410042c980a6010416482c711fd0b260298041012a0ca404f83dd0356109421a84391de6273c1a0881e84030b3412e409f8f3a275a029c2010a7e01041a2870b03560ca4430805309ca108418883dd20961bc42a489cc80a708042a482010a7e01041948861086a027c5128053139a26cc4bb93e71ed214d42a6894713a626ec48a832708a1027e02083450356072404f81891101027e0d5804104020d140e4886107320e8c29f809f11960b2204fc1ab00820d141008011093a) (ReplayFast.packedGroup 6 0x129430741e183c2078e494804c83c3016c219843525ea078436780112111078624b80850022049410b806283af381c00241d591a2087a026c04d00b60904328863b139d068e18483110345046e00d9200821b191c15989d6814b02943e58094820b10e421a86570c66241c3758f930c96250a074c0e9138a21e449b40e981d224c42d1892e81d3169c2d489b4809b016c02680e90209036e06d890a81d30434074804d087210d47c9831e81d3013407481d7005210a404a87cd07ba016c2518011002610d4a61923100c621ec44e904302360eb41cb814d1476193c30584ed137a24cc0ea897e83af03a421480950f9a013402d805d086a0b340eb410d81d2016c0f4810d009a03a402d805d002210d42a081df00c60b2c0eb41df92a6016a0eec1dd08e211b467241dd99b611ec758410d8f761e2c02d804d01d2017421a81df0a8217cc01480bd007e04340ee866f2461077632289d4821b272c4c689c9121e247c198838503ba04320efc05d03fe016c02680e9086a49e403b81d7913a48c2074c04d00b603a420181058ca20412026c05b0ca20132074c05b086a52ea026c04d01b21e4407480950f221abc61a40e98f6a264415d82b90569013602d805d094610e421b81e305d201341008127060a08ec1b380e903c226444ea89af064a1bf47a68981077607fc2a089110bce11441fc8255285e24d4527896281d3016c026820101d219444c840e983c6016c02682010476077c18282d90ca20c94376836701d224447ae805d04aa0fdc4b183c9126a16c40f940e9864a1bb4174805d252620843a480e90f0e211c2bf81d704aa248449a89630b620d0a16cc05b05760ae432882b592aa08644a14255856a300a11dc05b03c6013411d81df04020ba43288991070210d4132860300ba004c002846d08f632fc12a89af05221504694807701bd095600984e710f908ee02d81e3009a08040ef82091c7e0784339895484130ba41c383ce84031eec0f4c04103bd013602d804d03bf19444ea404d80b6013432889c0809b10a404a87cd07ba12740f1805b00ba004426a81e103be00141c48375070e24844c0895503fa01dc3998255059a1d1c05f92ad009a018a0efc4d5085202543e684a3092e10d4208841303d20eb42cd89210afa3ab470e847103be3384092891083d3017424b8a9f24f1078e468897303c3194402d413380c608f440c40d98dee18d2030c92b0e06265202dc05b130a07a44cb805d094a12743d78061134a0f2c06c82bb056a0ae449e895b129e014c11d8255042e1a244bd896b09ca1c8c16c832512561dbc0ed88d881b307a44cb805b130a1ebc04a80610f921f2c37789a5079645fc21c84370f221d4c36c871d0e5a25ec45a896b0266266406c884505b2080206cc011002607840f1845f01b22422099c6ef117d018602d81e9132e26143d7809500c21f34088c439086604444cc81330403192449e413380a618c44cd40618266016c4c281e9132e1ebc04a87b100c218d2099c1e9132e016c4c287af012a1ec44ce879105760b6a02dc1e9132e0174008801300b6043c10483dd0f6a025410082e506121e444bd8425083e1ae40fb81fd11b62e34495813308bd0b6e195893c84a7017424b83b1075e104c04292788413016c4d281e9132e1e6404a87bf0412143a11dc439086a19dc33e8ef1133508263cc80950f7e0dfa087c10f00b908063da8635012a1bbc3d4899c80b7017402d810f858e080202dc20900b6256c4cf80410f72267421a84391de618e44cd405b86d2267c02082090f72267436e83dd0f160174087825312120cdc45d883500b61074186834104760c9a02dc05d0946004400981f703fa24ac22f814900b6430c4bd423b887210dc21a830f061a14a43bc862e821f267c02082090f72267436e81e907ba1e2c4cb8367082608ec484833705b622f44a788930ce6043c1588e570bae1d2a11dc99f008208243dc823a86d3267c02082090f7207a41b4823b8476143a100c20100b90da64cf80410f72156216dc36717de0b6c4b5423b80ba0b3c02a82031549082611d8209127908ee4cf804103d208ec3e242d986d20dac4b58217129d07a60f482d906ff2674195c439086a18e47c9899a85b307a411dc0531336232c318899883d324f4278899d03d2267c02087b70413090431e899a83d313c44ce805d094a1ef404a891b134a1e6c4c28209068a07a436f826283471e441558424820b26bc4ce843d1391036e484843d121d018621c84350d921bdc3c4839a80bb036c04a805d020a004c03088f10f561b8447f406180c20b8c37d863501b6025408288f10f36240a06dc1a30c72036a0d1c05d00c21ef447f40db80ba01843d9824111f9017608288f10022004c9f5875900ba018416c859111ea10e421b80950eae1d4406d88eb064a068c1b488ed05ca29147a686d911c6240c388870b11ee08ec47f41a380c201743a887570eb610cc0d142d980ba01842518497086623842cb86f90f2602543ad875101b623ac1bf81a392022f6471f94270f21036e030805d0ea21d5c21c843705c61b6406d85032639036e251849701b220da02ec0db0346004c00893eb020a23c424b808301021ebc04a917f05b223ac06c821700b90b6608288f100c2125c0418081076e0fec19586ef05b10fee0308497010602041db88e506d2)) (q (ReplayFast.packedGroup 6 0x194c16d423b808210cc3548ea281bb07cc4cb810d01b6412c1048041086606b411d80dd0b921a7475240dd821a07cc06d904b047610cc1048997133e15f448e80dd0082218402e8e950b9a38340fe816902fe26143e490c30f1e001211dc04110c2068c3ba952c8413010421985031d26010421981ad04071a7474f41f3886a010421981f304033a1c3548e8c83ff13544e041f380ba10e4219843503fe151c97a805503e606b43138aca83e70434020843303fe10d497a812b157a151c0f9904a83ff10cc21a92f508e610e42198f39086601045fb810d0a12412c008806303fe100c74b87c7008210cc34a8e9883ff010402e84331d2e227416592eb035b01040d6886083e71bf408241ad8ee61f1a099c19f0cf104360208433086a2fd4086847317f5043602084a508661274387870d260a266c4d2867d1819036e0208433009b2fdc55e8b1913d9010602e8041009a043402c80da821b077c0864127858a06b204ac5c92459016e25a92b92252115a026c0950266016c02685490f4d0136020804d024e0f1c04a8439086a1f343e4871502ce18ac31383130ee6412a0b3c1f302cd04ce020846b01b50256099810d00820134093809500ba004c3e6854b0d82306c0ea41f9935e15e44ea4133808201340938715117d0256020804d024e070406d404d821a04cc04a804d087210cc79c41338a860132086c04101b5029602e8013014a07fa070cf4d04c5013602e84a50ff20132028c3dd068a1ee4210404d80a2038402683dd0022004c21a8fb1083a0c341a0813280a31294009810d022e01441df80e481c301740fe801304060382026c04100ba0ca40fc87c3009a1b0412088de83ff004c071810d20c907e602080db00ba10cc21a81f900ae12220fcc04103f21f1419441f98082004c074c0e30e16017425284a300260b8c37a904b0e6e0e5407081fd01d1059e3b3893e821b004c7f540e9868a0174009951501c61bd445f825f083a0b3c1668220814b07f40704095887210d431f8f930f4d014e21c84330bb901060b38053021a0294087804100ba077c02c86ef012a054423588bf048214dc074913503e71924318894081d3017402c822100ee1b3c25280e9262649e2074c4a3093a16ec3e3846b00ba10d40f781f301d235446808d2524da34da087c2e50e5a0362086c10d012a01740fe804100b20b3c552410d812a0ec402e81fd02ce014c020810f08461efc93c8aa500ee043420e8339043d078664e8ced195a495c646409582ce014c02e84a503f202943fc8094821b017402c80a5087210d418b83d90c5e237a04ac16700a607e405284a5161a059c02981f9014a025412981e11102107204ac16700a601040098095021a150c2a780e083f3010402e8433002610d4244854300ae03820f0c433086a010402e81e1015a12220f0c04103c207ce02e8433086a02cc24441e1808201745ba805900ae014c12080410026237c2a180e082cf01040f0854902ce07a610b821d0f4d078e360805c82cf004c0b380410a9614f4070416783c21bec2c783b5094a059a0f0c0410a96004c29e80e283bf10cc21a84888393015c06f41ab80ba01643d340d98e161bbc8254053808201743608053035603643d341ab8022004c21a8313026719ec19340538dde1ec42c14041886a016c02686ef008252ec31a404180b610d4a6184a500221274020806300a61a2402d843503561a5491840418256010206dc0db00820174099812703be10d402d804d0e161c5421c843729761b6400881c903f2018c0ff94fb0eee1f2206dc04d0266049c02d81df0022010402e81c903f2018c0f7803f0f16004c080852f03c607840f4805b125a1f547b580da83c3078410c88d50faa230c1c0843d12d9078e02d8435009a010402e81c903de07e40088013020214bc099812703be018c05694b7007e1e2c10d8217125a1f5406d8f6b246209b44a841c98266077c020805b086a01340f18c171f121c2c37a8439086e0b8c36c84a50946072439b83e1002204ac03184970b36017405694b705f253ec10b93a724623a04136891902ca05642378dd8839304cc09381df002201040958063009a078c60b8f890e161bd421c843705c61b6402e80a7016612947a683e90ee61c0413141a3894612743ba85ba8267010402e8013040607f409980df0082102402e81f703fa080c026870b00b60044009843505c603842978101298653ec43d4133808201740fe8203009a3d9c5d84041809a016c02e8011086a04cc02081a304020ca409381f30392255c167806303ba232c3384201809a1bbc0d1813300221c6c03181de83e701741948127059a07220d1c133009a08040d181270dde07ca0d1c04d0a8e0104385805b087210dc0d186d911961bbc46a42018d8a07ce026834b02663e3a0f4c8cb009907860f08993041225a20f0c1e112ea0df44ab41e187060f3a099c04d0e1610d402d94bb087210dc38a86d92986078402e8433002248c430a81e903e61dcc3bb889d0c4e01dc93c82cb058204ca0f9c1e90872013402d84350e2a10cc30a92312986078402e80110f8e090444e81ab00ee209493c82cd05960b043e480630a8225720f4c43500b6530c02e8439009a1c54219861524621c2ca5d84370db2078400887b10e5a1f1c12081ab104a07a493c8f4b058a182c4af41e980ba) (q (ReplayFast.packedGroup 6 0x41a1bac507024a3f0403291730436038a1b4c1930506459a079c6111b8e0ca2008c01101e50d2e008851a868b00442ce434380222d1a1a0c01123010cde0088a628663004480c40f9802203e2119c011046503c600880f0865b0044a19432b8022529a194c01120450c9e008920a864b00447e9431f80221caa18cc0112555041e0088106861f004473a430980223c82182c01109510056008801485c3056c31242df9c6638b216dc19325c90b66141939e859f21744288500858b492c22e42bb84fe01fc126858d073e407a11dd18b093609cc28c823b05750b063c086928577004479882770b1a020c851849b04ba46541ef86c50da2436c30a8a92857353ec7c542b58b1646fa159d2c10bfd09861309509194509863588cac809f004482494ef0542013a12fd2552861095609294b084a742e443542418e821754843934884771b2c8ca42099c3209820ffd17922b107eea288be683f31c3c9b441f384fe4c2a0f4c4af24e1072627b91ce835706ac70481c883c721ac437885b0fbe49aca2141df80423c2442d932b2a6a510a0ead2471781072634e86a91c6907065528f32835b15942f1418fa03a063a0d5c6b703471aa4700416782ca41aa0a4c507236503b62ad80ed0ab1049e008915682231a1c1ff410f82d2501a006c2df05c20032086c1a1098a056c90840ed8dfa427a074c18b0ad6036a070c0190889037672380291ae9036e00880c90292469c8c081cc81b3009c2608a370006485a052c011200901de0a991bb15ed017602e81531f5d01767de862480af11cc31e859e80a700c4265848508c501061ae82628027098c1ce825c8023004c36d804100ba014c45f80a50022036412087c700ae271c0b386ab05961a4202bc0530c12004a008c0130db6004402b88bf0a8601da052c0130db6004402b88bf008221843dc87b1038201de009807713961ba44d8407780261b9437189aa80a7014c00986db00ae1c2c0208433180a06b48254053808210cc753843300821a7474b401380ae0104430807700261ec43df8053131a09043d0401380ae004402088610026029406d87b90a8603a206dc0771326015c3858011008221842518497087210cc21b84350a86152438a85370b2a261c4c587c9131213642bc8f4d0e1213ac7448bff17fa25e443a904b0e421f640d6861b0c4e263a052c0570a9e004203bc01100ee0cb419781e300ae00442a7890480ef01dc02b810f0022017425280db00b2029206dc057008221843d8824100a6059a06cc057021e1f3a03bc07705c6015c38586f520961c741f580110082218421c84370a9214dc3e481a3035a3d3400880570a86152429b80d90e1210e421a86270946125c2ca80410866036c74f8e8f18123a9428a851701ba172474c40dd937e25f4310861b1055036e00880570a86152429b80d90e1210e421a86270946125c2ca854f008210cc06d861d0c32187c5f88e8b1d1203744be890d13520f140768ef881bb010421984350b923a1a06dc4a3092e1654020843313a226fc4d686950af23a7206cc439086a189c25184970b2a010421989b9134e26d44db85791d12187474f40a5824e098a03bc01100ae004c0fd405780ae01dc0ea87a680ef078c008406188261f3202bc433086a004424480a504ca017402b815100ee1aa4008806108d6010421984351d1a34c403987e310b6167c6c0924b262e392202bc01100ba015c0f48bb0814b004402e806104ca010421980d91a5e036c02b8439002602947a0861481b307a4008805d002601dc0e480d881b701042198ccb086a01042198e87002211ac43084a30042400c3f1885b26f64ed422c84bd1d32144ca748e9481b3077c00840a583560042030c0610cfe207c10c86f280c319fc132801100ba1b040ea401181b602940f9806101b60104430805d094a128c2198011002610d438587150e32153429a87b70f7a412c97a82410f8e1cdc0318111021a08c427283df0ffd029e0b084f2814b10e421a86510c7619544e78f9312850186030804110c204140f980d903f21c5482580a50eee097c3e440a5887210d4030810503e6010443081f90e2a412c0d6862701b604442528437014a038408640a5887210d4030810503e60364020886103f21c5482581ad0c4e10cc06d80a70f92037402e82c70149029e0308105092e07cc06c804110c207e438a904b035a10d421980db25ea128c91a805d094a10e421b801100263d343ba81ff1032154c0318703058a053c38090a5014d07fe21a843301b64bd400882311e95037630a80dc83f3125c06d804110c20184251810503e6036491a8651008210cc0ff89c103f23a4a0f9c0db008210cc21a8bf308e62fda082c71106ed036606d81f32096036437b810483e710dc020886108721d4c24e80db00c2017425284a30866004400984350d8a1cb4393875125ea18543e3824101ba154c0318111021a08c427282c50b82053c29483190552438413b80a7814e2902088c041086610d4489410d904a1e8c4b240dd886a10cc97a805d00aa059a06dc11104a50186020886103e6018438a86fd133a19144cc406183e6018429f825280c304340f980db20960104219899701ba100c4d2820904763a542d185a700c108ee020825510c108260f9810d01b6412c0208861132e08242e4823b04ab068c2978253933a) (ReplayFast.packedGroup 6 0x6ac21a84b51cbe11cc8de886d21924244039451ba1ca3b8228bc507024a039a1afc35f234a51ea28acc0702a613b46e8401180224c921cac16502b63bec60f402f805e0e5428784350fca1adc2068e3f02b234ac6df43a98d6e0ea21cac395005d0f2678491e3107e127c1e44395872a06ac28786b7086a1f942368e5f248a05946df824908af04747ca4395886a0e5435b8456872b143c0178027086a00b4236801b1dbe473490b84b10729143e35b809289e736dc7ca8248886b1a7421a802d093913c63a8923489db13eca3d835f29f110d6704802d29f90d5e1a28b608203469c21a40f185f2199413a8bc904524e7c9cc8357264a0cdc86d8a9901e203e408044eb8d66355a272c02b2a060054a5e903489b346943bf86be89ab121c86740f389a603ca07ac66501e912a6283883c81eb134c07a44a58ac22042251c5ef222d12763548d54892f31e49258d04891f21340d681930a262eec41f445f896a1fc442e886d20e50b1667c8e67058a3a9a0cdd37f109e066c42c445b8be649a222cc5f321cd004e9928012851f02ac14743af88ba0eba22bce611dbe392a229c0b302562f4a147d12325763fe426981a7051d1146055927e888b133c570443d88ea20e43ed4439914238fa21bc45b0d1910d61a081cc88670bcc07143eb9d4e423c6c043cf8fc6133c0138f0910b6023441f828303261a348b290d48793064c8b743b182ca559a1d1c5071f010da60138f0910b602341b4883e8713129c50842dd87d606aa169c19d1b31024e0498d768583041c2d642b5899e0ca4332820885670abc64142938d525432129c2532861066e42d87e11585025601382b480b7062c79984af212d00b683d8473012a0abc04a802d00b6066c34e8e091b35066e542819b055e12b492081ab247605440b884b5237a21b440282dd10d6216c81685d7085a1aa46468b811ac21a7496194430ac20df4a6a861b0b0a1c7c37284d90cbd077e13f81890b85066e157869d1c12360a062c6b71c89025602d86b7084a1aa4a98404f95f6545c17c849b27324e7c852804f1529016e354809518ba06ac02d802d079248ec0b88deb15ee1fcc42f91031c123b8204ac05b086502067048e9e80b700b402d80950d52020204ac6a90d3a12d401784ad101606ac8de925710d63c247868283206205c48248df28103016c34e802d00fa3a9c603808102fa05c40d592571ba1020605784b50102125424d91e310d646f49a481ab0b8e04741cc821480b7009c34e8087096a025462e827d035603148de91cd24ae21ac42d934b0a26016c25691ab0b8605c435484ad079e37bc5ca8107229215b40e4405b98ba06ac92b869d1c12016a04ac087005a066c05e90a90129066e016817d22fa0256354802f8d6e3922016c1df012a1b3c01686a91b3100b604a81df0876113c013819b055602bc1bc869d18ba09f445681ab092a126c8e690dd024a43e4007802d005e3d048518f5f0c2a1b3419186a91dc23b7414982c0833710cc04ac1df0876025405782b2812b1aa404a40558312545c17c805501cd025604a81df0d9e1adc6bb409583be12d404a80af033606ac8de886b1e123c34141827d049a0b4a0cdc17d1cd5025601381df096a02540d591bd158a495c8e6886b03263c2434e8389284a066a1c4c1ab0d3a1b3c21d94250d620ec204ac69d02fa45c408e80ad00fe126c7cb833b0a7a08340c986a9245a02542ea86b71096398c1d18e668677047444790d285bb0b745b841df8d52077a0fbc69d1c1233ba0efc389086a113c0fb80c5035612d46768c5517ba1a74359941125723b847718edd0b8e133c3bc81df1b32318c14c8ff92582312c467904c83bf12d45ee92b90032008419d81df0fb610c21c4c43503ee1aa41c443cb9c12323a1c4c1ab096a46f45ee8389096a06ac8de8bdd0876021c1e5443583ee1aa425a81ab086646f45ee8029087632341e5c3cb004e473467941f783ee3174219c6b708531aa472f41f798ba00a40fb86b7084b1aa46bb4421984a39ba0fbc4b50d3a10445ee86b70d521acc95c94311cce398c42585c703ed107e3548cf8883b0a0c1f044118d6e100e3548cba87ff32040148cb287f74e9c94d43f984d2057454041f782fa0e8c3bc849b094e198c79b93c9117207dc82643f7893640c21f5c5c721bd0f86a80903087bf12b419343dd853a4c9419b83d981f2467a181c66528d908be2b894e8833b00a474e419b9b824a3c732405b804e016c6688dd308ea46148e68193251e3a9202dc5d7004e01a423692cd00b648b48e6886d10d61c1c0c9819b033a2144784885b1e1a4d2c1178303193e4a3c67a43cf99f236846f98021158a47340c9928f1dc90f2e2eb8c8d199e48b42368193251e07821d8c3b11b410f262568e9c878f134c19443c589560f121d7c3af199d0f162b28328877f12bc3328318870b0e1442583f304910eee1868330876f049406481731fb90ed6292919e8763009c2eb8ea708da48b48e6925703263b949478df2875f36049258e48873f452c92c938483f30a640fc439d8e0e1c24229439b89ce53521cbc4cf260e3ff21cacedd064e37aa1c4c2af19190cee73b81d906750c0e216801915ca4b54006919306050e1e08184e729610e161f78bec832f139c0cb437f82c6055c649437d80d63e8a1bbc0bb06eb121c1ba4107899e)))) (q (q (ReplayFast.packedGroup 6 0x141c281ed1bf500be18b8f5f18c100b635482b1005a061425a802f08ea10d404d81f71e86005c0cd84d72a9606ac0f190030406553472f409b830a00b421a80d10956424c28690ef0c22078c0d5809b02a2057c0a98e3f074253945ca827a83c7060409082d281a30ac46cc8435005e005c23a82cf035641540f194111c1603449ce8edc85a712ac2868c4f0bde4c74879834523dd0b3e35b8185056200bc6cc85371cbd0ade3598ee685631aa40178475096a10d494581ab005a026c0b282ad1c7d026e29f802f8d52026c0178db08137382404d42ad824212a2143c0cb002909ee2a584f4846750446794081855604e413d82f906be1844112405782b62d72016c6a9005a020402b81f7086a11d480182030443392434e8e091d4d080e15b82b11e2a1fbc78641f7886a008423a84b52065066e21a9003002e008423a8067096a10b4435886f1e12216c00687df1e1a20fc1ce8fed008a0ab411580eb07a60ccc416869d050d015e21a8081004211d425a9033005a020421a8f430336015c6c082031c7d015e0cd8081086a400c1328f43005a11d402b84b503ee1f6c42d937b0c2e0be45238d81030a06ac1f585150cc243aa0fbc08108ea39fc21a419b810210d4801802d1c9209943528d81202a3a9a016c6a9010211d421a819b010e04bc21a819b0fca05440438081002e11d4017802d096a02e40fb886d0ec60b7495c41f78102066c35b84350fca05440c2847500ae4324428932d0a022f44132860303ee38fc0af8159035636fc06492390ad60d849d38221046644320fbc435010211d442890c9265a099400b9168833702040fb853f086a066c71f845d0407057c87681aa83ef066c0408435040643240fb932c84071f7442e838a83ef38fc1338092833710d4040850f08ba066c42c88510fc21d8c3e881ab047e2c5a0cdc081086a005c23a951e8103066c040802f033b3824169419b805e02042a040fb89c614a2062c40f051a51045cc91c11b92092c25091ac810310d4040808708ba026e0178410810310d4236802f010254cc7048db081030ffc2a740578336020407d80570406382404080fb0336031402bc475086a12d402b87d114e61f6c318809a80af10d402b8649059d066e07d8475010210d40cd819d03ee09ec1ca8e7f087a0ebe3548ea6872b38240fbc0fb0a7e066c23a84b5086a4a2c0d586b709e5067621a808101f614fc0b2819b08ea12d494581ab004e0e545ed8bd70b9250c49b8886b1e2221ba07dc02f01f607dc0178cb90d6233b207dc081005e03ec0ce82d38d3a33420cec02f01f61adc7048cb281f710d43f280fb1e1220fc0c9802f08da49145ae8edf035605940a5824881f711b421a884f10d64dfc2bd92b8810310d40ce82ab06f20b4c1d784511afe30040409055040605440558ff522464aec7fc800f01f64432040c2d308a235fc0ce908f0101114621a83af08ea0b4c25a928b035614fc0b2815b08a235e42a68d5c88a310d40ce83af0a7e11d425a928b03560b4c29a80ab02b6054426b94310b8e0e5420784510422069c6e74535833a0ebc23a84b5086a4a2c0d5802110de1f7c7f6823f17310ebe169802f0d52333a169c19d05560de421a846d2a660b4c1d7853f08ba14d429bc0ab18aa10d434e8fcd1dc20994739453588da54cc00d81ab1c161d8c13d8668875f0b4c236819d086a54cc0178cec85a70b4c0cdc549086a14dc236819a85a710d4236819d2a660b4c0b285431c7d0b4e21a8edf035611b4a9982ab06f200bc95f90c910da50c41d7841519e5067616985351afe15fc0ce4535886a14d42be8165049115f629f82d3005e1502169c535086a15f42c182d30d62315c12481651ae50b4e2be8535086a0b4c0b28e3e8b0700bc2c183ff8d620ffa2c1c02f0a9d15f635482d3086a4afc864886d2572171c25a846d0fc6216c89a88cd09ce00bc76f81ab0242113c2448fcb0aa5153e0148c8c8a6b10d429a854f0afe15f40b081ab0d6213ce09084f28afb10d429a854f20aa15f22bfc6b11c8915f601786b11965153e29a802f00521ac41ff8d730a8614da29ac5350a9e031421a816102b606ac6c093d71ba115e61988bc08a9f14d41698543886a006c236802f096a3b7c0ad8543035609948b488590fc239fc5ae854d82423e520cdc57b0335152625a8bdd2571150e984857b1f6d14d629a802f086a415466745418d6e32ca29ac43508da2334273853510ca06aa29fd055086914de2368435257e1f8c3f387df155a44d229acedf05a514be14b851ba1b6049a279c16502b613ca239c2f902fe037a1adc4ab064d0b162438507219907261ad8736805f1aa434e802f055600fc21a852f058a146c017852f086a0aac01f82c508e6492c6d081c909aa06aa0e4c43501b237cc2eb802718ca061425a91cd09ae3b9443585711e12216c786934b0506144c0e482508a5f3824017445faa4e0c221eec50325f900be01786b71ccd00be01790e507b91116a368e3e87bb0f740178435088a23bc1d18e0a888b061429a8185086a05840ad81ab023a3e545ca80f087bb14bc35b847317a2061422282650cca428c1ee825c888b10d403987e3219221b422f93491cc6171c222453598aa03c2297c185005e10d435b8e671aee2f446d781ab0a5e05840af81531cbe09241d08dbe8a5f43940c28bd11b5e) (ReplayFast.packedGroup 6 0x137c01486ab1b260c3c6338ce5067600a46c9847d09510cee85382851dad03de09585f31f0a083410a840921b63e2c00a80f729f50c3e26f86ab1a86006c0148d93098a01a42af842b061e339400f810d1bc60cec76b842f0fe24324418932d0cb2099c222433b8036007c0868de303a230dc619866528da00140b2847d254d0c3e2af842b080a4afc3f195690f82378c32c91ed080a4afc3f18f091d62430476b923107910ae6095917102fa28d424a849b00fe0cec7cb853d0572419c7dd854b061e3e2a254c01f00321314046853710ae1fc21fdc7e710a621fa1a2c5f306890e8e262824e868b05a4106431f805a3ada16ec06307e90a1e018912506f61484143424f802e12a204cc6b70131080e9a98c29223107a68d383fa8397078c0c081ca81db120422484470c2603b2088c7cd02221f2a04cc6ab09be3b6404c820300fa296475884ad186a30e41278ecb09fe13c484585ed2292159c0f4424f9c42339425685cd15f6141c00291b31bc6538c406818f10b64e0c76b4203a236026207fc5f1030e104c03091d3264502663558d4309be03fc71080991f423ac41d1850b095630d461c801709fe424c9a6846b048606ec308938f1dae371c1e38d9281331aac26f8d4301fe388476580991d624ddc6728377005630d424380fb8a0e46440258499093603ea04ccd431d9638840b080990062120c34f8ed709964494289914509ca364a04cce210b9a350c0b08ce5017e4a243f187e91e12204c793942d2916364c27384cd006e3fec04c819320d2079c71f810311163fa2031c483150600c47a580630a0e3bb47e040ff8d563b6429584df0d563b646a180ff1d62080c6728405186a30e434f8ed70b62364c1a280f105b9080e34f91c308ee3b5c1328203202a364a07fc69f1dae093c07f8eca849f1a7c76b831f186a093a18fcd430d3e3b5c6728017063e364c00f810d20c6378a2c7c4cb090217cc92485070242119424d855b11821c642c7452b9d9630e461a8618874743946724345868a0e8c6f1440582ca056c71f84571bc503fe25580fe863f132c01b859a81db5264a6d80ec850f1d4c202424f8702093c178416782ca4e440b340618be21d6c03040ed899a00dc9a98a8315d614ac29885fd063e03b20e4c19f296503ee30986111e9604947fb8247002a086c14380f9018e03ec2cf85570bea1c2c3de87b70db207241914581a97a00521b1c3ef0b0105361b1814c80830a0c02046219112468230dc4c5014d137e30d84df0c3f1aa4731459ba9da228c1518d1b206a1dcc8e3836485e3121c265866506f6166c7f082f11fa1137e35b861a854f1aa430d40638062121c89285270a42132c5a080630a0a14c483791c9054e53ea031c48709962d0423292030936018c153858e863f0c7c29587c50e5e137c18241298bda04a230dd0271ca918662f8911681ff132c07f83288c2b12049a9460f898e493a2d3c5030b4d18260cf942d21ae0d7a2f1c47b1f6d176e3c583a88ba7237480145978e82165a2e7c16d20f9147e2158a1c89c7147c271419b82ae066a228c56108a113b649384ec856b0c9c15a405d80da01722dbc1691105138e26884e28ad313243c242c5824a0b12278c56909e10a3e455828e8413129c10442bb815e0aea2d8c32b1b5d0b0e16188d2867b005c19e45ad836e4eca2d4c4770c6d169ea4c90608b4709c4563438580d221a2128ca8b04a10d061c28eaf098a361a0e7c341039d167e06880e681f7154c9cb80fb01c5165e0b2919c8a5313e48e744e3836645b2187c24f21b60c3a270c1ab1c2d137e38687310db2138426f855681f3138c07c85288b2b280c51189dd10ee290a1c0c031090a3d4216fc2df0b2a165c73c8e1e861700c41c084850b1d018e185830d00623f542658381090a2064031459d8b3a1e943d58a528b3b28c43ce8a328b37132c2328b410b1d0b7e16f950f1c49165e2e985cb1c3916562ed8e330b9e389a19ac3350ba2544a2c8ccb708fa390a2c7d2230fa60c8a031c4cb00620e04031912501f253ea29fc4650a7d162e5768abf160221dc52d45839d364cb46a342a78996152c15345418a8252b474d457f8f1a19043ca8aae8afb1424073454f8192501494d43818e2252320a6c0c9238a05321b7d3fb27fa16dc5b5436d86da19341b78381142d0c5e18b80048a970fa41f2868e862f4c6c18b8d3e8a9311fc23c8cbc8a871de42f587ca8a8311fc23c8cd28a7f4fec911912485bf39f416f4537803e131498187ef011914d600f91cc8a2b06d43c085be8a1f175c8f9450182424b3a279c41b28fd12d60ae90b8877b0ef458e44a9803e029a23ac1a10b9240ea236c46b28611176060801488a3055c0ca84c50b9a538c21ec80f101a201478492e6886b120c530441182b24db495f43ff800e48421fac0bb07d5045608a832287d700c450343b5a53a51821d0c3ef29550e7672792571b710e564fa83228717056c1294385896e12ec6c4411385f205fc08992fe85730324091820d2756069415c4379835e0ed21b0c15d11650d7e2e994a883371304013819a827304e41bc4345812a42e400191b8862f057468642f78fde4d1a103c19f040d0b76133800485a7142417b80e2859f4f7c9968e0c856306d445b427b87ea17640f541f795b24a1c31241ed834207fa0cdc19503fd034609381908137)) (q (ReplayFast.packedGroup 6 0x36e42358a2926de001c0cb4119826a04a4031805909be37ec7298d7102322964726413580b2018c09a82a48573144c0294217831604945f59291042e40ba152c6a920f6394a09ac4df00b2018c09482b90d5237ec72180291ae21314721842b177e2f0c2af8025000a0bc428981351cb2014c1528cb6826b35c41c287f7101204d2178c19f098a20a444a889b100a1fdc09ac13506a1009626285cd0abe4e1401288870cb63e6215cc6a9057100960cf855f270a058c44388911e12219c7cc8815243e008c04785af0cba07ac01292bd07aa0fb215cc12900c6016426f8dfb1c8639340148d710233067c03484bd0b9a157c41f87f10fea40b408c8897270a16bc0028353258e066c6dd412989be01640948062823b02b40be811d1f2e01fa094c6a9223604a20b6c4310ce904a6094816d196e390c0148d71054b164400f8019054a1f6c427830f08810a9678491bf06a105b689b81291c8600a46b88249196e007c26280191ca605f40b682a50fb6213c44385fb088203040648dbb094a15ec55342a59e121074046416d8b2204a605681292152390a094c02923d63934056846f1ae201a479d8e530abe009c4218e59178a0ae207fc02908f614d467e40fba4f20faa04cc19f207502463058fb880c34c8c152806080c71aa404880591096137c691809900c61d6c07d8e4309562f1409c850d031a1ca41ab40fb9bf600a46b88f7502f636ea031c09909be0164425809100c637ec6918e5301fe390c7298d231bf632dc94487e91e4e522c27387e31e1250b46b880bf178a04e407d8e4d09023fec957935315060f9411c852716fa222c913843281f732dc6fd8d231ca64a243f18f09285a35c42af816c80c7018c0948dfb1a46394c07f8e4307d6394c6fd8d231c9a03ec6b880d9076e36ea07fc5cd02c2157c014801b25ae35c48ce87e30cd63e62031d2791c86439493c8e43017603ec09c806281f700ac243813901f5026602c80911096137c04c80fe850f04848fa40ff855a03fa0b6ccb700ce484ca768e5881ff348c65b80171c8600a45ba8d71003e05b407f8e5282db04346dd816d0a01026602c80911096137c69182ad1c8600a46b88099264601841438031054b2bac24a849f0e9d0a1e72681870be2104c7c48193198221fa04cce43005235c42628e53013239347298e4308262f1409c85f3090a0a1c72c865b169236ec1ae827518a5026600d8027021a115c6dd409180b2212c26f80910d52026472182a51bf6439405f82f1196e348caa0824926021f8c784942d1ae2005c255837b1b7613fc2f68b8a86f7550403382490ac6056403a87e317ce3c0472c42a5a1ca32dc15282f19f423932152cd232a82400c3f1885b049244146dd82d9270635c478d8e58813302643548e431a4655041248e5302ca01cc5e2813905e24f7465b837b1c9a1a542c78e5882230a9438c811086f7005c3f387df0fc6216c25e80211e3a11dc80b42f19a46092472981650e8a550403987e91e4e505427387e310b63c242af81670b8e2f140e881391ae213141788cb70172475456a8283032616941b08e4d0902012c3098447092a126c34a8e5908ca1a3c803825d0ef607d410e811f0b290d8623b92c285e304e4243812b0aa6156c28987190d2a396417890531c99024602c84df01221aa401492791a4635c46fd9541033e208c2e98e4d07d632da048c6a909be016469195411096024499687e710a60d847958cb686c309240148d711a460b646dd816f2a824cb43f388530be20d840188bc50272182c4648695052211ac72c84e7224a1664290837b278d0d8643f8e4c8123016426f809101331aa41248e531a4637ec2af95410b9a059a048c4df00b21aa4014842b0492394c6918d710abe1d140b2801b2a82131403a87e30fd21fb47848f051e4e0e142c38e5909ce3f6c6dd8361034204ec003834f215a024202cc09900b24c5a231c0bd1e651026a1a912c879353b496d422985f200ac13a8229002a4e64442438181921814276433b8792403a16cd3610fc62b4a02cc6b700b10b2663f819918f9070692e85f103024f4428181210ed21efc2aa820d08124ff202cc02900b2137c3558d930592388416c83811bc607049e6833b000a055497c80c10316486a1c0c02901d20b660148d931c42067c6a192791eea378c0bd800504ce174c16c8ce482f715ac0bd8445201d0b6600d819f098a099c1f7853b02be01c4411801d0fd23ac440981e50206443a164c6ab00b2137c76c91370052364c2158d4300360b246f182d904ce38fc3ad8b5e85b3068426280710fc63c249b093ff011e38fc32c82d88593350c0148d93098a30e41c08ce5003e403c0c985d30a76099471f841305910e060b7856b274e350c0148d93098a30e461a900f032606a4a7d83811c7e22643a743818a76009c1c08eb0888b469ca2f8f94879315ac0ba8100862b3cf48d3950503990c4e18a8313007a0c9202cc0990d56016498a430f89ce54ea04ac47f2399016635580590d6e3b2a02cc6b700521aac26f8d93098a0c3c71085cd033e0f2419d808f0fea204c44b93a3105238fc2899517017a06249e484952a2e0254758803108c60164a65409585f204947ca80df1bc603040ab80948793350c00d83c8880b490ca5843c99c4200a46c984c51a8649e412780a719ca009c1f58eb0861f) (q (ReplayFast.packedGroup 6 0x4e43548259005a12b49248dda84b32b240168a590356362c00f8ec3095a38fc60e81632366139c28884fd24b60c2475e42578abe3e62123c681142908e634e8e09075d08d689c87e280ab01549d0404f8896013a10ac4452a6d07f653d8079141d065e0b185cd032d07c61eb83db268907062b88b72832f067c1e69266826b099c1358e3e82570bd419b412984d60a4208ed2d3109d01fe7858bde800b01fc2ed800480ff01fc00286a71cad01fe35a800580fe0014031811d005a49bc728411d8d52001208dc40b08020c8a084c15b272a000c1ff40ad8976484203fc6b7000b0424031807f1e763b3c76c80ad1e7e05f46f393a5000a109c5e6815d13dd01fe08480ad274a0424031812b0bd602b48338a051e6e3cfc1bc817d023a06d424a849b1ffe08547c2807f1fae3e2c118826304f247e495990bd0f89042608d81091006395a084c11b0212350c34a8d448213042408d806324de403409486951b263ac476590e51d2e48c493641299dae09ac76b8eb31d9a43943068e988213046c373811b00c604240a881291a4605fc72c8e572a8249bc726842d201a35c479f8dbb0ac23e6c1c24129821205fc08d951d000a04240a8811b00c6099c937900d026a34b2084c11b00c6065c094849b0382001409585e92a3a059413384a1094e3ff42d081d1007e042412b82592a4e1e7c7b8850905fe039a0cbc11b00c617a4937900d20ea104c7c48193032e395c72c8e4d1ae236ec32d842d097e07c441f419780c617a42098f89032641d408d926f201a065c6a18cff1a6a351468684c117be10b432d81f186fa1fc20cbc0630bd2104c7c481b5035e064c8bf907524de40340f881970d32364c7588de302b602620cbcde502b6065a0f8c265089653ec9d041979d6602646ca41298aee04a40cb81c180c640346b8811b1cb2131c72b865b1a463cfc8c88dbb1692390a094c577023654740948197858a12c209ac0730fc63c2434c8d9321823ac2094c0050252046c031926f232220ec9378f3f026a3ac47438dd71d66196c5a4413582ca099c80681351b261a646ca41358bd201cc04c87e303263c2442d85bf2182144c74c846f269504a608d951d00c61df4002811b0bd249bc806816502520c142b885b321863e2413185ad0f721c04526412982ca17a409585b50b723e243dc85550ab2139c2358487119a4b2474b411b8252018c3328197026a046c426831903e2164c59741978252018c937900d10963b647678eb51a8e365c13590e509820f3c2c141358cca133c937900d0ef2451c508819716d60a8409a884d035a0dcc0e04135a28e1de42f48ecb1a7e394c6138ead1b220c5c09a826b14f2064c04c41ef89820da20e0c1af0bd20e5c267836f1fae1c642a141978cca17a41cb84cf24de1de450884130d122dac7c485430c5606bc38c86d7264904d62f483970ef20b0420c92ef064504a62bb811a821329fc52a81090bbd046e03183790bd20e5c267812b0cca046c24391910a0e1d3424c8725056204a41919325245e08d43464129867e0d241d5411b80c617a41cb811b02fe1e7c078411b80c612c426783290cca3cfc1bc85e9072e49bc806820904ca0464141829d02361de416086891fae1b5c315411b9d363ad46a3811b1b2d04663329337200d03b617e857c8133279c039406380c6016426f884b1cae0184094811909be0164425806300c204a472b80ed1c02026465d802d042e3942094ce5701da38040168e511cbe296472b80931c92026465d802d1ca247b46df847924ad046601681119f423942076d07b1cae397c07680f7005a296472840f79976395c2e484b70126392423a847b26a200646df886d26be214408191f725a903b609c80ad17a205f407b406189be01640318e5710960184700802d1ca203b40888cbb1f42026672b85d10126026472441119cae38042e890e51c9249e40168e510bda121423c8a3881db01640318e571a4e0184700802d1ca2137c2e884b71cbe157c0768cbb017e4a24945824f0fc611ac7a78d7681db01640318e5700c200b4728813901da0b7472440ed9cae00b407d8e5080c3018c02c884b09be03b472b802d1ca23e8472b8d2701263924043806116ea0702030ce49005a39440188061049247b42088dbe81db137c02c884b00c603b472b8e5f0b92349c25b8139005a39442408119197604a401b84cd0222471c1018dbf16862252088c48126a6149c54185f317a208e47eb8111052504a665d8e57005a394424085f3017211fc51c4119805a394442585f30b92074401f812b27ba47248888d772322141c8f6874d092a3f046df8719058a091c10d81a1061607bc0fe858b07860c0452b40ed9cae397c2e481d11a4e2f2c5e780931c9204842f980ed19762dd423d903b17424a9a076ce5f1c92349c0168e5123da36fc23c838a80c70164031813501da212c35484ff28d62f1425681390316184493a40ed8d52016472981291bf604640318135095a212c26f8e0501da32dc0a48dbb00d63934010855f14c2141c235946b1086396426981970b86062478d41979c9a0994997860302ae01ac25e85cd0e8a53344538659112a0e9c3b5952e8233018c09a812902324394231411980b2046401681971c9e018c52c8134832f137c02c8063025204d408c8a59005a35bc0d58bb9177a009412492c7073a) (ReplayFast.packedGroup 6 0x3ac1818dbe81d711d430f400d812a0184016829306ae17a401685a103a2006423d842b0272148c4fa851501fe01a425d801f0222212c2ea839726a24d7c81d886d10d621bc07588511e1200343ef844126564c0c273822b07a60ccc0858307023e15547b38af28223007c25d84db032629dc89040ff8876030e35480928123025403080c30222024469280ff1a29024604a80c302220cd4030801908f602446fe8e5d096e50442f1886d04ca432442892bf02be45a41244091803211ec21d80dd251638040488dfe822302540618061111a10ec1228111005212c46b983270339017602e92be848b11ec21d81a32a4205848e8809281bb12ec25b80dc8187025406183a8845b06942a740c3812a01845ba80c303a208b42098258845b11ec21d82490d52397c6938093179e2f2c7318165254d030e04a806103a210ec79f86a91cbe349c0498bcf17960ef46df4095856e0abc15b809500c211ec1168245005a092c1d28ebd1a72030ca088ddb10da432495f815f075d092e15b822d073909161ce81ab015610ec24481810a0617bc0908a470ab6116c7b3422d856e02540308139075600b411683a51a7200b460e84d108f651dc1e78ddb047e09141259355248e1f9ca3187df22110f3e016847b28ee376c0a9955c874b00b4aaa86951c1234ea116c2b702720254a4c828d04de444c54383cf216a126c33385e1045a13d41d28fa887570adc09c83aa879f0a34a6b825b216a11a21d5c41503550deea7b828d04de53bc84d94d6858f3c241bd42b7856e09cc04a9291056f018423d812f04171a74704849c812b0254157820a84bf1de42f385bb0d7e129c82682c71421082e704820a844f12ec00c847b251e064c9ab912102061fc478c94b08417082c34e86a91b41082e105809500c211ec00f8c5d044e1a741d58e3104be50c415b86248757007c23d9257281a47346f882b790da2ac4437422780c202541058c5d0d521a7423d8e3524ae46148278df284171aa499e40959c12025435480610272089c10542a58a461712113c47b267a00b434e8ec3054a38d42eb8161251644d415b86490756180c2f394f70a4629c411390590321082e04a813900c21aa46a5802d003211ec69c8d550972082c68e91bd10da21442218603073a53dc883420b805a22ac69c409580c211ec097869d0939018604a80610415044634e8e6081e703cc8774061812a018401686a90221061e0c3944c80c302540308428833b36f402e8dfd032a4fd204ac095033a02541e783d6818b02ac06290ec87af1aa41eac02d19b50f3e04a80611f420f3a194c32918f10f3e7048ced0d2a33ba0bcc17924750f362f09527244e3fc436c40959c1202521e1c4ab0ad60f1a1d7d05f1c7d0c3e2f093c2812b025434e83ae8583531c883409585820c3c04a43ab897248721cec037051a535c4558581150d025604a82c1805a1aa434e8ec2812b0b0404a438b801e2002133c48104ce012a04ac06102720e2c1ce802d012a0eac34b8d8c875700b41d586971d7d0eae00f83a7035644c48e643a78272078a04ac02d1b160e7400f83a703c602540d543a7805a3af21cec02d1d721a5c75b438b80c21aa41c5439b954e002c73d42b78d3a0ada1c5cfa126790dee1038ad4847312ac2868b8a80c3018411c840286f347bc8a4852d08910dce350806280c308e4030836f805a0d5e3548e5080c3018411c820b8d523922087c1690242043c106820b0be62514aac406184720184a0f86b300c50d4e0b1815d0c49097e12f934686071ab4031406184722964030888d084a12ec8a181a280c30c0c1a985a106ae01846bb435786ae005c00f810d06d31aa46df43578b420184693430385260c0c1a9c139050e187a181c88d0abe17241a983031aed0d4e33283528607059c181824886a7005c2e484b708fe50c47da886b04ca3c24a1b825c80c31ab4030435189de01821a6c69d19b90d260168cdc861743244029511250d08e611c830a867b1a5464e43298d2a31da187c03729320a3400a80cb04a10c2e34e8e09083d0ac67048c78850f0ac41434301803a4b8a17ec01d24e50b2610382c885bb1a5c63b42398d3a08e2165c2cb059a0d32133c48104ce4b8a160c48125c6450401d91af1c790a1e24084c925c6148c2f49141168200ec8d7862908921b4424c90f50b7606d43c190b7023e3f7a12cc5f3050d08e611c82590582382417e86a905ba0abc6aa42dd9c6a507c16e8ee485fb3824178c02d0d523b0a16ed289219221b423f94108407172425b87e32192219c436846d04050b0614786a9054b22ac0168ec284b308e412c82a5058238243548d55005a3b0c23f82dd002e007c2e4810d26e237cc0818e8285bb44ac77242b1899e0ac42408b40858308e41528259027200b43548d8b1b42340c23f8b830562367ca18886d219204842838b1d229e35820b3c26d02cd0ac62408465099617a429191410a2a188c08f84d9281d0a9612c80b70d520a941588e351a3a2eac5d7847f224e0cf2158c4bb2286175c00f802d1a72120423f91cd1472353c2f384ea854b35ac2eb802d1b16340c94490c910da120423f86b3286228e46d185e71b3d0a4629185e70aa109667ce82590d5206ac2eb82910976495c927846b0fe24dbc816839a852300b452c8d8a84f312049718ef704cf450401d91ae84b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40888155026638fa0bbc479001a042c0498cad011e055467980ad012209fca0891cd10da00043344155801a042c0438093005a336c34e8cf9166e2cd405681110ae24a3c0bb80c9234e06e429192cb0729024e35b8092815b1aa400680ad07a9042e085800d055600a43588c8c82170034048808f021600b40aa95491909055600680910d3a023c0858155277e0f2a0aad549191d042e016800d012202540d140ff8bde06043b485030242083491583db039d03de15586b900b103ae28180c280ff4d540ca807e818715ac0ba80c9234e501471d922b29a20c8a056c6b70129003635b800c812b024c0478091001a018405680950a7203ac23c83672a66030c43690c926aa2d742b58438812b003429c8061001a024404980eb01ee11e404a40f780c202b4048800d25ae43244368479018503aea858cac815b024c0478091001a018409c80ad01d603dc29189f5061e1dfc28e83e90e1a00dc9239319079903ae0758329025e11ac09e838b0ee103ae01b832928ea54cc6d840ad8126023c048800d00c204e423c843b096202b407595270a4627d42649499006e4edca6282990696489c98c81d50db20bcc38b82cb202902b604a8329003654cc656810b19f10256639953319d9024e04780910e0a024c048800d00c200b463793bb19b5024e04780910e0a023c0489451012222ac006806108f204bc07f408f812202540478093095e05e2049c0ad012503763bc830e818754cc1194093801a024c66386951c7d024e030800d01260984194801b02be4afc3f388530d3a4c7c67c408f81220254510808f015b3824048408f82aa00b40498091001a018406181ab292632546378c85197e05649aa801b032a1f8c0568f091e0a001c047813705060d3c54340c381260554048800d00c210ac06e80ff035a030c0ce8c9281ff0b7463c40c3885606b407f80c3193e1a5c64e40c3a57e1f8c097843b0186130c66641e1a16a2a1c95982d082ab01845b48154834731bc66d94c32a6505560498091001a01840aa802d03460d240d58c9518de130c66c41a388560ca40d681a3193e33e467a93552a6612dc2e887e308d6219ca5f9352835b019c6578ca50c4a32b465584b90cb6158c8f08ad2833b331c2618c1e82ab00b4006834d01bb02440068093065202540308db12a6611ac09e4095812602440068139012a03740aa82af020205c4064802d19ae2cc42b8928f234e06e4a02875d2041055604880dd22ba0552099c163251e064c64684bb0265055606e8095012602441578155020305c491d849902024a320aac061001a0244049809501ba53ac1578155198e323c25d8163251e064c099415580c200340488093012a0374a7582af033a058c0aa419d8d2e38fa0aad28f032612e4099c4790bae46f44368873205a214440a81e7020652c42738589088232340008ac481bb024c006806101ba32a4639801b29a64afc3f38853263e33b206ec0950126024400680610876055406e8ca518da320c2a4952081bb38240aa8261033a037421586a9026632320cec1630bae31e467c92d704da1d143f490c915ea3c9c436848a81bb0f5c130843b09622d9432c82dd099212e421592d701ba1aa40ce87e308d632342f387710a460bf20aacb6903560a34016832925ae0d34a6b8203037a33d434a8cf2822311e40f0410b89724a8204ac00d01260244030810b02220abc23c809482671a5c0998cf2812b05540f080950a1e52540d687450b0a3c9c43893492ac906b66528c9324ae0aca04acca9193233ac04a886b282104460aa8191022202dc0e389df059232ac64d8195191504460aa828d08f204420d1c33d0d2a130c6794111822200b4a9992bf19da33cc1018cda82170034049809100c2042c23c82af03c207ec70481a30d5a06b20fdc2af166607ea0aac227198632a40aa8c98844f0d4c1bf8ca483f707ec34b8cee83f71a5c6478c9f24ae32ba0d1c1a319dd06b66588c9124ae3282085c0930122003403084790215068e3508cf0833b1a8434b8cfa8217042c088cc770d2a0ac2085c01b2a6633b471f8c9d195a15842eb92a10b2e12e467d8b3319f1037634e8cef191e548465740938126024486c80dc81ff05645ae40dd8122003403080dd2776042a06ec091001a018423c8c7721da04ba049c09118ba0244006806101ba024c07f80f682171a5c15840ff918e024206ecb3f18d9024e030800d012203fc06e810b00c2003404880ff01ba044421d84b10856021c0ce8c7718d631d4035809325e207ec24b419d801a018404893bb166e04e4062411181fe02ac085c479025e31ac6348c750126094a07fcc73277633b206ec0dd28e203de23c80eb825e0ac409782dc81bb02ac23c802d025e31dc6358c6918de1a5c04985610992148c63c824104be31ea061cc8f217233d204acceb21723222049ca7d02b6057463640918806003604a83a9012a1e2c031800d012206b404a852306dd024604a8292801b0034048809500c22a9421480290876030c19a80dd26a221b406d847b00322144221843b01ba00a421580eb1aca024c6ad40db82e24f3c24c80da818710ec0d180f7044e030a07bc43b01ee12ec06140f7803211ec21d842b237a21b4428844306d2024e81685d70ac2495c0ab837d0cda024a006c0950852003404a830300c210ec07b8e6281d7) (ReplayFast.packedGroup 6 0x164692f8d248b1f522415a4437804e1304784885b107e3c340c98283086d162e1f78745071d11e60cf94ce88db11b423c458983f602bc1b745859e522b3a2c1d25f0525160635780628afb0064140916910b21f84aa3457b8e7e1d141a84575860e497c15b4567800a07522a8c0050669152e2a588590032007c02387dd2192400c13291690269152e00c87ed0fc2400c981826527aa04d22a4c017225a090c86593028a8738240c7416d802e1d140b642f78486007c00c84e926060bdc717450d8c4a005c1d2833d05b213141038249250a143408194e48a77107c12c82dd1eea0b420f8c0c903e205c483b43198cca0c9c18c81911a12279229cc68b16b914de6f780d91d790b963328bc905ca03c229ac157282e222413d452d84ee4384509452ba4be07ea293ca7b16ee297a28dc15304891466807819308320ca41d784c1004e14ec2804511907e090227dc4fb0ea90b3657182cd1605143e00b92168a0351f412444fda42e08ca27ac2b50d320e921ddc171063b0f840648eff05520c741dd44ef817a545a276c0bd1e6607ea275c15702c20f5a236c19508d9139615a828515360dc2271c20d22960d3226fc3af242e097a26dd4dd250d136688a912089af09bc10f8127052e493226ad2c70491130e126826f29de045425fc2972146146a25dc37d0fe2479a25cc005066511d6013876486f31a8c02c432b88ea0f7215dc71106f1013e15d804e842b05cc10a414d8d960532114c32b0451031650080c480b30aac02c44b78ae6173a25ac56d09c512a65a0857483db13140f641e982d207a2252d5412005127e18d828b04a108d60ad823515b11276141826d06e1125e932876c89171fc442e8bac890b0dfc34c83688907075434c83b488ff47fc8b5447b8326403c1034479840e0cf223ac3b527760cca03ac26d00e911b60cf824a88d3006423e86c6862f065412f40f784de03da08ac26f2146078414582890229078613781e0801b003418b409b801a026a233c00d29090b3e00682ce83af00340eb4463801a1b4a203c00d080d116e00694a088af00344194453801a30fa225c00d165511160068c368887003476b4439801a2cb221ac00d171d10ce0068c38886300346154429801a2d5a212c00d16a9107e0068d44883b00345ac4419801a350a209c00d185910460068c2e881700346094403801a388a200c00d18890ffe0068c3c87eb003461943ed801a310a1f2c00d188d0f760068c7087b7003468c43d7801a34321eac00d1a8d0f4e0068c48879f003462043cd801a30c21e5c00d17490ef60068b7a876b003467243af801a3ac21d5c00d1da10ea60068ed8874b00347104397801a395a1cac00d1c850e2e0068e5886ff00347294373801a2f121b7c00d1a7d0da60068eca86af00346134351801a3b3a1a6c00d1d910d2e0068d408693003476a433d801a387a19ac00d19c50cce0068cca865b00345fc4329801a3a5a18fc00d1d250c1e0068e948607003470642fd801a35f2178c00d17f50b760068e9885a3003476942cb801a339a164c00d1d990b060068eda856f003472a42b5801a37ea159c00d1c490ac60068e1c852700346e54261801a357a12fc00d1bc509660068de484a700345c6424b801a3782122c00d1bbd09060068dd6847700346dd4233801a3aca115c00d1d5d089e0068cd48443003469a420d801a3ab2105c00d1c99080e0068c1483f7003467041f5801a33a20f9c00d194d07560068cb683a7003469741ad801a348a0d5c00d16b5068e0068d94833b00346c84185801a2de20c1c00d1b0d05560068c868267003467f410b801a364a07dc00d1ae103de84082c0814300340028dfa805b01b407d400d8d6e003408586a901ee0744050802d1ca203ec00686a9014203dc08586cf1aee00b472884bb24de398c2e8847909ae47341da886d10d600043018851202241ec2208e3f1cbe139c25a82551b7d0286006810b0d9e074c085800d0d9e05543548d03015e061405081330475055607b802d001a042c354820b015e09f450d8a8908f20c7c92b85191bb504ce15d8d0281ef0554099800d01ee05520bbc24d07b90556354800d000a3802085c6b701421aa4110403180621214844405584ee015207bc5ff014302840068177000a03dc08584e481ef05dc085819d02aa03dc6bb410b821605dc0168183033b00340bb80050142068c272800d24de06720d1c00d033a05dc002843507e906763588177005a05540508d6f06061ab4a70884a83071adc7284155801a05dc002808702aa01b405d83750019025653c809482ab0554006848314c20554043800d02ee001405d83eb00190556016815500fa00320aac17702a905e613b82b482ef382405041559a421ac469c4133aa460032088c4d50009028634e82f102660284085811102aa03dc733415582160dcc050c0a10267003401884530009044608583030143003408880a1090600c4914826f049a00c4196821e8223120c0578ef708ce4dba050c00d249602841a8810ba4de003204ac5c10b7e15b404a40ad86ba401a04ac56f06f1024e37d81f4812302f49e5408f83064f22030c0a32501003600686b700c1003635b80930216021c0068091011e0254a61802d015902560478091012607cc04a40ad825e07cc63740938d5205dc07b800d012632b4085808719da)) (q (ReplayFast.packedGroup 6 0x50a415a816123a1046e0ea81790769045e91581171565037e0af92ec816b004408d80df016a30145f98b25098250741758a0911ae4bb205ac0df02361e4415580b481bf004408d82e305ce049450f80df09ce0544026873517264afc3f18f090c1607a208dce0902364c5c1ca411b9c12083c05a40f984d6174a05ac0b50022122497a80f9072e04741da40f9823603e479f820501424864a14815b04750476121854a816b004497a80b5023a046c1d7411d823a0e941da836902c216a208ec0a1243250a40b082b481f31a9c03140b580224bd408e80b50bc203e408dc22724be082a07cc565099e006c24792d302361f8c4278a6b265902d60368087016a027c07c420f9c1200141078e09002201b42588225043a0eba112c125003613040138225074a0da421984df014e03241d58f4108bd0896112824908b64862112c1251f2a0fec02e420f9c12004408e820f043b1aac105420f80da34ac00d84c1004e11bc206840700f64afc26785650bc22ed2102c1210302291c2f7850327a24984879855b1f8a1ec47b341fd8982009c90741f582c20b820f4c087113e4bda02ec01b26f201720bdce2f0a6e3b720bcc6af03e904fe211809b0631047600d806d074a0e5c28c84de8237133caa0932d0fc6199421b90d10415044e1d785810415027e281809e81f31604aa08cb5056a47a415b409f8aee021c1b382f902f606340e3846d01ca27ec4f980f90dda27f410282ee811f549c0b980ed061101ee036846d080e484203cc08709820d02008c01100f6382403c809f024228140be85e91e7e133c332808f04ee412485284991ffe0a8414e9195218616ec2e084210da24fec79c82f50449027e090817d01da281481480050bd23cfc26793c905f2044c14094cb10ca11cc24c849b1ffe139c06094730c063ce47b686d116fe0a0c118811b214a083c14f834f03261d7c3bc856925ea027c149831f0402158409f848a813f05f49e484990afa10fc08e822680f700440908e09000a01e404f8307097205e418f866500f60a4c070c01f214a0d3c55481ed018205742398248813f0014090807b013e05e4124842b000a03841d58369076a097c00f815d1cf649f40f640e1849205f400280e10e8a199413b904921c20a0c14e82a1232a1b2c21084e703d207f412583f9056d07f600f84670e8a131404687f1205a161c0ae81f18b0608ea0f4c74503aa0fe45ae4179824228140be8a470bde140c94884af103a313c17f90f3263a498410e8343018e180431192a4813f001404f83b508fa15f2070c005014314ac1bf409f8cca01ec9e6800502422d44a73886508e64294141860309ce03041a7809f08ce028400f80e1109e3c2404684c50ae9028619a8b5d0342519204fc34d048a2aa40fd407b824205f45028665209240c414e849509324c140f440798022382400281d3035a106492f83dc809f05a409080b30732027c8aa8f8080233824008808706520c0c0e98395009e40a418f80a1049209a41f781630e8a01ec14981950cca09dc0bc852d00f2149a03dc32703e213bc03d81fc8143021ca8b80a10179013e1ca830306520c1c0cf804f0492048ea59907b063d013e17880872a2e0a0402780bc8023004470482c7024600fc55290292a2e0924271839706d20e940b183ef09de097c0ca83c12702201c3fa845089df05c40f889e489c7048c01f8aa5156e497c15a823b1e5606544278f0908a3429c04441238246021c22881d5154a0ed427684ef049209a43a286650a5911460919029085649bc05081d708a2097c1b483af074a0654260802708f30cc40ff4451a4de40a411e842b0d5608ec105837f09820cde013819b83360cc693e84ba847b1aac15a412382e2021c0548337099e17dc24d928f037206fc064817102464c14a7d832321b60cc4052823c87830d3c2c64337954a3cc2163ce09058d0c867d58336858f106407ec6ab0359036e00f84710fae20fa008c01101fa0c8406d833d058e0e9206dc08701b600fc08080bc864303f40088e09007e021c05e9517064215d41d543218492021c01f80bd01b63ccca1687f1205a0c8412f839708a20da2190c249270a138a07ec01101fa347492f8e091a2903f60088e0901fa16446a740fd8022382400c942d0fe21fcc42887df01f90b967958418858f3cac163884e839b10ac8af40fda10a3cac69340f182e602a42539537234e0734a2f832101fa03b4294906e81430b94a7386c322e900462ca808701e2457400881f3076a0cd427680bd03aa067c0e480db0492071c5ae818902ae277a008c01108da02841d583a504be0e5c1b484c50ac6055c21e847900c502861e0858101410f060438011038e11b41e082b7069a16b412482690e8a09dc33290e1157116b61e682e4878300441e0824903ae138c0e49385152e08ea271c58106fd0f06092818901da0956172917529cd004612a84e700220eac1d2839706d2067c2e692c70492058c31093a28023021c0b880a907820f2c13b83e1214600421e0c2a704aa139c963824923da0f040b181c924b6009c10543c1841a138c23787f10c160f022cfc0870201166e2fa82df13fd03c62ca83dd06de0d2c21481ab07b6106415c902d270a03c412442b9833e13143f88895107e20a415c82208b2b41ec20c8e090b0206b2047c08f02f1164e3f181931459) (q (ReplayFast.packedGroup 6 0x67c26283a3076a2d74084826b1c120752050c4c50022424c0c6846b049202441da8017267e090c70483968123131416c92ed16b9019628380870192045c032808f82a2116c03cc0e505f20922032c19f098a141c02d83a30abe17341da8167011d016e97681fa80a30094036801121ca016c028806509d6146a028c01121ca097c1b480d900a20eba032c01121ca00fc0cf843b00ca17345c3805100f21f8c406888703ee079c0f58e7100020cbc3a180a080f33c24ab4851080cb067c1228563217201043f1820d25b22fac126837e80b700448c884990a0e3f042438125004a01b404380c9062a038c0a8821b1e96019400e80bb243e1fc4864912700e5014e5ea90c5056901460088487170e139c223849521fe014a012c011010e01442838025095a45349248079236611b404881d700b6189427082b1004e199493d81fe80b7021c008809103ae01e402d80a90456092c2168336815309242e680a9075e0ff48ae839681534e144438f09285a0e7c1134091895a077c048405b88da0044256834d03f60914a1685630fe2201457d81d7215e04ea012c0510cee021c1ed834b08321074212836f098a067c2af85cd00b60f5c0e384eb01520f7405b801f285a166c0ff87f50f16225c012943881530f6c1b7805b09d60f5c01f85cd0abe067c2628011087642e421e923f0572221c0f5880529aa39c419793870dca001c050c0d3275d016e20c83db0022141c02d83dd285a1fc48169385011f51ec124405b883200441db8249270a40b415c40518022021c872805100b601767d0807921de13fc25590e5010e0f6c110834b035610a405b942d0fe6217c1b08513013e142c30882491b8e473c8f784f107aa18240a8814d08ad01462bb83dd144213b2020c83f0fe2201490b815327d100e60c980da802302d401c80510bd2148c28a89f524de010400882f106520ccc70483950a9211ac06e4051808200e409080b5002201b404383070652014401f801f002e01741498e09072a02e48968593021d017616c810d0492409418f405180a212e2020c0b500ba00e40088087011e010400880b500720174047926f1e7e01b49dd8b750152028492f80cc81bb49bc48b85230bd2048459191410ab242dc2848f6d1f7e0cfc11140cda2a608ea054c0dd1cb5023e937806d00a20ed42b3860b285204a42358b2680bb004400d8039016a01b404380a9007e007c02e8b7501fe03342198c3507560da4086808f04bd0336054805d0aea0044054805d0072021c01f806d16ea03fc05a80cd01e2007c00d810d03e103c61a6837f08120912066c03f00da2dd408781930352069406685d3079a104c2a740cd8a9a550202ec01100ba02a601c80b5002201b404380510ace15440028b75089610e41da80ff16c607ec3f1956916ba023e08781a90459014687e832a8073021c05a8205007202a4199852313ea004403682f1065a01341818329016e0144258831f2512008c3f187e904923c24793808f05260654a0b808910920a0c1c494e8811f15c4a17808f06b2489a028c52313ea140c2f080dd061e14743bf8781244e15547b39343205e092402882ed255a0db2054c011007203340544023a5121fa479387e70fbe1f8c78487eb10823f0c0b08017003e09b43a2816d091a1244976938d0046059c2c381db03b20e4c02186ed1e2503361818307033e1314976824f02be054c18f824928fa0a4a054c20500720cca02ec08722a100e6008820500720ed4043804188fa04bc08e8396807300441028087016a00e4020846b025e01740bc85230a06178406e830f0a3a1e049fb81c50aaa031c51f405d810e04bc02e81f30c4a0bdc15a405da85247440a9823a808300e41028087002201b405b801b016a132c5a08465008212c4054952722821dc4311800f003a041c078805d0fce245c3ef86d90a123d0417f80cd02060d1c072811b027e011411193a1075a15042ee86f10b3903c6a93801b055654cc061879103ee1b643f485091e4e03342a080f9282e03c207cd48916b9033638a82908153010401c8205010e004403680b7016a132c0e3846d13f2033402e87e3014202a423e81f2819b021c0e3806d016e11b44fc84cb00360aac06181f70fc603c4054d41308fa0cd2020c039040a02d4008813d08da382402081f3067a03e415a40418022081404380b5027a11b403680b7038e27e423e83351eea2d7201cc011040a021c05a80a9007211ac0978178807300440368087016a02a425884cb1682119402085710a462d948a08771045e1a1401c85c5037e033420086af0f210336a9380c906120c8c91382d28083021c00880b5040a02a40208249019a05d42c082b482eb006c22d80750fd23c9c05093850aea0cd2066c2ab019a03c62c781f280830044043820501e205d40f9833d098a083c15a826b00820dc2107c2ab0b1d05d6008806d010e02d410280a90962132c07883050ae605cc4f48465019a0284a3d8f9502c214242a383470a6212a432140cd8996030c96b87e30fce504c4298f2b0669030ea4481fa8153032400d850302ea48e4054834f019a11ac097947b01860394124954107960dcc174815f07de40e2066c1750ad6469c054900f0a06132c5a08465019a14fc913830f29220cfc8174205816a0fac008806d010e02ec77480b483d3057c8cb41798142) (ReplayFast.packedGroup 6 0xcd405384c7019607cc0cf800104920244032815f0666006c06e921103f6009c075822680030cd406581f3033e01b404380b701fa0754a2b8b5d038e14e40a990b9031a1f8c0fd9287061600043f8921e80cb032c0f9833500ca024606581f30492057c19a819f01220ed2065c0fd03aa112c21c833501fe0ccc8318b5d018e092416c83b4818f141c0908fd904e205fc07680cb018e039c83f944105e603c207fc0fd03aa01b421d832a81fb0aac24180a78006029c16480fd0006041c036808705a20b7426280ff080611ec29d92ed28fa057c12440ff80da03fc05c93bb0885029e08380fd000630ec00b801f05a2114c16e84c5014e2aec201825908fa4a9c0b2854d0491041e07e8003002e007c0838109021a0b42084c0fd0006041c0988017003e141c16883ff059213140d0909308d64a1408181e329ca01ea083c08704b2041c2839063022e0b22083c017003e418c168861b080503f600182ca81bb4a1c06e87e281e347fc19140dd90ce3c2426380dc81cb196c1368f1e81bb17342af819f04ae1a0c6e240db8006110c2178285076a371478683ab24de0eba029d11f011a3c34029833481a713dc89740cda2a20ca205ac23305a20ffc14340ad80220b72050c47510fd026e00282ca8133110c84783ae811f106403bc695083d017e92583b50d2a0b2a028d05f0491012692582cb211e089a020c403211e1382018c33d05a20124115402f8d56110a009d2db0651000e00181d1002200bc0098c35088a0fd412f803100a20a1c1da83af003e13045a5836908ee446c20c801702b648540374031805e004c12f8c350866000c00883ab2236106408883b5003e005c08684a306d1004e0088041000644ac0188013049209b401785e900be400c3f18e09043a19947848f0d03de0a0c303405f9c121aac2b340138022000c02085e90a0e549c090817f1fb24c74a8a80e701da031c179906f0025014600285ab00bd01060208e09054d0106018805104920b642628011000601440888031049209b4017806d008200341228b5d08ce400c1b8816701221f8c14185a510b60d8412084cb0231014600182ad0021010600884ff000617bc0909515263a445a018c0030022446c70480fc805f000c83180108047065402040039c1200c40178e090006008c008805100ee097c1cb83af032a054c2918fa106d20c2c407924904f61264a7483a880ef1aac0018051005e382401180110476082c7d0837f011e492496e884a80a300bc05080030046133c00884c100a2097c0ca815301b20f1402d4051805e0284704800300a209ac03b941d16b9014611d850f03a900c611e83a4805f00bc704802300620e5c1d78523045e1ad41d44031805e008c70486ab0416148c11786a7109500be05080031c1200bc1d282b5283a07ca017c0a1000638240178031072e4ddc1da4031800600bc0b08577004615c40368e09010e02ec018826b27be02643f181931e1241c47868283015a092404d8423084e42ea018c003005e05842bb84c1004615c4050806d1c12021c05d81d525124bb43f181931e1241c4786884b05061cf4056809b164100be017805106d100be01884c100460284001801104d6199457481fb225a0dc43f587e305062104784802f107d0146028802280633824011805106fd00be0c980ad0061000e704801100060f6c0c7807d0021000e05080cd000602d4704802f0046004420c81ad04420f5c29181950a6a0f54924849929d1000e0508003019b150c0084003804e130405a8e09014200bc0d683dd07ae494c51b87f3000617e205ac02300220f7c16340a98d561062050c011090e0284530801081430044704808706ed00be704802f06fe1aac1b4408f8ac205842ec873d1f9e467444380031e0a5542029c301044d00c6124836904da15c403681c120e200c2028c35b002100c61a8834f03d100be01184cf078a0042012c5e10471008e0088025004600bc312803102b60ac4872909303e611ac2864031805e11b40128023067a00c431284c5074a0b64084824904d6514415a4031805e11b404381c700460cf4012806d00220ac487280b7014100be01280110a0e021c0648117011e0094011808700220e941e58ba30a0e045c158802f03e6005c19e80c9098a4bb403781930fd61f8c3f387e910823c243ef8f2723aa410414182b3006209243a2826d00a2138426592490902119424c849b029e0d3c34783910ef60ba491380e280a30094011808700220e941e58ba30a0e045c158802f03e60cf426292ed0abe064c00b806f0fc61f9c3ef80310492059c2d2885b06c100c6a9b805309324924270402f819204947ee8151005d008e0088507004a01b40438051075600c405b8335002e008c0e3846d0496054c345921700de4bb411587e30fd2123445284811f423c14793804b069a06449c094170c0602a41358e09056d02a64f886750d560ecc1d6874313e60f444fb402380a200c419a83ab082200940088507010e045c1a6947b00460922018c05108260eac1e68025002201b404390e5069a0584017824b01b200c4115402f8a0e3f043019191093612548728487024a03241db80e30492086c5348beb0b8e0b7c3a68719005e48ba028c02500da0044043819f00a202dc03281c7015202840a98407048a3e8404f40a1898a277c050805a8153)))) (q (q (ReplayFast.packedGroup 6 0x13c0168c5d072e196c00d800503aa131c21580691e7e009411d404f800600b462e838a805b013c00d800308fa00b2027c0030556001401dc69f059500b600c801f0d8e13a422140258ac240dc249401b813e000c000801b223601da00ec001000601da00dc0030886000420c869f1f3a0e5a008c12d1fdd003626482a48003006c016801d002200340008087072e0ed401d83291f4200948498b4b075e097c2358d0b074900ee61a8b4f025e0ebc23585e10a0604142b285230ee243d4187855300760fa4913402d805a1a64008402d801a0ed400e8011005a0ca47d0804383760eba016c011085e1fc442890c9002e400c1328135004711f48b4401d80221a7c00e80110d2a0e5a00ec01d06d200340fd80170002549c21882ab0272004426385a101860c7c2838251093e0a0c1448053244e1fc44f58420803b00740088695001a0ed200ec011098e003400080870036549c219801d074a4a243f18f09223e0a0c8a882510651007621980170022131c0068001010e3cfc12f8ad90fc63c2488f8283019a549c128401b8d2a00460068003002202b416584430036497c1c5401ba912110a008c00d0002000c16580171876114c2d08011080602d45a58f3f09820b2412c8ad9219211dc02140118006003416580170022096400d82c91f4213f200dc003002209640a981950a0e0034165800101b24bb411984b325c6148c00d40118006141c00680010022099c119401b890200ec23091af00950046001800d0596000401282c925121f8c78487eb108205842b880c909824bb40c9814f2a6e0d3c1248011071604d42c580da80231304001800d0002549c1e782cb2a9e0924128849d088500360088003001a0f3c011823300360b7487281110592100c06c806504b1006e001800d004608cc1e7801105561cd400d806509860964059921708050036008801d001a00b403d824d219e02cc155873529b209240b2804f086a0452027c04f02d23e04365870b0e1a116429e89390afe0f4a03dc2450862013a016c00d003a0044016824508620196155873504de12fa016c00d00220aac39a826f005a0f2c25f8624805b004489e860304de003412694ef2146092401682ab0e6a10cc297825e805b09b458f80e480473ba4008400d802244f4137824d043e1bfc09882ab0e6a021c851800d2a4e008c261907f00fe02cc8ff832105160f641914023802209bc098824d29de082436591950942126c8c880f6801b004412694ef04922fac098801d010e003418d8431079a080c0e7856100ca008c1e9873b07950036098806d00220934a77800d049209bc5f582ab0e6a021c26180b30322071c23682c514be09b40bd83291eea0e9200ec4c700220aac39a806d010e04946958177049a1034203802d00364afc3f18f09025e11ac9148817003a3d04045807b011a064c2f0952705062ca403fd07f222500b62068249002209345f581771a564394100829306062bdc3f890c901b900460028011016e01b493c84f507d600b403f820b01420e5a03fd32d0fc63c2434c80da805b006c016826b026a01fc491825e805b082c1cb92172a82248c11d4011816e10ec008803f013602dc01680b9087600441358442817302dc21d8011071500b605b802d265a1f9c429843b0022110c43f8232805b00b405bc08700da001405d8375013d029e0a98161052634ac18f409f815a01e634a832880b7052ca64835d04ea51b445484b705f641fa021c017003e1f743f88b90800302e40218001002e029c263806d00f2016c04f934703422aec3f892ed063e2144006815329ce0ac430193f110c9027e03c80a70002010c05c80cb00b7005c263850700b61a5412f405b80da068455d805b001a054c43282b080f3021c03c909309020c4c0218001002e007c05384c700da078c05b809f00f501e605c8001014e19dc043850301964d1c3f890c9100a01e41a780dd04920be413a94ef031a0ee4161825a81bb2b4c0ac92bf0651032e0218001002e007c053829304be2c6c07c823a80f306842b18aa9027603040a8815900f102e606587f1219202e41a680430496000400b801f014e037415b8b1b0755037628183cd08260374144828b244e40941248ad3075503761e684132226199c1d58ad300de09240a884fb082d032e05c834d0a06010c00080a7098e447c217912105060adc2369113030217bc93040b98086092c0008017014e131c56c87e31e12447c2178283056e444c5438659069e08d2021c001014e131c021824902e622841ae84a7280e4b140c982650d764482021c04301720d340008017014e131c33b806d010e0594976806f03261f8c784911f085e0a0c15b911304de2a1c25383ab236a45bc13680b7048d02e604380b88087021c02180b9a4ba0cea021c0a70172010c831831f06d24eec24240438172000400b801f014e131c158942d033e1fc43f990c90fbe037c124900304ca3e5408193d5008502e600080a70746037412480b90d2a0e9205cc0010746059400b806f0fd23c9c1d880b907da0f9483188490a824a9a05cc08700da00041d180a7098e05949768193002e01bc3f18f09085e1fa479383b1017205a426392ed0326032a05cc0b9056a212c090834481bb00041d180a7098e515c2a684e48197048427940918abe5152032c3b10b96125a000c44b0872) (ReplayFast.packedGroup 6 0x642d080070002002400d813906de074c0f1805c803b000c000841e803700240018001083e00342158019003e196c73d801b001216840038001010e0dbc19d83d680370024003800100360dbc92e83d68037006c0064009800e41ec1bf8009048a415c0038009048a16842cf40098006001c16480190342007418f84ad2492083430e8008803b003400180070592006e32d851f0033006c003801d0032141c8a681fb0316009200cc01b0272001c0008019086207ec1bf85890985006600e801b0b420034001808703163ccc00c80e9004a02bc1c5823b072a196c2158e7b004e085c1054025895e48ec0ea401b8b42000c1bc40199e7643640ea40118d3200360038369000241ec20c400b8ade1cbc182400988ee07f2003c02d000e000434a8418800f006462e80070492062400c827f010a126c2d192c0800f00b40038163074a0d4c0a88019098e09f491d8e6b0b8612640f98303251a064c8bb9120800f00641558139005a131c034800707960e9432d80090c4a15840058303085620bc4278f2b009e07ca005c4ad244a49240f9921309c100261e582ab0272021c00d8100800f00e40038019001239ac1da400980220eac2e6819f000e00b4263942d09b21fc4081902d080a00441d5819f0b9a50b43fa881303d6007c00c802d098e021c12f81c703fe0dac1398a5e800f05c41b38019055604e401680870012001c21a825f04e6196c3a2808300a6126c12591ff22260c8413980830936126424a8adb052610d415581390b1a438426190c316ba17042e2800d0a6609042388a3c800f006401684c7010e15840038195087a004413983ab038e173485c89f103d6221c012400982e2006401680af007a2d741da8007800e0024005403d82e200b4263801f0072097c0088561032a183c1d5843d03fe1fc42e6902d15f900e634a802c8017131c0058006804b0e0c7384019807a00e402a800502e20324012802d23ae30d421983b50242418c217914f2ab247ec19487f109ce13e436c801910a209dc1f082f5088241fc3028b9b2446077202ac0390022009401692c704920eac0cb83a4807300940168699002200e41d5403d807a009201cc025005a00e434c825e80731684016802500721fd444b84c7034202440314039850a10bc5ef91fd16ba00141034025805a131c01c92c7170a0e5c11d83950cb610ac1be80070fe20ad42b38025268e0ada01cc249072e00e41b98139005a000c043865b00aa08ec0b8805b056a014c18e82b680b705c4064802d0cb60dcc09c84c700d23cfc090856720c60adc8a791fb003e0e5427c907f039a1fdc8ad904680ab00b432d815d00aa159c012801f07360ada02ac02d0cb6021c15a80bd00a6001c15b842d24de082a01cc02d098e0e5c798817102fa08ec15a8039000f158432d84c709760e1400388092aa1014e9c28257110d00f634c802c80730024005c00b146d00b6001803904b200f4262802c807b000c01c8259007a00b601682d0807b000c01c82590002107c04385a1007a054402990572476100c24c8163042a0922029c1510006000420f803904b2021c13b903107c2126c5cd82a9046e049a01ec03d00aa014c001803904b2000420f81711e59015601e800300720964000841f00a602c405784030596067c2e6801f09b20e1c92d4053800600e412c83cf07fe000420f8577010e0e2c029840302d6016c13b90310492126c3a28269214a48245408093203d014e001803904b2000420f81c909a900f600184428073000c01e84030072131416884c1046649bc1659527002206541e783ff0002107c043827700a60d3c9c088071e0a1fd44438089282e0a0c160904707c242d42f384a703124ab487a405384ee42942c6825b20fe02f417f89e08073000c01e8403032a055c000841f00720b2c00f8a3703fe002c19840398006000420f807d00060b7402982d124de08cc013803d0806000401c841e80a7000c01e840302ae000420f80530596110c54b91a109ce4e1402a824880a7000c01e840302ae000420f801f249e07b43f8834f205a014c57d8249270a110a029c0030002115420f403d8006000420f8025024205f462e82d101360fdc070402d803a000c1e783ff010e00b400dc277052e4a3c0328127003606e4144875d09ae00f2016c01d00060f3c1ff80870775006e13985712a4e03240b891a72476006c24d91fb23fe489a00dd07f04b90046016801d0006004413c8328802300441d2802d24de0ed40018443003a131c00f803904be10cc61a8469072e4a3c77f801a807310ac0ab819508f100b62198c35003a0ebc01c802d076a013e05784c2805b007413b80030886131c00883a5005a0ca42e184770c3a07f40b88316805b009c216802d0336097a01cc011074a0e5c06d87f310be00741d783970006110c936814708d62984194402da51e03240b88038803b000400e8418803706e43ae84d68023000c0008069003610ac012841f098e106432d802d009e1584417884f002202cc17283dc802304c40d5842904de00440da81af0eba4e840f0821f051204aa008c26f0bd2004403b820900a617042df84a10a4a11fc12e4077881e510410991c1023d014e13785e9218608249898a8709420a2c14482bf0645013e00080251e7e0f5a016c0030002009420f801b000a06b423483dc804b)) (q (ReplayFast.packedGroup 6 0xaec0148394807701f40d985e90b7e3c5c2b78a79290e12d401a803b057600a416e403b8bd23c5c2b781b30b7e12d453c80350576521c0148699065100d6007807d03660c4436a89250f0617941ab85e908c629e4041400f83a2012400782eb00760132007c035001e01842988049036617ac594900d09a24dcc05180ab16ea0ccc03c832880c3148c0074049806a13fc01a800f00fa1414291900d001a13740d985eb1652134402480950eea1df415d91490db2126c30081b70c5a0c345e04035801e06cc2f58b2900fa40342688033096a148ca438035001a012404a877523de12b4021c06108320e5c021844280c3087434a838b283a107a024c92507fe094c1ab840b15de30d201acb4b006701f4a4380290091003e0d985eb1652134496892990b7a16fc24c855d0ade15b43be948700fe020c8f7800f00c200a4042400f801e00d40198579023e3f22041c07d201a00341ff825306ae01ac1928037240a102c214801715b21f8c7808c3480ff521c03e80290a0e012203ed01505463cfc2688275023101e60e98087072901ce151866511463d6c13140598f2e0f8c07740558f06070c02c400180ba0004063400580aa001202fc0310b9a010202cc3e701390156925802c80571a5402740198032015a004c00900aa07540e8802b0026015c5b4805e80ab074401580130012015c01dc2ab005100ae004844b0872015c015800d0956142c079402b8012015c02f80090076075200ad499040500260e8802d00121b3c0094009805a00ac00a800901aa035c28b403d82be058c1b74013802601e416e401380b2004c01e81d2802701dc02c924b072a0ca4009830300da09ac02a831f09620b3c3f48f2700e615741e340738652139c0b085870e8a0924284825480ab01dc02c924b072a00ac194830300e61f8c78294ed0546540c8038249024e00540c9834f02be0154149407384d60bc496c80730526057c1c0824880b30ccc1948077203a53b470481d3094a0e5405f80170fce44743ef807e8027004c183830301120e54041829303320ca403e831f0a6a016203ec30300f6074c0098089065201f41ca830701060a4c0cc807b0246074a041c32900f6074ca58810320f60c7c1ca830706c61352009c07b03a601dc0098082811301dc03d82af03a5021603d81d281070abc1ca40138026020c42494e100ed01f69e6824880f701f41ca801300f60c1c03b87fd29c22122041c6af065101ee03e839500120ccc194806d00ee020c042807b096202241e4824881130e54194807706ce004c15183c7200e051488c8087a83a080203dc07d072a01ec1818329010e09242f7839500120ccc194912d0fd62104135807703020484a2380e70e720ba434c839120120b72043c07d072a0f2403b40858526054c0ac830310ca0922041c08501060c0c0b0815f0a020c7a041c07701064f5c124408580fa0e540048333065244b43f48f2700ee01ec18181a7010a0fc40078d1b25b5021619485a1063e4104031408380ee0594457831e80ff4274100407d80f2382416e407b86520aac975807703a201b400480bf05360bc402684d323e20a8c04e800f00664c4481f8322800300041de407780020bf2034c00104c1019600081a280bb00040c2405b8002060a02bc00102a901460008132809f00040854011800203ea004c051001200b436781d32496001418180a7005a013c008802d009e540c0c982a300a2002436781d324960e54194826b000a0c0c03987e910261f8c78287eb10820fbc1d0900703ca171c1a781030b160e3c1c6831f0e720ba42cc81410526038c02ac0c1026d014e06080c9057a08ea028c02d0ff6013e004802d24961b3c024c013072900f63fd802c801300b492590e5000a121c00481250e221c2c2ab402f8d3e00ba01cc6b50d4e0e5a016c001005a03ec355810a805b00040858027800242c200dd24b0aee003415781d108324a243f18867003a0aac00d8027005a074484783af283e18541d585131f21009e0e8819329ae009a016ce090885007e1468a8680370c0c1948395055e0a3400f81d309621a5494482dd0fd20f1c793855d1f8e2124599801b060d007601482af003a1064006802d003e535c01b828d08fa44d4301826f29ce2a1c85a812706c900b600e80279c12026200ec00d003e00743f48855257e0abc172401f855e007c1ed84eb02c6014200fc16500a207d200ecf27001a007c21d82af09620aac0068027078e2ccc2ae802d1f8e0072016d48907a9009e047953308d611c497486950465007e157801f2912023a012c69505a1007e157801f29120d2a00fc28d055e0aac00d801d8b1e0f6a00dc6651e4e4e146e48248801b00040aa800d066600a400cce0900bd003600680010872055400c801b018a00040aa8e090091006e0008155073a00660ea858107690046a768248801b00040aa844b001a0b2ca0f8483082a0122006c00103f60034704801116ba0f7402b83b503aa09ac0aa941f09a2199415180190bce1de43499035069e141c7cf91592346064c0608a79014a3d7c22640199c12046a008c00102aa43dc08d400d800240740aa40099c0a00ac162822901a1001e000819c80071a541644001801a000c000841f0012000c16890290006001c164800d8d2a0032004c0110006001c004907b0591004600e80098022) (q (ReplayFast.packedGroup 6 0x1ea032c029005a01ec18f8849225a139c2c2402d80520ca2015c3a50d5600aa00ac0150059000e00185808077000c01d406380e600b2029c00300a50186001811280bf0f0c016405d8006018a01cc0030071016e07a802c80b3346c0164057a83e00b202ac0031095014687b802c809f2a0c0164029805a000c014404da36e00b2024cff90059011e00180be8087134c016404180060e5a01ec003072900de001838a806b000c1bf403380060dca018c003056d00ae00182b4804f000c11d4025854600b2011c0030415007e051802c803b06c4016401b800606b200cc4cd0059003e01b802c801b42440164003805a000c147802d000600341e780c4801b00b400c80030002003400d924b000e0074033800f24260054062401b88ce0d342b18244801f00b421980c4801b00b4001800d018a10cc00782f0801b000c15583a6800700b4001800d1c120102006c003074a00b400183cb003a492c00382ab0b1e004c30a85210049000e00c800d0006382412c40039c1200b400e800d2496001c221804f005a492c003801d02a6005c006806f0fc63c141e782ab0272006c0018fe30062520c1a7801e8007000c00684430036008ca93802d079e00961468250804700b49258007003a054c00b806f0fd23c9ca0b85610fc6219c782803110c6017c0cc9483270a50e200dc02d2496001c00e8017001a110c01b941f004a117435e400d805a1a5433b800d0036000a006c00d1f42009a006c02d003a1a549258007055604e400b801900460eac12f94970019009e33b8695006500360a9800c804700b400c837b0026382402c801c801f00b4007801d8056010a00cc02b008600b400c802b28ae092401a924b000e005c00e8023002601540af806f0fd2204c0138193037a52241d4835f0755009e016801d00460064009924b0532446497a9533201e0132011ca0b0059007602b802d003200740d38013037a064c9258007002e00aca2b824900a201540af8f7306bd007600c900f0046004c016924b003a535c0234023918e00b200cd06300323e8401680190ad612ac1e3806100b500660169457005600d400c85c705be03bc0de81c11c120f8a00cc02d0056515c12480352496001c01380650d2a00641a882c107aa059c01182990abe0d5494b8348803300d4a2b802b0032009c2138043005a515c124924b000e00d4015806507e615ec01e801704da01d43f587e91082204c0f481eb069e064c0e085f50599009e024802c803300b4a2b8035084e0924015803d2496001c013801908320e941d4836900ba0fcc3a0855d13de28cc84185b70672040c0648be0804f00b401a85c705be13440134019805a00d403480190be901a601a9457049215ec60c40658d4e0aca01ec45b007a0f6a030c6a70d36110a02dc02d006a016c1604057806a015c160405d802e059441385970751016e847835480af1a541d4400380060da2028c025075500d601680350bda00ac02880ab034e05bc40d4051806a17b4028823900250146016803500a21d5c3a882ab0272492c00380570356023c87b834b05ca213c42d805b0442343c36c906f0c4643aa02dc02d055604e49258007097a0d8451585130c2e033c55a405780ae00d202cc0330d2a29d41194057805a492c00382ab027252242d38e090065014601a85ed00a1003e925800e80ab00b4925800705560f6c2c783a480a3140c0a1404d80aa0da201ac04d06d200d40288055805a004c925801c80a300b405581a7083617cc0b48210809b00b401a802b118e0132027d4890025013601680132496001ca4480439c12023a01ac0431c1200d2024c36900360e92021c02d055604e405581a7083617cc04b917f0426047c14a82d505ae027410c8495089a15142244035805a010c0158035207a00b4047924b000e005c0188041008e00cc2af85cd02c2209c0408248808f00b4164908f0419010e016802b01a6179c0778775283e00b49258007000201042b884d11ffa0aac09c808f0066005c34a8003250e08cc3f3802108ee1f7c023823f2292441a01ac02d002a423c0fc83ce80670264016402b855e00b2013c1bd013a0a6402c402382c611dc13687130c9229a200fc01f005900660de84d122c1004609a91c2801f5224003400d97c64662005c4db2705001e003800d003200b40148333001207cc2258439222d001e00680090bde07ca000c027049209d40058007001e0144000800500ae005c83a806902b601bc3f38853004601da000c00b001e01440038027049241d4034815b000a015c00b805d050e016c00091a90021009e005804f0016003c028800702ca001402b801700ea1f9c4298035001600ac01380108057002c0078051000a015c02e8287283a016a007c00b005601948ae80110d56013a003c00b000e003c02840078016001c0028057008600448a880328087002c027800500ae001c89687e710a65074795805b1f4201da01acf2b00ed001e005800680672d2c03b400f800e00ac1df8064801700cc007857700fa521c806800d006a002ca0f8042807708cc1058699075d003e01a84d1006600ec2b292b70e5e12ac00784ff1f5211340c39094807700d4019800b00fa403400682c9290e507c1bf820d03760dba005c00f00fa134405184ad0016015201ac1b30bd216fc78b8a79290e12d401a803b0ade) (ReplayFast.packedGroup 4 0xa00a400080130006015c003400380720172000c0010052002401e80030059002600280150a0e002c006848100110036000800500c1002e002803b0a0e048400c800f2492120424d804f00963cbc12e804d1af50026090800f003211940128059009a0074210400780461aac1d74005800a00ac004803f0042001c005801b0052004c23b800d002205240134011808200d40358561108600dc014854300250036006878b000e002c00d902900b90036005803900a9002e01780050056002401f800b0a86001c054400b800a0032003c0050056002401f806d008e113c003800b009200a400990ef00be3d7c02d400d8052004a005c0050056002403481bb283a110a003c0050056002400b800700164dd40dd82c8801700140158009002e00d40058036800f00140158009002e01b40108043001a00a403880130fc61f9c3f48f050fbe3c9c0038139006a00cc020850708ee1a9c02280550206004401880510ef2179c0138a41012a030416d4011a70a014c7f48248800f00140158009001a470a002c0050f16000402e40058052019c00280070002007c03282ad00c6023c008806980821a5401b4011800a00440034065807a0c1c03281d2803f007c4a54067a26e072c01481d30a06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35411 : (runProg 6 (evenMask 217) (s35411,get4 s35411 0) p35411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h74 h82 h85 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R Z4778 u8 8),Z819,Z819⟩,⟨Z1635,Z6548,Z1635,Z1635⟩,⟨(R Z2537 u81 81),(R Z7431 u118 118),(R Z2537 u81 81),(R Z2537 u81 81)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3719,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u82 Z1138 82),Z5100,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z1846 108),Z6736,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2815 56),Z7725,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z560,(R Z4044 u8 8),Z560,Z560⟩,⟨(R u27 Z1363 27),Z5718,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2155 108),Z6896,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z710 74),Z4504,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1513,(R Z6159 u118 118),Z1513,Z1513⟩,⟨(R Z2350 u38 38),(R Z7134 u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4835 u8 8),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1655,Z6598,Z1655,Z1655⟩,⟨(R u52 Z2604 52),(R (R Z7465 u104 104) u118 118),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨(R u85 Z1189 85),Z5165,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),Z6778,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2867 56),Z7758,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4180,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1392 91),Z5982,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2198 108),Z6973,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z739,Z4585,Z739,Z739⟩,⟨Z1533,Z6314,Z1533,Z1533⟩,⟨Z2382,(R Z7170 u118 118),Z2382,Z2382⟩,Z3277⟩⟩,⟨⟨⟨Z161,Z3603,Z161,Z161⟩,⟨(R u52 Z999 52),(R Z4869 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1734 u38 38),(R Z6624 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),Z7643,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1230,Z5276,Z1230,Z1230⟩,⟨(R u37 Z1971 37),(R Z6831 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),Z7790,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨(R u91 Z1425 91),Z6032,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),(R Z7011 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3174⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨Z1552,(R Z6462 u104 104),Z1552,Z1552⟩,⟨Z2432,Z7341,Z2432,Z2432⟩,Z3306⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3651,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5060,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1812,(R Z6701 u118 118),Z1812,Z1812⟩,⟨(R u101 Z2738 101),Z7676,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z3980 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5487,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),(R Z6857 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),(R Z7840 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z686,Z4404,Z686,Z686⟩,⟨(R u85 Z1487 85),Z6082,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2285 37),(R Z7065 u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3206 u118 118)⟩,⟨⟨Z793,(R Z4755 u8 8),Z793,Z793⟩,⟨(R u91 Z1591 91),(R Z6502 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2462 108),(R Z7372 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,(R Z4793 u8 8),Z823,Z823⟩,⟨Z1642,Z6561,Z1642,Z1642⟩,⟨(R u52 Z2552 52),Z7439,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3743,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1175 85),Z5128,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6742,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2853 u120 120),Z7735,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4084,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z5773,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6917,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z714 74),Z4524,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,Z6254,Z1519,Z1519⟩,⟨(R Z2355 u38 38),Z7140,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R Z4842 u8 8),Z936,Z936⟩,⟨Z1659,(R Z6607 u104 104),Z1659,Z1659⟩,⟨(R Z2642 u116 116),(R Z7476 u118 118),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z385,Z3816,Z385,Z385⟩,⟨Z1199,Z5177,Z1199,Z1199⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6787,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R Z7767 u118 118),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z608,Z4212,Z608,Z608⟩,⟨(R u27 Z1397 27),Z5996,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2222,Z6983,Z2222,Z2222⟩,(R u121 Z3136 121)⟩,⟨⟨Z753,Z4596,Z753,Z753⟩,⟨Z1538,Z6332,Z1538,Z1538⟩,⟨Z2401,Z7296,Z2401,Z2401⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3616,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1021,(R Z4887 u8 8),Z1021,Z1021⟩,⟨(R Z1761 u66 66),(R Z6628 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z7649 u118 118),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3868,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1238,Z5377,Z1238,Z1238⟩,⟨(R u101 Z1995 101),Z6839,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),(R Z7803 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4320,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z6054,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),Z7022,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3181⟩,⟨⟨Z773,Z4684,Z773,Z773⟩,⟨(R u27 Z1559 27),Z6474,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2437,(R Z7350 u118 118),Z2437,Z2437⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3670,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,Z5072,Z1110,Z1110⟩,⟨Z1817,Z6713,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7686 u118 118),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z512,(R Z3996 u8 8),Z512,Z512⟩,⟨Z1307,Z5591,Z1307,Z1307⟩,⟨Z2134,(R Z6862 u104 104),Z2134,Z2134⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z698 74),Z4428,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨(R u101 Z2310 101),(R Z7074 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3210 u118 118)⟩,⟨⟨Z800,(R Z4761 u8 8),Z800,Z800⟩,⟨(R u91 Z1598 91),Z6512,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2468 108),Z7383,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z827,(R Z4806 u8 8),Z827,Z827⟩,⟨Z1647,Z6568,Z1647,Z1647⟩,⟨(R u82 Z2577 82),Z7448,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨Z326,Z3749,Z326,Z326⟩,⟨Z1180,Z5146,Z1180,Z1180⟩,⟨(R u37 Z1885 37),Z6747,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2857 u120 120),Z7740,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4112,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u74 Z2163 74),Z6927,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z721,Z4544,Z721,Z721⟩,⟨Z1525,Z6270,Z1525,Z1525⟩,⟨Z2374,(R Z7146 u104 104),Z2374,Z2374⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R Z4856 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6612 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7481,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z393,Z3835,Z393,Z393⟩,⟨(R u56 Z1205 56),Z5191,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z1957 u104 104) u118 118),Z6792,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 Z2875 56),(R (R Z7773 u104 104) u118 118),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨(R u27 Z1401 27),Z6008,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),(R Z6998 u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨Z1542,(R Z6340 u118 118),Z1542,Z1542⟩,⟨Z2418,(R Z7304 u118 118),Z2418,Z2418⟩,Z3291⟩⟩,⟨⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z1032,(R Z4895 u8 8),Z1032,Z1032⟩,⟨Z1773,(R Z6662 u118 118),Z1773,Z1773⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z7657 u118 118),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3876,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1248,Z5405,Z1248,Z1248⟩,⟨(R u101 Z1999 101),Z6846,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),(R (R Z7809 u104 104) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨Z1457,Z6062,Z1457,Z1457⟩,⟨(R u108 Z2270 108),Z7029,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3187⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨(R u27 Z1566 27),(R Z6484 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2444,(R Z7359 u118 118),Z2444,Z2444⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3692,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z5081,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1822,(R Z6723 u104 104),Z1822,Z1822⟩,⟨(R u56 Z2766 56),(R Z7702 u118 118),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1344 82),Z5616,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6873,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z702 74),Z4448,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1505,Z6105,Z1505,Z1505⟩,⟨(R u101 Z2317 101),(R Z7110 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234⟩,⟨⟨Z806,(R Z4769 u8 8),Z806,Z806⟩,⟨Z1621,Z6533,Z1621,Z1621⟩,⟨Z2477,Z7390,Z2477,Z2477⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z922 82),(R Z4827 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1651,Z6582,Z1651,Z1651⟩,⟨(R u52 Z2595 52),Z7456,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3756,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1184,Z5154,Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z6773,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2863 56),(R Z7746 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),(R Z6938 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u108 Z3097 108)⟩,⟨⟨Z728,Z4568,Z728,Z728⟩,⟨Z1529,Z6288,Z1529,Z1529⟩,⟨Z2378,(R Z7160 u118 118),Z2378,Z2378⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),(R Z4861 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6620 u104 104) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7488,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R Z402 u104 104),Z3854,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u56 Z1216 56),Z5220,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1961 37),Z6823,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2879 56),Z7785,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z640,Z4271,Z640,Z640⟩,⟨(R u91 Z1421 91),Z6022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),(R Z7006 u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3158⟩,⟨⟨Z763,Z4644,Z763,Z763⟩,⟨Z1547,Z6457,Z1547,Z1547⟩,⟨Z2428,Z7334,Z2428,Z2428⟩,Z3297⟩⟩,⟨⟨⟨Z186,Z3641,Z186,Z186⟩,⟨(R u85 Z1077 85),Z4981,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1789,Z6668,Z1789,Z1789⟩,⟨Z2700,(R Z7665 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z497 74),Z3881,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1253 u120 120),Z5457,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u57 Z2067 57),Z6851,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),(R (R Z7816 u104 104) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4380,Z679,Z679⟩,⟨Z1476,(R Z6071 u104 104),Z1476,Z1476⟩,⟨(R u108 Z2274 108),Z7036,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3197⟩,⟨⟨Z784,Z4732,Z784,Z784⟩,⟨(R u91 Z1584 91),Z6494,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2451,Z7364,Z2451,Z2451⟩,Z3341⟩⟩,⟨⟨⟨Z288,Z3713,Z288,Z288⟩,⟨(R u85 Z1129 85),Z5086,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u52 Z1830 52),Z6729,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2808 56),(R Z7710 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4024 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5671,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6881 u118 118),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z706,Z4472,Z706,Z706⟩,⟨Z1509,(R Z6138 u104 104),Z1509,Z1509⟩,⟨Z2341,Z7118,Z2341,Z2341⟩,Z3245⟩,⟨⟨Z814,(R Z4774 u8 8),Z814,Z814⟩,⟨Z1629,(R Z6539 u104 104),Z1629,Z1629⟩,⟨(R u57 Z2493 57),Z7425,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R Z4782 u8 8),Z820,Z820⟩,⟨Z1636,Z6550,Z1636,Z1636⟩,⟨Z2541,Z7434,Z2541,Z2541⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3722,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1148,Z5117,Z1148,Z1148⟩,⟨Z1848,Z6737,Z1848,Z1848⟩,⟨Z2821,(R Z7730 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z565,(R Z4048 u8 8),Z565,Z565⟩,⟨(R u27 Z1365 27),Z5736,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6898 u118 118),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z711,Z4512,Z711,Z711⟩,⟨Z1515,(R Z6160 u118 118),Z1515,Z1515⟩,⟨(R Z2351 u38 38),Z7135,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4836 u8 8),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1656,Z6600,Z1656,Z1656⟩,⟨Z2632,(R Z7466 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z381,Z3805,Z381,Z381⟩,⟨(R u85 Z1190 85),Z5171,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),Z6781,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2868 56),(R Z7760 u118 118),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z605 74),Z4184,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),Z5986,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2201 108),(R Z6974 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z742,Z4587,Z742,Z742⟩,⟨Z1534,(R Z6318 u104 104),Z1534,Z1534⟩,⟨Z2388,(R Z7171 u118 118),Z2388,Z2388⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u52 Z1008 52),(R Z4874 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1735 u38 38),(R Z6625 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),(R Z7644 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,Z5361,Z1232,Z1232⟩,⟨(R u37 Z1972 37),Z6833,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7794 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z4304,Z656,Z656⟩,⟨(R u91 Z1426 91),Z6038,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R (R Z7013 u104 104) u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3175⟩,⟨⟨Z770,Z4668,Z770,Z770⟩,⟨Z1553,(R Z6463 u104 104),Z1553,Z1553⟩,⟨Z2433,Z7343,Z2433,Z2433⟩,Z3309⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3661,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5065,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1813,(R Z6702 u118 118),Z1813,Z1813⟩,⟨(R u101 Z2740 101),(R Z7679 u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z3984 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5492,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6858 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R Z7841 u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z687,Z4412,Z687,Z687⟩,⟨(R u85 Z1493 85),Z6084,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2291 37),Z7067,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3207⟩,⟨⟨Z796,(R Z4756 u8 8),Z796,Z796⟩,⟨(R u91 Z1592 91),(R Z6503 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,(R (R Z7374 u104 104) u118 118),Z2464,Z2464⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z824,(R Z4794 u8 8),Z824,Z824⟩,⟨Z1644,Z6562,Z1644,Z1644⟩,⟨(R u52 Z2553 52),(R Z7441 u118 118),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3745,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1176 85),Z5131,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1879 37),Z6743,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2854 u120 120),Z7736,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4088,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),Z5774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,Z6921,Z2160,Z2160⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z715 74),Z4528,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1520,Z6258,Z1520,Z1520⟩,⟨Z2361,(R Z7142 u118 118),Z2361,Z2361⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),(R Z4843 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6608 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),Z7477,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1201,Z5180,Z1201,Z1201⟩,⟨(R u101 Z1936 101),Z6788,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7768,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u108 Z609 108),Z4216,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),(R Z5998 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),(R Z6984 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z754,Z4600,Z754,Z754⟩,⟨Z1539,(R Z6337 u118 118),Z1539,Z1539⟩,⟨Z2404,Z7297,Z2404,Z2404⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3619,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z1026 82),(R Z4889 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1762 u66 66),Z6654,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u52 Z2661 52),Z7650,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3873,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1239,Z5379,Z1239,Z1239⟩,⟨(R u101 Z1996 101),(R Z6840 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),(R (R Z7805 u104 104) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4327,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1430 91),Z6056,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),(R Z7024 u118 118),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3182⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨(R u27 Z1560 27),(R Z6481 u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2438,(R Z7354 u104 104),Z2438,Z2438⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z5073,Z1111,Z1111⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨(R u56 Z2755 56),(R Z7689 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u10 10),Z5598,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2138 u44 44),Z6869,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z699,Z4432,Z699,Z699⟩,⟨Z1502,Z6096,Z1502,Z1502⟩,⟨(R u101 Z2311 101),(R Z7079 u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3211⟩,⟨⟨(R Z801 u8 8),(R Z4762 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,(R Z6521 u118 118),Z1606,Z1606⟩,⟨Z2471,(R Z7385 u118 118),Z2471,Z2471⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z828,(R Z4811 u8 8),Z828,Z828⟩,⟨Z1648,(R Z6570 u104 104),Z1648,Z1648⟩,⟨(R u82 Z2587 82),(R Z7450 u118 118),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z331,Z3750,Z331,Z331⟩,⟨Z1181,Z5149,Z1181,Z1181⟩,⟨(R (R u37 Z1888 37) u38 38),Z6768,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2858,(R Z7742 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z592 74),Z4116,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),Z5782,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,Z6931,Z2170,Z2170⟩,(R Z3075 u44 44)⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1526,(R Z6282 u118 118),Z1526,Z1526⟩,⟨Z2375,(R (R Z7149 u104 104) u118 118),Z2375,Z2375⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R Z4857 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6617 u104 104) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),Z7482,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z396,Z3837,Z396,Z396⟩,⟨(R u56 Z1208 56),Z5192,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1958,Z6819,Z1958,Z1958⟩,⟨(R u56 (R u52 Z2876 52) 56),(R Z7774 u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z621,Z4232,Z621,Z621⟩,⟨(R u27 Z1402 27),Z6010,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2254 108),Z7000,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z759,Z4620,Z759,Z759⟩,⟨Z1543,Z6348,Z1543,Z1543⟩,⟨Z2424,Z7305,Z2424,Z2424⟩,Z3293⟩⟩,⟨⟨⟨Z176,Z3635,Z176,Z176⟩,⟨(R Z1040 u116 116),(R Z4901 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1786,(R Z6663 u118 118),Z1786,Z1786⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7661 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u74 Z491 74),Z3878,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1250 u120 120),Z5409,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2000 101),Z6847,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),(R Z7810 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z673,Z4348,Z673,Z673⟩,⟨(R Z1469 u21 21),Z6066,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2271 108),Z7030,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3188⟩,⟨⟨Z778,Z4708,Z778,Z778⟩,⟨(R u27 Z1570 27),Z6486,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2445,Z7360,Z2445,Z2445⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3696,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),Z5082,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1824 52),Z6725,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 Z2768 56),(R Z7706 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4012 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1345 74),Z5625,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6875 u118 118),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z703 74),Z4460,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1506,Z6106,Z1506,Z1506⟩,⟨(R u101 Z2320 101),Z7112,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3239⟩,⟨⟨Z808,(R Z4771 u8 8),Z808,Z808⟩,⟨Z1622,Z6534,Z1622,Z1622⟩,⟨(R u108 Z2480 108),(R Z7395 u118 118),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3543,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z924 82),(R Z4828 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1652,(R Z6590 u118 118),Z1652,Z1652⟩,⟨(R u52 Z2597 52),Z7460,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3757,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1186 85),Z5155,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),Z6774,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7747 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4148,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),Z5954,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),Z6940,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3100 u116 116)⟩,⟨⟨Z729,Z4572,Z729,Z729⟩,⟨Z1530,Z6302,Z1530,Z1530⟩,⟨Z2379,Z7161,Z2379,Z2379⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),(R Z4862 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,(R Z6621 u104 104),Z1712,Z1712⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z7635 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R Z403 u104 104),Z3858,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u56 Z1219 56),Z5221,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1962 37),(R Z6826 u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2915 57),Z7786,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z642,Z4272,Z642,Z642⟩,⟨(R u91 Z1422 91),Z6026,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),Z7007,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3166⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨Z1549,Z6458,Z1549,Z1549⟩,⟨Z2429,(R Z7335 u104 104),Z2429,Z2429⟩,Z3300⟩⟩,⟨⟨⟨Z187,Z3642,Z187,Z187⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5005,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1791,Z6672,Z1791,Z1791⟩,⟨(R u37 Z2703 37),(R Z7666 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z501 74),Z3883,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5462,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2074 57),(R Z6853 u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,(R Z7817 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z680,Z4384,Z680,Z680⟩,⟨Z1477,(R Z6072 u104 104),Z1477,Z1477⟩,⟨(R u108 Z2275 108),Z7056,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3200⟩,⟨⟨Z787,(R Z4738 u8 8),Z787,Z787⟩,⟨(R u91 Z1585 91),Z6495,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,(R Z7367 u118 118),Z2455,Z2455⟩,Z3351⟩⟩,⟨⟨⟨Z289,Z3715,Z289,Z289⟩,⟨(R u82 Z1132 82),Z5091,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1831,Z6730,Z1831,Z1831⟩,⟨(R u56 Z2810 56),(R Z7711 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4028 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1351 82),Z5688,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u74 Z2150 74),(R Z6882 u118 118),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2979 121)⟩,⟨⟨Z707,Z4476,Z707,Z707⟩,⟨Z1510,(R Z6140 u104 104),Z1510,Z1510⟩,⟨Z2342,(R Z7120 u104 104),Z2342,Z2342⟩,Z3246⟩,⟨⟨Z815,(R Z4775 u8 8),Z815,Z815⟩,⟨Z1630,(R Z6540 u104 104),Z1630,Z1630⟩,⟨(R u57 Z2499 57),(R Z7426 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z821,(R Z4783 u8 8),Z821,Z821⟩,⟨Z1640,(R Z6558 u118 118),Z1640,Z1640⟩,⟨(R u52 Z2544 52),(R Z7436 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3724,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1158,Z5120,Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z6739,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2843,(R Z7731 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z570,Z4060,Z570,Z570⟩,⟨(R u27 Z1372 27),Z5760,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2157 108),Z6899,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z712,Z4516,Z712,Z712⟩,⟨Z1516,Z6246,Z1516,Z1516⟩,⟨(R Z2353 u38 38),Z7136,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z4837 u8 8),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1657,(R Z6605 u104 104),Z1657,Z1657⟩,⟨Z2639,(R Z7467 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z382,Z3810,Z382,Z382⟩,⟨Z1193,Z5175,Z1193,Z1193⟩,⟨(R u101 Z1899 101),Z6782,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2869 56),Z7761,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4196,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1395 27),Z5990,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z6977,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z751,Z4588,Z751,Z751⟩,⟨Z1536,(R Z6320 u104 104),Z1536,Z1536⟩,⟨Z2389,Z7172,Z2389,Z2389⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3614,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1016 82),(R Z4883 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1737 u38 38),(R Z6626 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7646,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1233,Z5375,Z1233,Z1233⟩,⟨(R u37 Z1973 37),(R Z6836 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R Z7795 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨(R u91 Z1427 91),Z6042,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),(R Z7014 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3178⟩,⟨⟨Z771,Z4672,Z771,Z771⟩,⟨(R u27 Z1554 27),(R Z6464 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2434,(R Z7345 u104 104),Z2434,Z2434⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3663,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1095,Z5066,Z1095,Z1095⟩,⟨Z1814,(R Z6704 u118 118),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7680,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z3988 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5493,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R (R Z6860 u104 104) u118 118),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R Z7846 u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z691,Z4420,Z691,Z691⟩,⟨Z1496,(R Z6090 u118 118),Z1496,Z1496⟩,⟨(R u101 Z2304 101),Z7070,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z798 u8 8),(R Z4757 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6504 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2465,(R Z7375 u104 104),Z2465,Z2465⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z825,(R Z4796 u8 8),Z825,Z825⟩,⟨Z1645,Z6564,Z1645,Z1645⟩,⟨(R u52 Z2555 52),(R Z7445 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3746,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1177 85),Z5136,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1880 37),(R Z6745 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2855 u120 120),(R Z7738 u118 118),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4096,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z5776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2161 74),(R Z6924 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z716 74),Z4532,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1521,(R Z6262 u104 104),Z1521,Z1521⟩,⟨Z2365,Z7143,Z2365,Z2365⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R Z4847 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6610 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2645 u116 116),Z7478,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨Z1202,Z5184,Z1202,Z1202⟩,⟨(R u101 Z1938 101),(R Z6790 u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2873 56),(R Z7770 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u108 Z610 108),Z4220,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),(R Z6000 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z6986,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z755,Z4604,Z755,Z755⟩,⟨Z1540,(R Z6338 u118 118),Z1540,Z1540⟩,⟨Z2405,(R Z7299 u104 104),Z2405,Z2405⟩,Z3283⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,⟨(R u82 Z1027 82),(R Z4891 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1763 u66 66),Z6656,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u52 Z2662 52),(R Z7652 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,Z5381,Z1241,Z1241⟩,⟨(R u101 Z1997 101),Z6843,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2936 121),(R Z7806 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4328,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1446,Z6058,Z1446,Z1446⟩,⟨(R u108 Z2268 108),Z7026,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3183⟩,⟨⟨Z775,Z4692,Z775,Z775⟩,⟨(R u27 Z1564 27),(R Z6482 u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2439,Z7356,Z2439,Z2439⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1115,Z5076,Z1115,Z1115⟩,⟨Z1819,Z6720,Z1819,Z1819⟩,⟨Z2758,Z7691,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z522 27),(R Z4004 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5601,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6871 u118 118),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z700,Z4436,Z700,Z700⟩,⟨Z1503,Z6098,Z1503,Z1503⟩,⟨(R u101 Z2313 101),Z7081,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3219⟩,⟨⟨(R Z803 u8 8),(R Z4765 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,(R Z6522 u118 118),Z1618,Z1618⟩,⟨(R u108 Z2473 108),Z7387,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3475,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z829,(R Z4812 u8 8),Z829,Z829⟩,⟨Z1649,(R Z6572 u104 104),Z1649,Z1649⟩,⟨(R (R Z2588 u116 116) u118 118),Z7452,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z334,Z3752,Z334,Z334⟩,⟨Z1182,Z5151,Z1182,Z1182⟩,⟨(R u101 Z1889 101),Z6770,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z7743 u104 104),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u74 Z593 74),Z4120,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),Z5788,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,Z6934,Z2181,Z2181⟩,(R u108 Z3090 108)⟩,⟨⟨Z726,Z4560,Z726,Z726⟩,⟨Z1527,(R Z6284 u118 118),Z1527,Z1527⟩,⟨Z2376,(R Z7150 u104 104),Z2376,Z2376⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R Z4858 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6618 u104 104) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),(R Z7486 u118 118),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z400,Z3840,Z400,Z400⟩,⟨(R u56 Z1210 56),Z5214,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1959 37),Z6820,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R Z7775 u104 104),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z622,Z4244,Z622,Z622⟩,⟨(R u27 Z1403 27),(R Z6018 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2255 108),(R Z7001 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z760,Z4624,Z760,Z760⟩,⟨Z1545,Z6450,Z1545,Z1545⟩,⟨Z2425,Z7306,Z2425,Z2425⟩,Z3294⟩⟩,⟨⟨⟨Z184,Z3637,Z184,Z184⟩,⟨(R u85 Z1070 85),Z4906,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1787,(R Z6664 u118 118),Z1787,Z1787⟩,⟨(R u56 (R u52 Z2666 52) 56),(R Z7662 u104 104),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u74 Z492 74),Z3879,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1251 u120 120),Z5436,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2028 56),(R Z6848 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2941 121),(R Z7811 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z674,Z4360,Z674,Z674⟩,⟨Z1470,(R Z6069 u104 104),Z1470,Z1470⟩,⟨(R u108 Z2272 108),(R Z7034 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3194⟩,⟨⟨Z781,Z4724,Z781,Z781⟩,⟨(R u27 Z1571 27),Z6490,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z7361,Z2449,Z2449⟩,Z3337⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3707,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5083,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,⟨(R Z2778 u38 38),(R Z7707 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4016 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5636,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 Z2144 108),Z6876,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z704 74),Z4464,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1507,Z6122,Z1507,Z1507⟩,⟨(R u101 Z2322 101),Z7113,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3240⟩,⟨⟨Z809,(R Z4772 u8 8),Z809,Z809⟩,⟨Z1626,Z6536,Z1626,Z1626⟩,⟨(R Z2485 u104 104),(R Z7396 u118 118),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R u82 Z927 82),(R Z4829 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1653,(R Z6592 u118 118),Z1653,Z1653⟩,⟨(R u52 Z2600 52),(R Z7462 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3762,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1187 85),Z5156,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1894 101),(R Z6776 u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7756 u118 118),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u74 Z602 74),Z4152,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),Z5966,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),(R Z6943 u118 118),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3105⟩,⟨⟨Z732,Z4580,Z732,Z732⟩,⟨Z1531,Z6308,Z1531,Z1531⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨Z139,Z3599,Z139,Z139⟩,⟨(R Z985 u81 81),(R Z4866 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1726,(R Z6622 u104 104),Z1726,Z1726⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7638,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R Z404 u104 104),Z3859,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1222 u8 8),Z5237,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),Z6829,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2917 57),(R Z7788 u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z643,Z4276,Z643,Z643⟩,⟨(R u91 Z1423 91),Z6028,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z7008,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3172⟩,⟨⟨Z765,Z4652,Z765,Z765⟩,⟨Z1550,Z6459,Z1550,Z1550⟩,⟨Z2430,Z7337,Z2430,Z2430⟩,Z3302⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3644,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5020,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1799,(R Z6678 u118 118),Z1799,Z1799⟩,⟨(R u37 Z2708 37),Z7673,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z504 74),Z3886,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5472,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z6854,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R Z7834 u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4388,Z681,Z681⟩,⟨(R u85 Z1481 85),Z6078,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2276,Z7058,Z2276,Z2276⟩,Z3203⟩,⟨⟨Z789,(R Z4749 u8 8),Z789,Z789⟩,⟨(R u91 Z1586 91),Z6498,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2458 u44 44),Z7369,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3352⟩⟩,⟨⟨⟨Z293,Z3716,Z293,Z293⟩,⟨(R u82 Z1133 82),Z5092,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u52 Z1834 52),Z6732,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 Z2811 56),(R Z7720 u118 118),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4032 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1352 74),Z5691,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2152 74),Z6889,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z708 74),Z4488,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1511,Z6148,Z1511,Z1511⟩,⟨Z2345,(R Z7129 u104 104),Z2345,Z2345⟩,Z3247⟩,⟨⟨Z817,(R Z4776 u8 8),Z817,Z817⟩,⟨Z1631,Z6545,Z1631,Z1631⟩,⟨(R u121 Z2516 121),Z7428,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z822,(R Z4789 u8 8),Z822,Z822⟩,⟨Z1641,(R Z6560 u118 118),Z1641,Z1641⟩,⟨Z2547,Z7438,Z2547,Z2547⟩⟩,⟨⟨Z300,Z3742,Z300,Z300⟩,⟨(R Z1170 u21 21),Z5125,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1859 108),(R Z6740 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R Z7733 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z582,Z4080,Z582,Z582⟩,⟨(R u27 Z1377 27),Z5767,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6900,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z713,Z4520,Z713,Z713⟩,⟨Z1518,Z6250,Z1518,Z1518⟩,⟨(R Z2354 u38 38),(R Z7137 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 (R Z935 u66 66) 82),(R Z4838 u8 8),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1658,(R Z6606 u104 104),Z1658,Z1658⟩,⟨(R Z2641 u116 116),Z7474,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z384,Z3811,Z384,Z384⟩,⟨Z1194,Z5176,Z1194,Z1194⟩,⟨(R u101 Z1901 101),(R Z6785 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R Z7766 u118 118),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4204,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1396 27),Z5994,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),(R Z6979 u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z752,Z4592,Z752,Z752⟩,⟨Z1537,Z6328,Z1537,Z1537⟩,⟨Z2392,Z7295,Z2392,Z2392⟩,Z3280⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3615,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1018 82),(R Z4886 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1760 u66 66),(R Z6627 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7647,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3866,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨(R u37 Z1974 37),Z6837,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7796,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z6044,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),(R Z7015 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3180⟩,⟨⟨Z772,Z4676,Z772,Z772⟩,⟨(R u27 Z1558 27),Z6470,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,Z7347,Z2435,Z2435⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,Z5071,Z1109,Z1109⟩,⟨Z1815,(R Z6706 u118 118),Z1815,Z1815⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7685 u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z3992 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5550,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,(R Z6861 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R Z7852 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4424,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1500,(R Z6092 u118 118),Z1500,Z1500⟩,⟨(R u101 Z2307 101),Z7071,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z799 u8 8),(R Z4758 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),Z6510,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2467 108),(R Z7376 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z826,(R Z4802 u8 8),Z826,Z826⟩,⟨Z1646,Z6566,Z1646,Z1646⟩,⟨Z2558,Z7447,Z2558,Z2558⟩⟩,⟨⟨(R Z324 u8 8),Z3747,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1178 85),Z5141,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1881 37),Z6746,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2856 u120 120),Z7739,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z590 u44 44),Z4100,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),Z5778,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2162 74),Z6926,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z717,Z4536,Z717,Z717⟩,⟨Z1524,(R Z6264 u104 104),Z1524,Z1524⟩,⟨Z2371,Z7144,Z2371,Z2371⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),(R Z4852 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6611 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R Z7480 u118 118),Z2646,Z2646⟩⟩,⟨⟨Z391,Z3833,Z391,Z391⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨(R u101 Z1940 101),Z6791,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2874 56),(R Z7771 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u108 Z611 108),Z4224,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),Z6006,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),(R Z6993 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z757,Z4612,Z757,Z757⟩,⟨Z1541,(R Z6339 u118 118),Z1541,Z1541⟩,⟨Z2406,Z7301,Z2406,Z2406⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,⟨(R u82 Z1029 82),(R Z4892 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1765,(R Z6661 u118 118),Z1765,Z1765⟩,⟨(R u52 Z2663 52),Z7654,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1244,Z5403,Z1244,Z1244⟩,⟨(R u101 Z1998 101),(R Z6845 u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R Z7807 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4332,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1447,Z6060,Z1447,Z1447⟩,⟨(R u108 Z2269 108),(R Z7028 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3184⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨(R u27 Z1565 27),(R Z6483 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2443,Z7357,Z2443,Z2443⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3691,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5078,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u52 Z1821 52),Z6722,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 Z2764 56),(R Z7697 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4007 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1332 u10 10) u18 18),Z5606,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6872,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z701,Z4444,Z701,Z701⟩,⟨Z1504,Z6100,Z1504,Z1504⟩,⟨(R u101 Z2316 101),Z7109,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨Z805,(R Z4766 u8 8),Z805,Z805⟩,⟨Z1620,(R Z6523 u118 118),Z1620,Z1620⟩,⟨(R u108 Z2474 108),(R Z7389 u118 118),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3539,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z920 82),(R Z4826 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1650,Z6578,Z1650,Z1650⟩,⟨Z2594,(R Z7453 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z347 u69 69),Z3754,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1183,Z5152,Z1183,Z1183⟩,⟨(R u101 Z1890 101),(R Z6771 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2862 56),(R (R Z7745 u104 104) u118 118),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4128,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1387 91),Z5845,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2188,Z6935,Z2188,Z2188⟩,(R u108 Z3094 108)⟩,⟨⟨Z727,Z4564,Z727,Z727⟩,⟨Z1528,Z6286,Z1528,Z1528⟩,⟨Z2377,(R Z7151 u104 104),Z2377,Z2377⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R Z4859 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6619 u104 104) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),(R Z7487 u118 118),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z401 u104 104),Z3841,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u56 Z1214 56),Z5215,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1960 37),(R Z6821 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7784 u118 118),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z639,Z4252,Z639,Z639⟩,⟨(R u27 Z1404 27),(R Z6020 u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z7004,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3155⟩,⟨⟨Z761,Z4632,Z761,Z761⟩,⟨Z1546,Z6454,Z1546,Z1546⟩,⟨Z2427,Z7333,Z2427,Z2427⟩,Z3296⟩⟩,⟨⟨⟨Z185,Z3639,Z185,Z185⟩,⟨(R u85 Z1072 85),Z4930,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1788,Z6666,Z1788,Z1788⟩,⟨(R u52 Z2667 52),(R (R Z7664 u104 104) u118 118),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u74 Z495 74),Z3880,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1252 u120 120),Z5447,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6850,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R (R Z7815 u104 104) u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z675,Z4364,Z675,Z675⟩,⟨(R u85 Z1475 85),(R Z6070 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2273 108),(R Z7035 u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3196⟩,⟨⟨Z783,Z4728,Z783,Z783⟩,⟨(R u91 Z1580 91),Z6493,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2450,(R Z7362 u104 104),Z2450,Z2450⟩,Z3339⟩⟩,⟨⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5085,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u52 Z1828 52),(R Z6728 u118 118),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2806,(R (R Z7709 u104 104) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),(R Z4020 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1349 74),Z5656,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2145 108),Z6877,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z705,Z4468,Z705,Z705⟩,⟨Z1508,Z6128,Z1508,Z1508⟩,⟨Z2329,(R Z7115 u118 118),Z2329,Z2329⟩,Z3241⟩,⟨⟨Z811,(R Z4773 u8 8),Z811,Z811⟩,⟨Z1628,(R Z6538 u104 104),Z1628,Z1628⟩,⟨(R u57 Z2490 57),Z7424,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z4831 u8 8),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1654,Z6594,Z1654,Z1654⟩,⟨(R u52 Z2601 52),(R Z7463 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1188 85),Z5162,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1895 101),Z6777,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7757,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u74 Z603 74),Z4168,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1391 91),Z5970,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2197 108),Z6945,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z733,Z4584,Z733,Z733⟩,⟨Z1532,Z6310,Z1532,Z1532⟩,⟨Z2381,(R Z7164 u118 118),Z2381,Z2381⟩,Z3276⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨Z989,(R Z4867 u8 8),Z989,Z989⟩,⟨(R Z1733 u38 38),(R Z6623 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2655 52),(R Z7640 u118 118),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z405 u104 104),Z3860,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1229,Z5261,Z1229,Z1229⟩,⟨(R u37 Z1970 37),Z6830,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2924 57),Z7789,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z644,Z4292,Z644,Z644⟩,⟨(R u91 Z1424 91),Z6030,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),(R Z7010 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3173⟩,⟨⟨Z766,Z4656,Z766,Z766⟩,⟨Z1551,(R Z6461 u104 104),Z1551,Z1551⟩,⟨Z2431,(R Z7340 u118 118),Z2431,Z2431⟩,Z3303⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3645,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5058,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1801,(R Z6680 u118 118),Z1801,Z1801⟩,⟨(R Z2722 u21 21),(R Z7675 u118 118),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z3976 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5481,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),Z6855,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7836,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,Z4400,Z685,Z685⟩,⟨Z1483,Z6080,Z1483,Z1483⟩,⟨(R u37 Z2278 37),(R Z7060 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3205 u118 118)⟩,⟨⟨Z790,(R Z4751 u8 8),Z790,Z790⟩,⟨(R u91 Z1590 91),(R Z6501 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2460 u44 44),(R Z7371 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3718,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1135,Z5095,Z1135,Z1135⟩,⟨(R u52 Z1837 52),Z6733,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 Z2813 56),(R Z7724 u118 118),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4040 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5716,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 Z2154 108),(R Z6893 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z709 74),Z4492,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1512,(R Z6158 u118 118),Z1512,Z1512⟩,⟨Z2348,Z7131,Z2348,Z2348⟩,Z3251⟩,⟨⟨Z818,(R Z4777 u8 8),Z818,Z818⟩,⟨Z1632,Z6546,Z1632,Z1632⟩,⟨(R u121 Z2519 121),Z7429,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35411 ok35411)
