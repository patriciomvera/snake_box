import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s22164 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 130304007577765) (lf 9371720695450234617886) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738501) (lf 120958896275516) (lf 14832738501) (lf 14832738501)) (lf 8121131109)) (node (node (lf 5436219405) (lf 1134993976845107230) (lf 5436219405) (lf 5436219405)) (node (lf 516153) (lf 9372080991117006307372) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 114362363281476) (lf 15101255833) (lf 15101255833)) (lf 141304224719037)) (node (node (lf 120409073901723) (lf 963877535526600768) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 122055186694156) (lf 106115557187757) (lf 106115557187757)) (lf 105785658228184424664121374) (lf 3195149)) (node (node (lf 99517145063587) (lf 7895963154052764991516) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630403) (lf 84672327663636) (lf 1630403) (lf 1630403)) (lf 1071983720075411622) (lf 3195205))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 7895981175048344272936) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 122059079008326) (lf 7449731087) (lf 7449731087)) (lf 16443547861)) (node (node (lf 83418980840616371656237060) (lf 1135014319756378152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 9298167918430513791028) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 122059750096976) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 14093889002893577404478)) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 8117414146134136815628) (lf 139100905906333) (lf 139100905906333)) (lf 70925010329681) (lf 3244315)) (node (node (lf 6912598055) (lf 7822203199355556839452) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 8191147083631627206676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 110016824868412175078228012) (lf 3293521))) (node (node (node (lf 13490135175) (lf 878288799225069596) (lf 13490135175) (lf 13490135175)) (node (lf 3288719405) (lf 6862999537914772619308) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 1818718) (lf 5839167571) (lf 5839167571)) (lf 8389615675)) (node (node (lf 10671562903) (lf 878304193596047406) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 9298185950421209350228) (lf 16711622809) (lf 16711622809)) (lf 14967070875) (lf 70927023611969)) (node (node (lf 8117414155484147122316) (lf 1135030264486920288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 6936642382528994508814) (lf 12953575599) (lf 12953575599)) (lf 15504023779) (lf 3162411)) (node (node (lf 97318121824421) (lf 9371783744745506291740) (lf 97318121824421) (lf 97318121824421)) (node (lf 876611) (lf 1261594) (lf 876611) (lf 876611)) (lf 17114718383) (lf 3211615))) (node (node (node (lf 112161729912970) (lf 1116999920441557020) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953460909) (lf 8265096202707324796972) (lf 12953460909) (lf 12953460909)) (node (lf 14295802005) (lf 8707854084876131860516) (lf 14295802005) (lf 14295802005)) (lf 70926889361469)) (node (node (lf 1253527) (lf 1008913530995081268) (lf 1253527) (lf 1253527)) (node (lf 33539064504349) (lf 6051198665889813790732) (lf 33539064504349) (lf 33539064504349)) (lf 139103322218709) (lf 17249050817)) (node (node (lf 999903581552459926) (lf 9371846792941266337816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705568816) (lf 8117414147233648443406) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 134705543946405) (lf 3506487)) (node (node (lf 3288702989) (lf 9371954881531346681884) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 1343524) (lf 1925259) (lf 1925259)) (lf 140753461969072) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 9371846796239801221150) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 130854501072956) (lf 14832738445) (lf 14832738445)) (lf 8389566549)) (node (node (lf 10403094675) (lf 878296496611885096) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 8265096203806836424750) (lf 319511) (lf 319511)) (node (lf 15101239497) (lf 130855037943876) (lf 15101239497) (lf 15101239497)) (lf 139104664527037)) (node (node (lf 8043618171440365453450) (lf 1116999922857476160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 140746884644876) (lf 103916399599773) (lf 103916399599773)) (lf 140202833862815) (lf 3162383)) (node (node (lf 99517413531813) (lf 6420241642551826022428) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 107762072190996) (lf 55531042054213) (lf 55531042054213)) (lf 16040960235) (lf 3342661))) (node (node (node (lf 4630814725) (lf 878300893584719896) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155279) (lf 9371720700947792756776) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 140750776959046) (lf 14027448463) (lf 14027448463)) (lf 2039929)) (node (node (lf 117110136316053) (lf 878304193461829676) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705081) (lf 9298167921729048674362) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 9445795929609149972560) (lf 1794139) (lf 1794139)) (lf 141304358985919)) (node (node (lf 103914386186389) (lf 1117009268907638868) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 107761535320076) (lf 1564735) (lf 1564735)) (lf 1585337444088922192) (lf 3490077)) (node (node (lf 15503532199) (lf 9150368772665060474908) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 107762072190996) (lf 1646665) (lf 1646665)) (lf 16980484325) (lf 3539285))) (node (node (node (lf 13423149190) (lf 878296495806578716) (lf 13423149190) (lf 13423149190)) (node (lf 35737416605737) (lf 7822257251347178405932) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1933420) (lf 14430134419) (lf 14430134419)) (lf 16980599019)) (node (node (lf 14429642899) (lf 963877534318641198) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 9150612004428334268512) (lf 138001394393243) (lf 138001394393243)) (lf 1810525) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 1135032463510175844) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8117261024846317568014) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 3309867)) (node (node (lf 11879653541) (lf 9298059818845317169180) (lf 11879653541) (lf 11879653541)) (node (lf 1679555) (lf 8707655920994969059354) (lf 1679555) (lf 1679555)) (lf 16040960209) (lf 3514795))) (node (node (node (lf 3154370575) (lf 878296495940796446) (lf 3154370575) (lf 3154370575)) (node (lf 33538930286613) (lf 9371900847131911159852) (lf 33538930286613) (lf 33538930286613)) (node (lf 1540282755446358038) (lf 7674728336952530599984) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 114852675792889672658288700)) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 84671790792716) (lf 68723570860061) (lf 68723570860061)) (lf 9298167940976811344076) (lf 17248821441)) (node (node (lf 11208532131) (lf 7379409283991684235292) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 107761669537806) (lf 141300197744817) (lf 141300197744817)) (lf 1099004218327990436) (lf 3440955)) (node (node (lf 7315234853) (lf 9298275991627431346204) (lf 7315234853) (lf 7315234853)) (node (lf 7315529805) (lf 107763951239216) (lf 7315529805) (lf 7315529805)) (lf 1007699) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025444) (lf 9150611968144450551838) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376005711) (lf 120959433146436) (lf 6376005711) (lf 6376005711)) (lf 7852433461)) (node (node (lf 1220629) (lf 878307491728326696) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 9298185929530488422446) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 120959567364166) (lf 14295834777) (lf 14295834777)) (lf 9445872513900345000124)) (node (node (lf 33537051025429) (lf 963880284506996808) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138589) (lf 8117306059743079727116) (lf 106115557138589) (lf 106115557138589)) (lf 8265145767599913156766) (lf 3277077)) (node (node (lf 810742502202319010) (lf 7379472334386467536924) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8412670172896167502018) (lf 122055723565076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846282987) (lf 3195211))) (node (node (node (lf 1368199) (lf 954870333587488792) (lf 1368199) (lf 1368199)) (node (lf 855780697969049742) (lf 8265096200508301541416) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040845519) (lf 129756331606096) (lf 16040845519) (lf 16040845519)) (lf 206716776947768)) (node (node (lf 954862087250813074) (lf 963877534184423468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622761) (lf 9371900862525073948744) (lf 12416622761) (lf 12416622761)) (lf 6107586587) (lf 1153061709118423230)) (node (node (lf 121508719730843) (lf 1026938375871692886) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 8707800028486463782924) (lf 8523358271) (lf 8523358271)) (lf 15101321425) (lf 3227941)) (node (node (lf 15503515783) (lf 7084360458003596869660) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 129752305074196) (lf 14027399367) (lf 14027399367)) (lf 9298226494919463764140) (lf 3490135))) (node (node (node (lf 1171595) (lf 878307490923020316) (lf 1171595) (lf 1171595)) (node (lf 97318524526761) (lf 9371783753541599313964) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509879364) (lf 140753327095916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114816731)) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 137451571470490) (lf 9372081019704308629600) (lf 137451571470490) (lf 137451571470490)) (lf 53332555767837) (lf 141304359002305)) (node (node (lf 87421577519247) (lf 1144040762276560998) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 107761669537806) (lf 17114325151) (lf 17114325151)) (lf 59930162274341) (lf 3424565)) (node (node (lf 3959808045) (lf 9150539909450900865052) (lf 3959808045) (lf 3959808045)) (node (lf 1695939) (lf 8117504225823265783834) (lf 1695939) (lf 1695939)) (lf 16040730801) (lf 3408231))) (node (node (node (lf 783713206178758790) (lf 878307491057238046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716797751741415444) (lf 9371909854331165917228) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14967038151) (lf 8707854091473201627184) (lf 14967038151) (lf 14967038151)) (lf 141304224768237)) (node (node (lf 10404224882845128286226) (lf 963877535123947578) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221912093) (lf 8191048000041778364428) (lf 35738221912093) (lf 35738221912093)) (lf 9298154428528259072156) (lf 3293443)) (node (node (lf 29140078370853) (lf 8412426952121298173980) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545776) (lf 9445723835731228196878) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61029808136231) (lf 3244349)) (node (node (lf 59926672416805) (lf 6420223629252828135454) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167947789) (lf 122057602613296) (lf 5167947789) (lf 5167947789)) (lf 2007267) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 130855037943876) (lf 7449731143) (lf 7449731143)) (lf 16712114357)) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465954029718) (lf 7896071253637961613364) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711950489) (lf 130855172161606) (lf 16711950489) (lf 16711950489)) (lf 2089087)) (node (node (lf 51131384569883) (lf 1117002671837872200) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 8117360102938608271372) (lf 139101174472861) (lf 139101174472861)) (lf 9371950412022486253726) (lf 3490073)) (node (node (lf 1026919682631073957) (lf 9150359765465805717532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964839618) (lf 140747421515796) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13429788191944845590604) (lf 3342667))) (node (node (node (lf 13355835527) (lf 1035935126880305176) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 8264925065921484406828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 1802332) (lf 6510223433) (lf 6510223433)) (lf 2056315)) (node (node (lf 2080579607) (lf 1116999921515298860) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 9372081006510169096264) (lf 12953526425) (lf 12953526425)) (lf 14832853203) (lf 70927023841377)) (node (node (lf 846763051944411276) (lf 1144031966183538774) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 129751768203276) (lf 4228243487) (lf 4228243487)) (lf 17248821457) (lf 3408169)) (node (node (lf 10920724719606218145828) (lf 8264979100320919928860) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646789) (lf 107762474844186) (lf 1646789) (lf 1646789)) (lf 13503584176538449985582) (lf 3195229))) (node (node (node (lf 5167751181) (lf 963877533110681628) (lf 5167751181) (lf 5167751181)) (node (lf 11879702697) (lf 9150485875051465343020) (lf 11879702697) (lf 11879702697)) (node (lf 14295916741) (lf 8117414159328276348964) (lf 14295916741) (lf 14295916741)) (lf 9372081034554964132026)) (node (node (lf 1261038683667218452) (lf 878307492533633076) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026797) (lf 78074720927756) (lf 35738222026797) (lf 35738222026797)) (lf 105181121531399715726983244) (lf 141304358772929)) (node (node (lf 122606218043535) (lf 7084252369413516525592) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 129751902421006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 130307497681061) (lf 3359031)) (node (node (lf 1342130966965354530) (lf 9371909845535072895004) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 108862657576996) (lf 1794243) (lf 1794243)) (lf 17248690353) (lf 3244397))) (node (node (node (lf 7600842271574514024582) (lf 1026927928028200990) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925860) (lf 9150611975841031946284) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711868629) (lf 108864268189756) (lf 16711868629) (lf 16711868629)) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 1135014320964337722) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810925) (lf 107761535320076) (lf 68723570810925) (lf 68723570810925)) (lf 69825498701911) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 6346436651858344083484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620096901296) (lf 6493947549655459119124) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 131407143297191) (lf 3440961)) (node (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432133) (lf 140749300564016) (lf 14027432133) (lf 14027432133)) (lf 1859795) (lf 3408249))))) (node (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 103915728511117) (lf 7084360459103108497438) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 122058407919676) (lf 15906480325) (lf 15906480325)) (lf 8121131093)) (node (node (lf 149536802717708) (lf 1135014319085289502) (lf 149536802717708) (lf 149536802717708)) (node (lf 466967) (lf 9150422825756193669166) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 120959433146436) (lf 16711868617) (lf 16711868617)) (lf 141304224653533)) (node (node (lf 6862900449933387776138) (lf 1008913531800387648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 1146892) (lf 106115557187741) (lf 106115557187741)) (lf 123710025195679) (lf 3244301)) (node (node (lf 125905424130211) (lf 8264898035527627112476) (lf 125905424130211) (lf 125905424130211)) (node (lf 1728707) (lf 90169885884436) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 3227973))) (node (node (node (lf 4630618117) (lf 878288798956634136) (lf 4630618117) (lf 4630618117)) (node (lf 4228243471) (lf 8264916056523206393896) (lf 4228243471) (lf 4228243471)) (node (lf 14027448519) (lf 1622086) (lf 14027448519) (lf 14027448519)) (lf 16443547829)) (node (node (lf 99516071190675) (lf 1144021519011135528) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 8265006138411358617658) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 8781650092559614853200) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 14093889002893577273406)) (node (node (lf 10478164998020038606868) (lf 1008922877850550356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7084401006900703232156) (lf 103363488743436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70925010313297) (lf 3277083)) (node (node (lf 11342766243) (lf 7895990175650529263644) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 8707655917696434176020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429788191944442740780) (lf 3391829))) (node (node (node (lf 13490266265) (lf 756690508633669660) (lf 13490266265) (lf 13490266265)) (node (lf 35737416622121) (lf 7084360466799689891884) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 129757271130206) (lf 6107603027) (lf 6107603027)) (lf 8523833435)) (node (node (lf 10268893319) (lf 878307492130979886) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 9150593984532266614870) (lf 1531963) (lf 1531963)) (lf 14698569883) (lf 70926889590881)) (node (node (lf 990895282651824268) (lf 1144037463741677664) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575583) (lf 8117234003248553295886) (lf 12953575583) (lf 12953575583)) (lf 15772459235) (lf 3195179)) (node (node (lf 11342766245) (lf 7822284264148849655836) (lf 11342766245) (lf 11342766245)) (node (lf 876635) (lf 129752707727386) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 3318163))) (node (node (node (lf 918828892453707914) (lf 1135014318951071772) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460905) (lf 8412670155297269645356) (lf 12953460905) (lf 12953460905)) (node (lf 16443416725) (lf 130852890460196) (lf 16443416725) (lf 16443416725)) (lf 68726792364093)) (node (node (lf 12416393365) (lf 1026927929504596020) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 6936642381429482881036) (lf 68723570860085) (lf 68723570860085)) (lf 123709890928797) (lf 141304224555201)) (node (node (lf 999903581552459918) (lf 6198817663272125448220) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664571351088) (lf 103363622961166) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1099008066820260036) (lf 3522871)) (node (node (lf 7315267629) (lf 9150611967044938924060) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 129753378816036) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 140753327751344) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884133) (lf 9371900839435329765406) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 140750105870396) (lf 15906480269) (lf 15906480269)) (lf 8389566517)) (node (node (lf 10403111059) (lf 878297596123529256) (lf 10403111059) (lf 10403111059)) (node (lf 1396149973103722518) (lf 9298113871936450363438) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711950549) (lf 8191291226307494019142) (lf 16711950549) (lf 16711950549)) (lf 139104664395965)) (node (node (lf 8043618172539877081226) (lf 1135014321366990912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 6493992581253686394892) (lf 139100906021037) (lf 139100906021037)) (lf 122610245099679) (lf 3211535)) (node (node (lf 125905692598437) (lf 6641602571436743295004) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 108861583835156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906726115) (lf 3162439))) (node (node (node (lf 4764852231) (lf 878304192119652376) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 7895990182247599030312) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 120960238452816) (lf 14966972615) (lf 14966972615)) (lf 206716776947828)) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 9298185936127558189114) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 129757271130206) (lf 6376104027) (lf 6376104027)) (lf 141304358887647)) (node (node (lf 121506572230805) (lf 1135023667417153620) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 108861046964236) (lf 4362592315) (lf 4362592315)) (lf 1585337444088905808) (lf 3440927)) (node (node (lf 11745419427) (lf 9297942725255005323292) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 8117504222524730900500) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 3359063))) (node (node (node (lf 109962438312070) (lf 878297595318222876) (lf 109962438312070) (lf 109962438312070)) (node (lf 3288703017) (lf 8412553061706957799468) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 1949806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599003)) (node (node (lf 10671546503) (lf 1008913530592428078) (lf 10671546503) (lf 10671546503)) (node (lf 104466222637210) (lf 9298185957018279116896) (lf 104466222637210) (lf 104466222637210)) (lf 53332555817045) (lf 141304359002361)) (node (node (lf 10551816850382935736334) (lf 1144039662764933220) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 8781343811501069385742) (lf 17114325179) (lf 17114325179)) (lf 1876069) (lf 3326251)) (node (node (lf 12416524453) (lf 9371846795140289593372) (lf 12416524453) (lf 12416524453)) (node (lf 1794253) (lf 8781442897289941483546) (lf 1794253) (lf 1794253)) (lf 16040960177) (lf 3539297))) (node (node (node (lf 5301985295) (lf 878297595452440606) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 8265105209906579554348) (lf 33538661720085) (lf 33538661720085)) (node (lf 1540278906820018198) (lf 8781532981377116962864) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 114852675792889672121417788)) (node (node (lf 32437673631771) (lf 878307492936286266) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977645) (lf 6493947545257412608012) (lf 35738221977645) (lf 35738221977645)) (lf 8265136760400524181660) (lf 9482770506747171569856)) (node (node (lf 15235063971) (lf 7822131141761518780444) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 8781532962685419290638) (lf 141300197728433) (lf 141300197728433)) (lf 9003074083391570215076) (lf 3506491)) (node (node (lf 4094009357) (lf 9372062967922403770396) (lf 4094009357) (lf 4094009357)) (node (lf 5436448781) (lf 108863462883376) (lf 5436448781) (lf 5436448781)) (lf 811091) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025420) (lf 9371972897029367824414) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 122058944790596) (lf 7449747535) (lf 7449747535)) (lf 16980582645)) (node (node (lf 29139004465171) (lf 900827139132686376) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564839) (lf 7084387492795500675124) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 122059079008326) (lf 16711852185) (lf 16711852185)) (lf 9445872513899808129212)) (node (node (lf 51129237069845) (lf 1008916280780783688) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472885) (lf 90169349013516) (lf 139101174472885) (lf 139101174472885)) (lf 9371954918371161194654) (lf 3375385)) (node (node (lf 1026915284316102818) (lf 7822194192156302082076) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 954875284611965122) (lf 1212436) (lf 954875284611965122) (lf 954875284611965122)) (lf 1126030764565946594) (lf 3244363))) (node (node (node (lf 1630343) (lf 963877532842246168) (lf 1630343) (lf 1630343)) (node (lf 1071961176731410598) (lf 9298113868637915480104) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972559) (lf 130855843250256) (lf 14966972559) (lf 14966972559)) (lf 17249018101)) (node (node (lf 954862087519248530) (lf 1008913530458210348) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622745) (lf 9371909869724328706120) (lf 12416622745) (lf 12416622745)) (lf 8255135771) (lf 1153061708313116862)) (node (node (lf 103914386137229) (lf 1035945575126450262) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341807) (lf 120955675049996) (lf 4228341807) (lf 4228341807)) (lf 17248821471) (lf 3309861)) (node (node (lf 8486285992611741450374) (lf 7084387479601361141788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646791) (lf 130851816718356) (lf 1646791) (lf 1646791)) (lf 1957999) (lf 3539287))) (node (node (node (lf 1269899) (lf 900805696709787676) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 7822320301741961707564) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 140753461313646) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114816699)) (node (node (lf 1261038683667218452) (lf 1135014320159031342) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 137451705688218) (lf 5682236762817187397644) (lf 137451705688218) (lf 137451705688218)) (lf 68725987057693) (lf 17249067257)) (node (node (lf 122606218076311) (lf 1135043458626453624) (lf 122606218076311) (lf 122606218076311)) (node (lf 9371810785588751483038) (lf 120955809267726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 64328208785445) (lf 3473717)) (node (node (lf 1342104577880981538) (lf 9298113862040845713436) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794255) (lf 96768029491236) (lf 1794255) (lf 1794255)) (lf 17248919761) (lf 3424615))) (node (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996881045) (lf 8412724198492798189612) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 8707863098672456384560) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224768221)) (node (node (lf 10404368998033204142098) (lf 1008913531397734458) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311917) (lf 90169349013516) (lf 68723839311917) (lf 68723839311917)) (lf 9298167940976408625308) (lf 3318163)) (node (node (lf 55528357437477) (lf 9150296715071022415900) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151800) (lf 129751902421006) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1612349146651181094) (lf 3350935)) (node (node (lf 59927477755949) (lf 9150341752166807830558) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315628109) (lf 1441840) (lf 7315628109) (lf 7315628109)) (lf 2007251) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 3288719375) (lf 6420241649148895789096) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 140750642741316) (lf 5302181903) (lf 5302181903)) (lf 16980549861)) (node (node (lf 46732801187861) (lf 1026927928699289640) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8265006135112823734324) (lf 1515577) (lf 1515577)) (node (lf 16711753881) (lf 120960238452816) (lf 16711753881) (lf 16711753881)) (lf 70927023824991)) (node (node (lf 33537050976269) (lf 1135017070347386952) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 96766418878476) (lf 103915996946589) (lf 103915996946589)) (lf 1843297) (lf 3522841)) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 6493992585651732906004) (lf 56630687899719) (lf 56630687899719)) (lf 13429788191944845590572) (lf 3178833))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 9150368781461153497132) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 129757136912476) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8523849851)) (node (node (lf 5838675991) (lf 1135014320024813612) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 8412724220483030745172) (lf 16711688377) (lf 16711688377)) (lf 16846135515) (lf 70927023841345)) (node (node (lf 990878240020267148) (lf 1026943873429831776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 130851279847436) (lf 8523341871) (lf 8523341871)) (lf 1153045214564942032) (lf 3424553)) (node (node (lf 1333091880732508196) (lf 8412553052910864777244) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1712329) (lf 108861986488346) (lf 1712329) (lf 1712329)) (lf 17114718439) (lf 3277149))) (node (node (node (lf 9887797121271134789636) (lf 1008892087766876188) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12953460911) (lf 9298059827641410191404) (lf 12953460911) (lf 12953460911)) (node (lf 14832804037) (lf 8707709969688055742500) (lf 14832804037) (lf 14832804037)) (lf 2072701)) (node (node (lf 153935386189846) (lf 900827139937992756) (lf 153935386189846) (lf 153935386189846)) (node (lf 35738222026781) (lf 8707502790911056789516) (lf 35738222026781) (lf 35738222026781)) (lf 105180088500219139439820828) (lf 17249050873)) (node (node (lf 122608365592719) (lf 7084360455804573614104) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288241712) (lf 7231916388498450808846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 125909316706469) (lf 3408183)) (node (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 114360215797796) (lf 1925315) (lf 1925315)) (lf 140753462198480) (lf 3260781))) (node (node (node (lf 3288457229) (lf 1035935127282958366) (lf 3288457229) (lf 3288457229)) (node (lf 1098981675520925844) (lf 9298185928430976794668) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430150809) (lf 120958896275516) (lf 14430150809) (lf 14430150809)) (lf 139105067049149)) (node (node (lf 102815008792731) (lf 1144021520219095098) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810909) (lf 108861046964236) (lf 68723570810909) (lf 68723570810909)) (lf 53332690001951) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 6420223628153316507676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 6936669407425293664276) (lf 565315) (lf 565315)) (lf 130857387704518) (lf 3522881)) (node (node (lf 59927477723149) (lf 8264916051025648255006) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832771277) (lf 107764756545596) (lf 14832771277) (lf 14832771277)) (lf 137455329886418) (lf 3424633))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 9297996769550045495326) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 1540156) (lf 13758931085) (lf 13758931085)) (lf 8121131061)) (node (node (lf 1204243) (lf 1144001176099864606) (lf 1204243) (lf 1204243)) (node (lf 516135) (lf 9298059828740921819182) (lf 516135) (lf 516135)) (node (lf 14430052505) (lf 122058944790596) (lf 14430052505) (lf 14430052505)) (lf 141304224522429)) (node (node (lf 8043492070650799079562) (lf 1026927930309902400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472891) (lf 129751768203276) (lf 139101174472891) (lf 139101174472891)) (lf 140202833862871) (lf 3293453)) (node (node (lf 99517413499043) (lf 9297915703657241051164) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 96766955749396) (lf 1859779) (lf 1859779)) (lf 893035) (lf 3260741))) (node (node (node (lf 2483200005) (lf 878296495538143256) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 9150359772062875484200) (lf 7449468943) (lf 7449468943)) (node (lf 14966989007) (lf 129755660517446) (lf 14966989007) (lf 14966989007)) (lf 16443416757)) (node (node (lf 99516339658901) (lf 878297596391964716) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 9371846811632964010042) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253129368) (lf 129756331606096) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 14093889002892771967038)) (node (node (lf 10478164998020038606860) (lf 1026937276360065108) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808194401697964) (lf 7674728317161321299980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1585320401457348688) (lf 3293467)) (node (node (lf 11745435815) (lf 8264925057125391384604) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 8117414150532183326740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484331) (lf 3424597))) (node (node (node (lf 11275534470) (lf 878294296783290396) (lf 11275534470) (lf 11275534470)) (node (lf 3288719401) (lf 7084387488397454164012) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 130856782774366) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 14429659287) (lf 900827139535339566) (lf 14429659287) (lf 14429659287)) (node (lf 4094124059) (lf 9150611998930776129622) (lf 4094124059) (lf 4094124059)) (lf 16846119067) (lf 70926889590849)) (node (node (lf 1302559) (lf 1035953271707844708) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 81373390077966) (lf 17114341567) (lf 17114341567)) (lf 15369789603) (lf 3244331)) (node (node (lf 11879653543) (lf 7822320292945868685340) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063703106) (lf 8117360110635189665818) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 9372022478413690945710) (lf 3408225))) (node (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 9150539918246993887276) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9003002017000365523092) (lf 140748495257636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672658419804)) (node (node (lf 1253525) (lf 1116999922052169780) (lf 1253525) (lf 1253525)) (node (lf 33539064438813) (lf 8117234002149041668108) (lf 33539064438813) (lf 33539064438813)) (lf 139103322218653) (lf 17249018081)) (node (node (lf 999903581552427150) (lf 6346391615862070296604) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691421873) (lf 7674728318260832927758) (lf 106115691421873) (lf 106115691421873)) (lf 1099008066820260004) (lf 3359035)) (node (node (lf 4094009381) (lf 9298185919634883772444) (lf 4094009381) (lf 4094009381)) (node (lf 5436448837) (lf 130852890460196) (lf 5436448837) (lf 5436448837)) (lf 1007733) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 9371909846634584522782) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 108864805060676) (lf 1695823) (lf 1695823)) (lf 7852564565)) (node (node (lf 14161240211) (lf 878300894658461736) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 9298167915131978907694) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 114362497499206) (lf 15101239449) (lf 15101239449)) (lf 139104127525053)) (node (node (lf 1286173) (lf 1144021520621748288) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 6936714439023520940044) (lf 139100906021021) (lf 139100906021021)) (lf 140202699579551) (lf 3293455)) (node (node (lf 125906229469349) (lf 6862963500321660567580) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 114359142055956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 3211591))) (node (node (node (lf 1171591) (lf 878307490654584856) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 8264925063722461151272) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 122059750096976) (lf 16040714439) (lf 16040714439)) (lf 1693423836756607032)) (node (node (lf 810733705035423890) (lf 900827139401121836) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639513) (lf 9371846814931498893376) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 130857722298476) (lf 6241869851) (lf 6241869851)) (lf 1153061709118554334)) (node (node (lf 103914386186381) (lf 1144030866671910996) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 8117504218126684389388) (lf 4362592303) (lf 4362592303)) (lf 15101321437) (lf 3490079)) (node (node (lf 15503515811) (lf 9371729701549977747484) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 120956211920916) (lf 13490512069) (lf 13490512069)) (lf 16980484269) (lf 3408215))) (node (node (node (lf 13423149208) (lf 878300893853155356) (lf 13423149208) (lf 13423149208)) (node (lf 4362477613) (lf 9150422824656682041388) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 2097280) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 14429708439) (lf 1026927929101942830) (lf 14429708439) (lf 14429708439)) (node (lf 137451705696443) (lf 9371981940512506298464) (lf 137451705696443) (lf 137451705696443)) (lf 68725987057755) (lf 17249067261)) (node (node (lf 10551960982613777399830) (lf 1117019164512288870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 96766553096206) (lf 12819226783) (lf 12819226783)) (lf 59930162520133) (lf 3375413)) (node (node (lf 12416589993) (lf 8265096193911231774748) (lf 12416589993) (lf 12416589993)) (node (lf 1925325) (lf 8117414153830718210074) (lf 1925325) (lf 1925325)) (lf 17248936145) (lf 3457381))) (node (node (node (lf 9961593105864873598982) (lf 878300893987373086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716799950966136868) (lf 9150548925446248644652) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540282755446259734) (lf 7674737344151785357360) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 114852565098911132447113276)) (node (node (lf 50031738724379) (lf 900827140340645946) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977629) (lf 6936669403027247153164) (lf 35738221977629) (lf 35738221977629)) (lf 9298167940976811344028) (lf 3162371)) (node (node (lf 124255955353763) (lf 7895918118056491204636) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197695665) (lf 8707800029585975410702) (lf 141300197695665) (lf 141300197695665)) (lf 1099008066820014244) (lf 3522875)) (node (node (lf 7315365933) (lf 9372080982320913285148) (lf 7315365933) (lf 7315365933)) (node (lf 6241755205) (lf 114361021104176) (lf 6241755205) (lf 6241755205)) (lf 1666398940121808978) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 9150620975343705309214) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 1605700) (lf 5436465167) (lf 5436465167)) (lf 16712114405)) (node (node (lf 29139004497941) (lf 954870334661230632) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 8264979113515059462196) (lf 1564823) (lf 1564823)) (node (lf 16711950537) (lf 8781650087062056714310) (lf 16711950537) (lf 16711950537)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 1026930679290298440) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 8707601870102859120652) (lf 106115557073053) (lf 106115557073053)) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 1026919682362613922) (lf 8264916049926136627228) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1026932878649893058) (lf 129752305074196) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941613) (lf 3260747))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082833550) (lf 9298167911833444024360) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 140751448047696) (lf 16040714383) (lf 16040714383)) (lf 16712114361)) (node (node (lf 954862087519273109) (lf 1026927928967725100) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 9371954905720602493000) (lf 16711622837) (lf 16711622837)) (lf 104576584825608357357961242) (lf 2105473)) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 9445723834631716569100) (lf 4228341791) (lf 4228341791)) (lf 15101305041) (lf 3326245)) (node (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 96767358402586) (lf 14027399365) (lf 14027399365)) (lf 69826438291503) (lf 3490139))) (node (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 8265042159511796252716) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509764628) (lf 8707655926492527198244) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16846250171)) (node (node (lf 153933305790484) (lf 1144021519413788718) (lf 153933305790484) (lf 153933305790484)) (node (lf 1548349) (lf 78074720927756) (lf 1548349) (lf 1548349)) (lf 68725718556749) (lf 17249067233)) (node (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 122055320911886) (lf 1581121) (lf 1581121)) (lf 13134604253569890156580) (lf 3506485)) (node (node (lf 1342130966160048162) (lf 9371900838335818137628) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 103365099356196) (lf 1925327) (lf 1925327)) (lf 17248919729) (lf 3457383))) (node (node (node (lf 927837190347636870) (lf 954870333990141982) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702322458773) (lf 9298167914032467279916) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 8781713125362212110384) (lf 15101255893) (lf 15101255893)) (lf 141304224768189)) (node (node (lf 10404369013426501156891) (lf 1026927929907249210) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311901) (lf 96766418878476) (lf 68723839311901) (lf 68723839311901)) (lf 1826911) (lf 3326211)) (node (node (lf 55528894308389) (lf 9297870667660967264284) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151792) (lf 84672327663636) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1612349146650951718) (lf 3375425)) (node (node (lf 59926672416781) (lf 9371702681051725103134) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241755149) (lf 129754184122416) (lf 6241755149) (lf 6241755149)) (lf 2056419) (lf 3252619)))) (node (node (node (node (lf 873787397950750854) (lf 3506559) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7449485359) (lf 6862963506918730334248) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 114362497499206) (lf 7449862223) (lf 7449862223)) (lf 16980549845)) (node (node (lf 83418980840614172431630340) (lf 1035935127954047016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 9371810779537410097204) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227720) (lf 8707854109065387671632) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023726687)) (node (node (lf 51129237020685) (lf 1144024264971190339) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 8707655913298387664908) (lf 139100905971885) (lf 139100905971885)) (lf 53332690051153) (lf 3162395)) (node (node (lf 3154452519) (lf 9371720694350722990108) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 8117306064141126238228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13429720636300764741676) (lf 3211601))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 9297942734051098345516) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206729) (lf 130856648556636) (lf 15101206729) (lf 15101206729)) (lf 8389615723)) (node (node (lf 5838659603) (lf 1144021519279570988) (lf 5838659603) (lf 5838659603)) (node (lf 12416524441) (lf 9150593983432754987092) (lf 12416524441) (lf 12416524441)) (lf 14832853147) (lf 70927023808609)) (node (node (lf 990895282651873428) (lf 1035951072684589152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 5682263785514463297550) (lf 8523341855) (lf 8523341855)) (lf 6913040483) (lf 3457321)) (node (node (lf 1333096278779019300) (lf 9150422815860589019164) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 876621) (lf 120956614574106) (lf 876621) (lf 876621)) (lf 16040911055) (lf 3293533))) (node (node (node (lf 94568470126730) (lf 1008913529384468508) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751766697) (lf 9371846803936382615596) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 108862657576996) (lf 14832803989) (lf 14832803989)) (lf 70926889492573)) (node (node (lf 153935386189844) (lf 954870335466537012) (lf 153935386189844) (lf 153935386189844)) (node (lf 68723839311931) (lf 5682263784414951669772) (lf 68723839311931) (lf 68723839311931)) (lf 105181121531399715726917660) (lf 141304224751809)) (node (node (lf 855771350710796430) (lf 9150395792063801491480) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 8191147080333092323342) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 134706081079493) (lf 3424567)) (node (node (lf 3288703013) (lf 9150593952646429409308) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 120957285662756) (lf 1925339) (lf 1925339)) (lf 140753462198448) (lf 3309933))) (node (node (node (lf 5435940877) (lf 1116979578335592478) (lf 5435940877) (lf 5435940877)) (node (lf 1098979476296204436) (lf 9298276000423524368428) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101255881) (lf 130854501072956) (lf 15101255881) (lf 15101255881)) (lf 141304224719085)) (node (node (lf 120407194837147) (lf 900827140743299136) (lf 120407194837147) (lf 120407194837147)) (node (lf 95507501207548606221221916) (lf 114358605185036) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 69825498701855) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 6862945485923151052828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 7674539170375017906196) (lf 581699) (lf 581699)) (lf 130857387704486) (lf 3547567)) (node (node (lf 103915728511141) (lf 9150359766565317345310) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906513101) (lf 108864268189756) (lf 15906513101) (lf 15906513101)) (lf 2007157) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 9371783745845017919518) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 129754989428796) (lf 15906611405) (lf 15906611405)) (lf 8389566565)) (node (node (lf 1812111379) (lf 1144021518340046878) (lf 1812111379) (lf 1812111379)) (node (lf 516119) (lf 9371846805035894243374) (lf 516119) (lf 516119)) (node (lf 16711868569) (lf 129755526299716) (lf 16711868569) (lf 16711868569)) (lf 139104664527069)) (node (node (lf 8043618172539944263818) (lf 1035935129564659776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399665325) (lf 130851279847436) (lf 103916399665325) (lf 103916399665325)) (lf 123710025162911) (lf 3326221)) (node (node (lf 125906229436579) (lf 9371702679952213475356) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 103364025614356) (lf 1613893) (lf 1613893)) (lf 909419) (lf 3293509))) (node (node (node (lf 4630683653) (lf 878297595049787416) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 9297933724652820332584) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730831) (lf 130855172161606) (lf 16040730831) (lf 16040730831)) (lf 9298276040562678857908)) (node (node (lf 117108525703317) (lf 878300894926897196) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 9298122885732774887482) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867118911640) (lf 130855843250256) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 14093884496544365527102)) (node (node (lf 86322065875085) (lf 1035944475614822484) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808194401632412) (lf 8117450174931155845132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1585337444088922204) (lf 3326235)) (node (node (lf 11342766215) (lf 8412499009715336232988) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 103364025614356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104127639725) (lf 3490133))) (node (node (node (lf 13423018118) (lf 774704907143184412) (lf 13423018118) (lf 13423018118)) (node (lf 4362477615) (lf 7379535393577343860780) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 140752387571806) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 10671546515) (lf 954870335063883822) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751533025091610) (lf 9372081014206750490710) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9224371956933029675162) (lf 70926889394241)) (node (node (lf 52228882915351) (lf 1117018065000661092) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 6936669404126758780942) (lf 12819325103) (lf 12819325103)) (lf 15772475619) (lf 3260715)) (node (node (lf 101716705222821) (lf 8265042150715703230492) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695949) (lf 8191147086930162090010) (lf 1695949) (lf 1695949)) (lf 17248936173) (lf 3490145))) (node (node (node (lf 3154239495) (lf 878294296917508126) (lf 3154239495) (lf 3154239495)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7305793455477668479024) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419772)) (node (node (lf 1515673) (lf 1135014320561684532) (lf 1515673) (lf 1515673)) (node (lf 68723570860077) (lf 81373255860236) (lf 68723570860077) (lf 68723570860077)) (lf 139103053717661) (lf 17249018049)) (node (node (lf 303139) (lf 6420178592157042720796) (lf 303139) (lf 303139)) (node (lf 141300197744829) (lf 8117450176030667472910) (lf 141300197744829) (lf 141300197744829)) (lf 1062975421309026468) (lf 3391803)) (node (node (lf 3020201997) (lf 9371972895929856196636) (lf 3020201997) (lf 3020201997)) (node (lf 6241787981) (lf 103365904662576) (lf 6241787981) (lf 6241787981)) (lf 958547) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 9298167906335885885470) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 114362363281476) (lf 5436465223) (lf 5436465223)) (lf 7852564533)) (node (node (lf 945840594210685075) (lf 878304193193394216) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515687) (lf 9371954891426951331886) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 8781587036667273412678) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345131196)) (node (node (lf 15944730714125) (lf 954873085252239432) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557138605) (lf 7231862344203410636812) (lf 106115557138605) (lf 106115557138605)) (lf 9371954918371161194702) (lf 3440913)) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 120956211920916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943843) (lf 3162443))) (node (node (node (lf 1237127) (lf 900827138058944536) (lf 1237127) (lf 1237127)) (node (lf 131403384938639) (lf 9371846801737359360040) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 1704016) (lf 13893165199) (lf 13893165199)) (lf 206716307144760)) (node (node (lf 954848893111279762) (lf 954870334929666092) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 140753327095916) (lf 6376087579) (lf 6376087579)) (lf 1153061709118554302)) (node (node (lf 121506572230797) (lf 1008923977362178134) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 114358605185036) (lf 4362592287) (lf 4362592287)) (lf 123710025212113) (lf 3178789)) (node (node (lf 15503581351) (lf 6862999529118679597084) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 122055723565076) (lf 13490512069) (lf 13490512069)) (lf 139104127590573) (lf 3424599))) (node (node (node (lf 1155211) (lf 878304192388087836) (lf 1155211) (lf 1155211)) (node (lf 4362477609) (lf 9297996777246626889772) (lf 4362477609) (lf 4362477609)) (node (lf 51132995510293) (lf 130857722298476) (lf 51132995510293) (lf 51132995510293)) (lf 17114816747)) (node (node (lf 14429642887) (lf 1035935128356700206) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261210) (lf 9372063005305799114848) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 10551960982613777367054) (lf 1135033563021803622) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325167) (lf 103363622961166) (lf 17114325167) (lf 17114325167)) (lf 55531981545509) (lf 3391797)) (node (node (lf 828759099802173604) (lf 8412670146501176623132) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1679499) (lf 103364428267546) (lf 1679499) (lf 1679499)) (lf 17248936113) (lf 3359079))) (node (node (node (lf 113811198828687) (lf 878304192522305566) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716799950966136852) (lf 9298122878036193493036) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430134471) (lf 8707800048277673082928) (lf 14430134471) (lf 14430134471)) (lf 114852675792886373586534460)) (node (node (lf 50031738707987) (lf 954870335869190202) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311925) (lf 8117261023746805940236) (lf 68723839311925) (lf 68723839311925)) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 1351717) (lf 8264852999531353325596) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 120955809267726) (lf 869299194305118384) (lf 869299194305118384)) (lf 61029808365639) (lf 3178813)) (node (node (lf 7315234829) (lf 6346436652957855711262) (lf 7315234829) (lf 7315234829)) (node (lf 7315497029) (lf 120958090969136) (lf 7315497029) (lf 7315497029)) (lf 2056437) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 9371981904228622581790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 129755526299716) (lf 6375989319) (lf 6375989319)) (lf 16712114389)) (node (node (lf 46731190542357) (lf 963877533915988008) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 7822284277342989189172) (lf 1368215) (lf 1368215)) (node (lf 15101141145) (lf 129755660517446) (lf 15101141145) (lf 15101141145)) (lf 9445872510601273245884)) (node (node (lf 51129237069837) (lf 1035937878545055816) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 7231916387398939181068) (lf 139101174472877) (lf 139101174472877)) (lf 9371954918370892693662) (lf 3424537)) (node (node (lf 1026919682631049378) (lf 8412490002516081475612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276696404162) (lf 130851816718356) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68726792429613) (lf 3293515))) (node (node (node (lf 11208351879) (lf 1026927927625547800) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 9371954888128416448552) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712209) (lf 122060555403356) (lf 1712209) (lf 1712209)) (lf 140754200461496)) (node (node (lf 1237015) (lf 1035935128222482476) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 9371972920119112007752) (lf 12953526441) (lf 12953526441)) (lf 14967087323) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 1135024766928781398) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 9445732841830971326476) (lf 8523341883) (lf 8523341883)) (lf 17248821469) (lf 3375401)) (node (node (lf 10920724719606218145828) (lf 7822257242551085383708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399365) (lf 103364428267546) (lf 14027399365) (lf 14027399365)) (lf 13503516619794991923246) (lf 3178845))) (node (node (node (lf 3020136461) (lf 954870333855924252) (lf 3020136461) (lf 3020136461)) (node (lf 106114751783081) (lf 8412616112101741101100) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 7231970443788607258660) (lf 14832804051) (lf 14832804051)) (lf 16846119099)) (node (node (lf 1261038683667218452) (lf 878304193998700596) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026805) (lf 7231763265011608305676) (lf 35738222026805) (lf 35738222026805)) (lf 68725718556701) (lf 17249067201)) (node (node (lf 122606218076303) (lf 1144052856904466556) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 1163278) (lf 70922862567473) (lf 70922862567473)) (lf 130307497681093) (lf 3522869)) (node (node (lf 1342130966965370924) (lf 8265105201110486532124) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 107763145932836) (lf 1695883) (lf 1695883)) (lf 15906513073) (lf 3178861))) (node (node (node (lf 927837191354310794) (lf 1008913529518686238) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 846777897163456660) (lf 9371954890327439704108) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430150857) (lf 107764756545596) (lf 14430150857) (lf 14430150857)) (lf 139105067180253)) (node (node (lf 10404369013426366930962) (lf 1116999922454822970) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33538661785629) (lf 103363488743436) (lf 33538661785629) (lf 33538661785629)) (lf 69825498701915) (lf 3416479)) (node (node (lf 55528894341157) (lf 9371657643955939688476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 6051225691885624573972) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 131407143526599) (lf 3408193)) (node (node (lf 59927477723173) (lf 7822194193255813709854) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315496973) (lf 130853695766576) (lf 7315496973) (lf 7315496973)) (lf 2056403) (lf 3375481)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 7822194198753371848744) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 120959567364166) (lf 6375989263) (lf 6375989263)) (lf 16980549813)) (node (node (lf 83418980840616371454885892) (lf 1116999921246863400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 9371846808334429126708) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 9445723872015111913552) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 14093889002893577404510)) (node (node (lf 51131384569877) (lf 1144024269602144328) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 7231970430594467725324) (lf 139100905971869) (lf 139100905971869)) (lf 70925010329693) (lf 3195163)) (node (node (lf 6912548903) (lf 6862972507520915324956) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 8117360107336654782484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13429788191944845393964) (lf 3244369))) (node (node (node (lf 11342651527) (lf 1144021517937393688) (lf 11342651527) (lf 11342651527)) (node (lf 35737416622125) (lf 9371729710346070769708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322191048) (lf 140752253354076) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389615707)) (node (node (lf 5838725143) (lf 878300895061114926) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 9150611997831264501844) (lf 16711622825) (lf 16711622825)) (lf 16846151899) (lf 70927023808577)) (node (node (lf 990895282651873420) (lf 1117015865977405536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 81373390077966) (lf 12953575611) (lf 12953575611)) (lf 7181475939) (lf 3522857)) (node (node (lf 1333096279248805926) (lf 9297996768450533867548) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 745539) (lf 122056126218266) (lf 745539) (lf 745539)) (lf 16040911023) (lf 3342685))) (node (node (node (lf 112160656171146) (lf 1026927927893983260) (lf 112160656171146) (lf 112160656171146)) (node (lf 11879686313) (lf 7896161321232462676012) (lf 11879686313) (lf 11879686313)) (node (lf 16443416773) (lf 114360215797796) (lf 16443416773) (lf 16443416773)) (lf 70926889492541)) (node (node (lf 10268893333) (lf 963877534721294388) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 81373255860236) (lf 33539064504365) (lf 33539064504365)) (lf 105181121517887267174711324) (lf 17249050849)) (node (node (lf 999886538786652302) (lf 7822284261949826400280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601584) (lf 8707655914397899292686) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 134706081079461) (lf 3473719)) (node (node (lf 4094042157) (lf 9298167905236374257692) (lf 4094042157) (lf 4094042157)) (node (lf 1794187) (lf 122056797306916) (lf 1794187) (lf 1794187)) (lf 130857723101360) (lf 3342701))) (node (node (node (lf 5436219407) (lf 1116999920575774750) (lf 5436219407) (lf 5436219407)) (node (lf 1098981675319459988) (lf 9372062976718496792620) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950551) (lf 8191291225207982391364) (lf 16711950551) (lf 16711950551)) (lf 141304224719069)) (node (node (lf 102815008776339) (lf 954870336271843392) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187765) (lf 120955675049996) (lf 106115557187765) (lf 106115557187765)) (lf 69825364418591) (lf 3178765)) (node (node (lf 95119098552483) (lf 7822176177757792567324) (lf 95119098552483) (lf 95119098552483)) (node (lf 1614019) (lf 8117261028144852451348) (lf 1614019) (lf 1614019)) (lf 127008761233574) (lf 3178821)) (node (node (lf 97318390243469) (lf 9297933719155262193694) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 114361826410556) (lf 14027432077) (lf 14027432077)) (lf 8389599349) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p22164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167266ac37f0802116c1c944dd8cc61372117c28b0bda33543ad407580a200dc11780749ba3186c34a4dcf855e0ae40564ca382a20a6225cc4b90bf5322e64584170832328a6e6c6f30e491d8e145877d0ec5372e1bf83f90725372657b8dc79802045c5db4dc387f2370a380c8070e012d261c183e2872b0dfc1ca4b439686046408f8b3c96872d0c0888b488fcb240c48686bd12111eee3dd87e50f093716331859e9b870ed421f4dab9762113c64347419b561d026e0c02d008936fe6d084ee9b7b0d241674ae99b7a048408c8ae89b7b2bfc08a8bbc80bf013c02f4dbb86fe0fe41db83929b73197c3318c3e8fa71ff43e94db7888a17ea3f6c7ed0bd936d61bf84051b670ee41c94db1824e02240594daf889a356a008c011032536b607b800503b11cb63e4872c99e7013c67947b989b61ee43ce471d8e3a36ae402877e8f5f1ff43d74da9805a33b26d3c02d009136961f18c8f8b22163c2fd407780a201da645cc95191e10746454c958826104464a4da380320f8a6d0c64d0599367e1c285fa9b3b0eec0244d9b85720dba6ccc51f09b9365e32982cc9b2b33a43eb405f87fe017a383c7730e0d1ee640387b89b1f013c6c74d9380a6022434b4d9180a2363e01680728e471f9439146758cea1a042fd4cc980660ebc1d147bd8a2e1ef23eeccc90b3d1f0e0cf8cb08a2f1f0c3ee45138a2e0f4c2894d8d87aa0f742884d178696345a6bdc30b0c9a1a3a183c30704f609e4165818501120072442c3b9072d2206052887d856609ea40ac1cf00891e6657a811717dd1b663cc83c487af0d24165400d87ae1ba41eb86d900a22d340278af5001a2fe46bd807d17da205444088850d6e21f421e8d878932011a40ac04f15ea01445a6807d17da014c5da81490a622fc236cc3450db2361c1bb43d780a22d340278af5079e0f5c03e8d6317d91cf639e88149b17346c1374d89868a1b5c1bb4d87801a0ae46c2c2b70089360e07582c69b030a44146815c9af7014c0288d7a902f205c40a4d7f895e05240794d7d852a0dda3c0c8070f0135ee1a18377052205726bcc0f319961bfa6bbc7070ee61e226bac0e5008d1d463fe87509ae702641374765902e1d926b8cb691adf01f46404d6d835215fa6b3c3411acd35ae05f844108d535a604a8d119a2209ba6b3c1a504ae08c26b2c1cf05260dda6b1c3bb087d358622b85fa9a670a8c6994d5f84c60dda6aec2bf1a1534e630d8d389ab703940584d59856e0d1413183709aaf0afc31b4d5584761ce26a9c6031982349e31787ab8e7a1eaa3acc7590325333e1968358974b0a2c667873695df047c57747579a4e2e9237dc6fb0ead354632386ac8f4720343d14afb95f62be41d58afc9a9f067439c4d278122014c0278d269a9b351406c4d4b86260abc6a0c61f04f51d662d486928e9f0a2c31787590e7b205c3fb47398556350237bc7e90e7906de3a786f70e7206da6a4c5ad0d2534d63bc87fb8ffa1fea5cec2eb1a692dde5ce8b77022e2b826a3c0db1a8b1be44004d2580a634926a1c6470d1d35060df8d3f8c5e34f639e87e90ffd34ee2d682129a7316a43474d3796ea04545c34d35855618140b88d338c5e09b4698cd190ff134be0c881711705058e3a786f70eee0d620afc15f052a058a696c07d1719349e693811d1a53044c5744ba580a6013c6944b7b96f6045c5d24bbf98060b145df477b8df61dea695c0e5015d34a66828b749a4f014c0278aff171e043c5de4d0d9a1a036a38bc7fd0e2d349619f82ca8fab1fa43ea4d238c320ad431b4d2184c20dda3f5c09901b11bf637e87eb0bd9347e68087129a3b346438a4549851615241ac4d1b8eee3466406874e9a2f194c3584d158dfa1d641454d138ef21cee3fe873a8f9f205c3e74d118e9e1bdc38a80d69a1f0a2c66787129a1b1c5c3fe87789a17184c31b4d09892e0122683c62304f9341656f8719822e2e3a37cc6f90e31340e32985fa98ab079c0f48b1c961731540f78b0a9a03205c3d542378c8e1aba11ac235052608da67fc16903651c463f287108d2f12f408246938d2e17bc34942d18c9a0b4267ec61b0d2a33ee2fa85648adb187434a4567865a0d841458549999e1dd20d6c1ad0a9215f21bcc5670be215b21bac379051a0dd267cc6210ac50db6027805e86d30db41b4829899ef11c41d04cf5809e083420580608fb31f643c1c7f50f0533ce204813500bd0e8e1c083a299e3013c202806099df07fc0304ced80a201d2675c05100e601d40248047019a0d3415e8cbe998f013c6634ce9900a1d02673c10d09e133963f287ba99c70dec2a8838c8e930dec1f7855100520e32379c6f30e9133862c483e299bf00a41bd838d02fa33763c387338f861cca3a1c8070e85336e26083e299b3161c10e81d499af0af40e74cd5901a1fb23c5c8050f15334e008804899a30a2c3a68ccf902e1d62666c1c900911b3e1a886470d9d1c2640287089997201438e471f8e3e201c3854cc98fba1f0c3824cc787fe0182398c7f50e61331621480749987133c30486688f8f1f243e34cc1888211a2367c5090d9e1ac265fc1a90531060e0c1801c997b10141ca4cbb865e0d822e1c5c3035f06bc2c04cb9835215f265bc473018a129a65ac29d02ee0bac1364a8386560cb45414cb3853a0b5c1ad4cb18a7a15ca0bfc17f0039257614e82a712b9) (ReplayFast.packedGroup 6 0x137a6dec4ad1b793afe3dd84de9d7b0ec421f47bf8e4e1efa75dc6ff00b53ae61c587bb09b53ade1f2838a9d6b16140ec4697801e12f409781090d2e018c277834906163682759c535087d3ac6023804901821ff2757c4af03a937866f08da8840f102c1034ead886a36a2116c02d04593aae69181909d53180431547cb81b614a438d87ca9d4f02ec15080d70e261c546808d1908d2179c1374d139a260d82325c0b901b51926324864b07c50cee19d86a09d4b08740eb4ea389560f9c3b04ea18c0a18ba74fc645058d3a7630484d70cd1382e1888372807300e47054e9b8c761a8274cc609054e0bbc6b94e9780660e8424080469d2b3124626865d18713a4e366834f0b8208da748c60301ae35166a2862c9d1f0cc41ae4e8d8b761aca745c32f06b93a261fc83949d0f0c7c4404e858d8a0aa43168d3506b93a0e32386b09b3312ac6cc4e81896e10c41f14e798a6e39e2266c43b099a166273fc4eb09e612a432d875f0fae167a6c6c3d51b1a143c1a886ae8ea71bdc3a94e4b9c96201a73ec3491b4139ee09a80628fbf0f1426ccce509b11e6e3af879a8017021c256800a8e6b1cd43ef4e798d0613a20bdc16702f5380e21985109b4b021c7014ce3870236923a0c0290e82338a73bc4c102c9338e1f78ce28cab19541f14e618c46398273ace0501ed0b3e32682ce9ce703946e041d58b0a1b64393874b03a939c62028de699bb33740bd4e6f9bae05660ac807283ab07540794e6d8b0a078c2ce8e6b8a2e1d82734c43300e5399e0148551071d39962c2875e9cc7049c1b64e61831e09e272fc5850f1d39766c7834d1b51056e219815b1b1d36962168da49cb70ecc72cc42f0fe700cc3f947e980660e041d987e883ab00140ea4e5788123956097836c9ca70a8c3164e518e820e32727c547074d393627784eb0c3a19242fd434b8ca60d2c3574e4b86920422704c0271c11392621981571b1d081e10380608aaf131426185570aba17ea723cce5078939161d683929c8710143e44e418aa23872071c0e304f138fe29684e89c7b039c07082989c7710743af47f387421fcc1d14dd780e6375c6764e39805a202a71bc52d09d5375e1a68dd69c6b00b46664e33825638c604481088cab042432a82cc9c5f12dc2744e2d830e0072715c53709d138a62c381d49c4f10d40394ca382aa328a712c4b10966114c3d387949c47110423484530f461eb26cbc34b1b2d3886071802e8e6f345439b81be9c3f00f414c4d2b811211746954e1d8b06167266dc05319b5386e205836c9c3306941194e178de61bc270ac40b041a018a709c181003938460568625015d08b621a822c8b1b35dc1c6458b8b1a162c2fd4d61815a02bc31282789a67021c0878d7e9693161c0b38d328f831e3c3e04687802e064a33bc4070abe15646b044b98d0e19dc25c8b490bf5358625c84ef09d619dc6b04e0f868e3682704c3ed1c11383621a8d8e9c1710bc6764ddf828a377a704c44f0715381e2a0857c9c0b1c8c1e24e03895e1b6439380f29c03116422f85fa9bcf11846f34dff8c3a1a426fec3b9072937ee0ff805c9bf315440b385a11b2a07526fbc3af0066011a6dec087022603ca3c8c551010e0fbc1bd858502ce0f1436c87910e461cd43c180f302fa026c1c746578cae36f26fac3f30cba168a6f9c00f008d37c60b381d49bdf1dfc256875e99b710c466d4ded8a960e526f5c3931bd318842b24de787720e4a6f2c47b07410e7e238839e9bc71d0c2c2821b0f1e00240ea400b8b0a059c00586d89bc30f1c1b64ddf843201c26edcddb03a9377601780449bb71d2c36c4d79880a0db2699c22503a933de0b4801c99df047400f805a99d7156c2b085fa9967113c1c74c9580660ebc0244c8b895a203604380f690170724022480781120412116c22d19d91fc625787f0900b10b41d047fd838a073414c47f5885e00e403947f3805a33aa3f8c01f1af11fbe3028d328fdb077462a4719821e1c623f4c42b19ed1f260278cee87170dec1c5438f86f60e3a1c6c37b07190e761be839c8f4b0cac659477d9916103c64a476d8efa1db239fc77d0e7d1c6e3be871a8f271ff43c9475b8ffa1d6a3b9c7fd0f49002e3b9800a8e971dcc3a547358ee61cd2393c7730e4d1e3e403878e896b1f2425a47b18f921ec23d3c7c90f4d1ca63e487288f9b1fa43e647e1901a1fb23dac80d10151d9e40687668ddf1fd4377475f900a1d7a376c8050dd91e5e40287e08bdb1fcc2f647958fe217b23c9c7ef0bd912d63da84b4878b1e541e247918f260f123c7c79107891d863cb83c48ebf1e3c1e2428b8ec20a2a3aec75f05151d6e3ae828a8deb1d6c145400b8dea002a378c6f100151bbe377800a8ddb1bb4005488586fe22126acc6d71ab11a5e0298696820f014c083410380a6040a084c0530211042e029810a874f0e041d3439f87020e7a038c05100e101e6028807892bb0aa44ae410580a60412225c3830895018e027806280bb013c02e439386fe0e4a65ac60f19690e961c083a487430e041d0439186fe0e421ccc37f07310e5e1bf839680e701440394cc580a23312030c04f00c101d621a80749b2310a46c84dd98db6357265ec37f197935e608780871af2016a25cc4bb097133fe1138cfe9baf089c14c4dd58d3a16e26d9c40106fe116c6d9402f805e00c414c4dd38fb2)) (q (ReplayFast.packedGroup 6 0x3e961d483ab16563b6e0168eda8fe70ea43f94fa3825a0172719c7970fad371e25e8e3296eb0f4c1e384f1091213ba38cc71916ea04745de4b758e322dd2574c05515d2371a0acc1431efa04fa01ac03502b13e8601b8dd68b4b101c2d285b09f3f3e7c090811d170d3e7e600811b171d3e7602d8d7707153e6e0f38c5c9f331fd4026471d9c121c746de4f979c1235dc6774f958826103c6134f938a3a148c6234ed7987204745c947f5839a00e411482270fea10bc1c0822d005a3ddc1d381ad1dad3e461d58c229f1f2f7461e8e2982ce38a265fc1ad0326071c65f4f8d83ce2f827c5c1e718bd3e26257875e9c7712ac2c38e3a9cdf10cc0168e6e82a301cc0a88dd69f0f10cc7c2c15700e53e0e00780729f030f2c1ee85b09eff006c0c84f7d8112042a7bdc3c707aa16c27bcc62304f10c8e2f785f50ad104ee09d83229eef033414c4dd5883a375276bc02d00a23b5c3fe4b5f8de62d7a79dc0e51c713cce139819899bb00a466e476383f61d8a6f1c1e31bc537e63088f3a8d2f0fbc6fc42e588121a5a16dc2e505b53b361f48ecc9d230ab47484ea388223a8a004c6071e65001e00480069eeb18043174e0b855e382a720c3ef1c8132ce0138cb2841f102c1074f7386862a4a78dc2a31e353c0619b8f00948b18145224ec388123b0a733c3ef1ccd3a861518ea09d3f0cdc74f4cef87ea33ba6e9c3ef1ba60e3273dc4091cf53bbe2048eee9e330c4c78c459b8566166a743c61f1d0d3dc630a8d569edf00cc1d88ccc9edb0d0411c4f6b83ce376a7b4c6230ac532e62a08cb89b2704ac6c94f67875e0e527b2c3b71d113b161fd85351d8939060f88e409ec7101c3468f6102c238fe25b8e3e9ec312f409884f0841f083c0304f5f82660db26dfc3fb0a5e36fa75ec3fb1d79108e21183a09ebb1fec3b44f5b88560f8a7acc3ab0e913d5e39887449eab028c00e4d9f8706367a7a9c37d0956105c3af46578a121ac2080c1010cad337666e838c9ea3116c6984f4f895638ea7a6c21f0e3d3d2e0168d911d8e1c9273ac0870e3d383e1858e0e8f6f0b142c38e7489bb147476687b709b93d2604481029e8f0e0401e8cf69e8b15a420185649e872edc0a48c029e8319043344f3f8c1e09ba798c6071e6137265748dc89e7b13ec1414f3b813613444e14f398c4a02a443e4f378c023cd6155862c9e670be40bb826c9e63165c32082e70ccd3cbe156898a9e5b0aac3184f2b88ba09ea77dc3371df53a2e745880e9e5302ec06d4f2790363a2e3fd862a9a1b02e41538d0d1d153c9624980ac9e4702ec06b4f218eca1d3278fc19d03713c76305826e9e3718141364f19855e3c5e30f82789e2b029409c4f1383d22c12788c6c91ca53c3e0e481929e1b19041634f0b869e1aca784c63b0d453c1e1ac8d1b04d93c1637c864a9bdb37b40bd400b804a002a07bcce91996075c0e983c3000a03da781c7b50ff13a162ff8e848d0b1a142774f018c8a1a8a77fc5e708d13bf61588623031a09f277dc64509fa1a8a77cc34306e5344e1528d1303713bde15a827a9deb0ad430c82789bf307a42c382251bf13b1e1a68ec68e3f05246bf871f1da13bce15e82989de30c541ba4eef826e018a66cc16719b11a2e34585fa841308240304eed87b61712031c20900c53a962c38ea49dd70ffc5214ee9856609da1cfc42b073d2c762388b1c9dcf0f6c00e479b8f3610ea772c0e5009916de2db87e78e961f9a771c42307623b8601983a2998b15042bd4725805a3312003c3bf000e0f0477082c50e4a076637981d89dc30b1408c80f69dbf09cc0c845598abe15642fd4a45854609c23b1c6630b061f723b0c3350ec50b2602984c5059229121e2c58503da0b141e287610e461bcc07b80051d693b76205820f00c53a5e1ff87c8948714c45214e1f8776108c74b8e1e89bb12ac1f984dc9db736a472e8ec69d97119c76545a5880e0f742d284f09d7b108c29a8ebc9db314bc21f4e7999a23a6270fc3ff1d79368e1e5843e8fd7101c73c445585421faa141c0bf19810376267860908a9035606e828301a9351631d869e807700ec70f4d31880a0e4a1abc357180d31be401862e96db32941d58c96963b12dc215850e952f34fc0dc49c38882114a4afc3451525256e3a9827086af0d5c5fa49599386256404b8095152d25664ac895b0136257a117c53d045d2a4e15c8372948b368c0844a43884a10fa520cd3104e10e7620d839c938725644d880991385263e0438d7e872310041c8498b8c0618b21ccc50906a21aca0d4c1a900910bde15680b90eb50bc6675839885cb0bc417b82e515250b8652082db13160b5c4c742db94820b6c1708a429483263452082ed1489168e27d8e228b3702a458e43bd8b360ef42d14b259a8a036a56bcb2500fe2b5a5afc70500b52cc6064801c963b189413e4adb96be2c7456d807f16612d7e5b68c6f00fa2d7a5b6c08100f62db276bc0c700393b56589855116713b4e27c8cc09da300ac20d806c96cb01ec5b24e538c0a394a767c76510113b362c184130ebd3b2e0a2851081e7045c25680f289e700cc1d044ed89da0f2c2794ec9808e01240d28cd69d8f011c02481a51c7939f60848e7d02093b16214843e9d8704dc10180629cb31c9437981d68fbb0fdc3ee805a873b00ac1ce4c8b875e396204fcc8b013e0b8c26f4ec18cc6) (q (ReplayFast.packedGroup 6 0x8a43458eda9c4300e476d468b9c7a3e6233dc67b0d15377e182810897772eec0878b8a8b271a3c2f88592842b08541324c5b83de316a6dfcf8b07563e6a630ce770211316e0f581e718b502860e480110332202c13380a08897115c22541c7896e3e720e0c1c703820a62211cb5718c236721d8c0330762108a6cec0051891364e0f581e717a934ae03e8c3098c3175c0a847dd98161484601476387ba13c231fc5d7189116360f38c6082a301f461740f183ce2f8a076c68d080e16c2033c68d0b4900160028067086e3f94076409383923b92033c1ef000a019c1f88023180a2d5c04980f11726046c02d87050ba2145c62585d91fc63132078c0051ede308c20d8067180a07bc1f8802306f61614078805b0e0a1bfc37987090ebe12a40a8822503af1744625415187e2008c0eb8ebb1da20b0c5e081451ef903c6602810d0242045461c8d2b1781024e60283f1004605fc1c687890e0e016c0868121022a046c61c8bc1172612f46c98dc701120d246df81650522037c6b04005812600b411681ef00ce008c6028c4b0b063ecc3b1817f1872072471a8e391ce62e4c08d87dd000a039c32d8bc102a212f41e38fca81273fac617406b80923884026400580460fc402d86ff19961c143798ebb1bbe0012033c595012607f403381ef039201ac71c8e35005a08b4011849101c2039c24b8c4b17263ecc6eb8f970a960f1c1e98c391f6e0662076cc2f0e4a3b7c5f0409380ce08b40f7802302fe3ecc625406b83fa0fc4011838701e23ccc086858c80cf07bc0118fed16ae01f403381fd0392152c0088d9d185d019e03581ef07e2008c0bf838d0f121c1c02d8b5717c20e343bf837b17261d040b3806719be024c376406b812207bc16a83f1004605fc1c687890e0e016c5ab8be1071a1e1c37987330efe0dec3a0858502ce05ec03582230b421d7c66f8eb50c7e0a7c305826f01da3c827f6c5851ba53c8679082c69fd701f45ab4ee587763b927f4c3bb19993f9e1dd8a429f6f0fc4717831f09d53b7e3a487870de63eda0b5cf9717b903c61398f331dbe005c0b58cf9016500161628eb5000a03c26f8c5511be23d5c0bd4fe5877638d27f1c65f1c612a5e1558a969fc315442d04d778a4210ea632c55118c932ce1f88cef1aee32ca631c55118c51f7e20e87de9c0b348c0ca4d33895e381469943a580660e923efc65d0b060fc41bd851f09563d3c3ef87d707123f826f7cdef1c11028606880a09fc3160c2cc4fdf8cba16627eec14501e13f6e2c1865f02361f72799c1fd1e6531761d58c5c8ec704843b14f9d88e210ac2884ebb858a045407b8eba9c5f008c27484ef089a04347ce4131897a04c4277452f87f614bc717458d80b6152c2c64fd9821e3f1475d4e25895a3892760c44f09563b027ebc33f060a36827eac11d0cba1f7201ac035185d3f4e239849c9fa312f408544a781ca11742534fcf855e0a6201acbf3010200d27e6c10f17293f1620e8f889d4b0b1475247bf805a01c23decfc50f7e36f21dec7bd07793f2670487bb1f8b12b4227811309b53f0e32d844d09d93efe10e858702ce376a7dac6d1046d3eb679c827b0c3e13b23ecc1a5039d0f1625683c4816b3c5c05a45a187de0e343ec85a09ebf1ba41ba4795868a1aca25ac4b50f293abe61c8e09172539262c281e30b3d38c62c1859e99bb049c7184c938faa1ffa3e8c7e10fa21f0a01ac035185d1fce25783c481f30a5c149816901f11d063a08df083973eec7de41ab895a3b3201ac7f31cb62c0c624803517e5056e2a88cdc818f0d0c18a836e806b031c07080e707ca00d47e285de818f0f9401a80c71f6a00b46f08da900e20f1c0a2815a82ff15445f0415b80c23f0c108812d1ebe3f3a063cc93005a01141f281c3018e056c1198c9307ca00b41bd80511cba0f1c1e8836d00c20824086817f010a312c6208c0502662f0472b8c39095613720adc1c3039600b41bd80511bc236a4038810d078e0f44030820902fe328c0428bc1189631046028133895e1eda063c02d008a070c0e583e506f6014421a8ead1c1a397410c81451f76328c0638fbf02b63f3c056810d02663eb20adc37b08120db4030810d03b62f047578c40806b10cc6d48fcd1f6a03942198da91b1e05140ad8e49070e014401a8e190466369c0d58497090a12447e48fcf97822e4c38e8c38806b056c0168075006a3ef27e6c02d008a00d62198da9006a3ed27e2c4351c1a01d46518fc49cb33964078408b811600727e5c497092213a27e4c409096e0db4274850f1d0e08dc32381950cfe158c6cf854307c5324e207841119253f1e0c482b1063609da7e2ce5d02c2363a7e1c40906da018409b8210806b10cc0ad80351f753f06099805c9f7f06040c4801d079201827dece3d00893eee0e581c305313ee606082989f6f08646f8c58503d237c27dac2191b2a2f827d9c5831ba53ec6256811907893ebe07b87d69f5b30e46208bc1180a12ac20883c49f570d1c1194f918a1a1baa7c1c43302ae3e0c08547358e6a16827c2c433005a3e12355c6ab0a6614526cac1f10b0a36547c84e41843a078c7204d959b2a37c27d4c5170b411bd63b386f49f4f022409380ae9c8338a46ca8e409f2315440f8859c8fe71fcc2178edb9f2230ba07cc16101f200723f9c7f31db53e961a1836e9db70ea47d28edb165d) (ReplayFast.packedGroup 6 0x112a0dcc2b31f5904ee26081571c05016e0fb8b1e80170fcc0054023855606e2010c0211c6a0ee41024021805a008c11380210046016c116813b160d008602d822d17ca016c1168b9703ce08b402d8023004200b41dc8db30092011c61e81b5039a03846778dd70e0a0f1c3998dec8047016c11680231831016e02d802d040a089e1dc8d7482ab161c0b38f6a80b7016c102813b99e2080c6bc802d077236cc6d3813d039a07141288ca300e1016e09d832500b6008c2eb8c8682772c0c1f583d503b6008c016822719da01c41e38bd7077236cc7588049072a05541a483431dfa04ec6c94227804600b4113822907162f5a1f5c1e707ab2c0c617820507aa00b40388ced08660fac1dc8eb105260a343f843d5805a089c114838b87720e2a1dbc5870b6e38a202dc205064a016c0f481ef16250c961db8f4a80b72f841028325185e2c0c1f481cd1cde0714016805b0fe201c202dc7f5038a00b410c822900b60ea41c5ce3d008d0c9601683b90091016e1f484130b060084611837d02ce38a46ed86f319d212a438287a10fae016c21d8e31021a3b5c28d865b080213ba169c1e903de2c3a102c0231829072e4538175116905f60fd81f918ad03ce135817c8047008c79d822d039608140798be482f7080c7e040f38052072c10280f3045a0b4c0da8cad18c61d243c3873303d205ea0e5c023005a072a169ce730045081610282d317c1072e1d48d7482d7317462f4023804605ac5f087c9078e36a41138e391b1e030472e802d0395008e0118b0282d705ac016822d064a0e2c1d480490fea10bc1ea8ca6885f0eac64c438b840a0e2c76f8da887170814192816b045a0f1c03081db04062ecc2a883ef02ce337c1358c7c864b05ac0168325075201241c583d5998e0944392438b805a0c941d480490fea06d40798b6d071608641ea438b864a05ac01683a9009233b41e3825f00c10c96169820581e631220b5c16b045a008c583416b87161c9410c8325040a05ac1d4804d036a0f5601481e91be105ae6c880c10852039c0b5438b80460f543fa810101e60e2a1eac3250752013407380e100460404217816a87170b4c59c4325840a0b4e01485510b0607a46e94205804603cc582416b805a375a090c0291ca238a2080cb2f07562caa07cc3e507da2cb2079c023040e2c0a076c10f1799008e34580051892175c01140b596f604540908b7e8047008c659406f8d1a101c7b084891ced008e0378f8d016a0964011806f9c7202d411482271c79008e05a82190d160fc4011802d045a01bc219807302ae03b40798e7302d61c645af40f38d160fc420384b70d1a14b471740ed80de00b4219807302ae02d410c868b07e2008c02a822d1ce603e409c80f3080e12dc1c5844d1c6d01be05a82191c421a2c1168e73185e01bc1d9877d01da05ac799874481db0814114868b005a1a3408083d307ba12f425d807301da0584169825b0522341c1924101880e13241f880230fd638bc02d848919cd01be116868b016a08646178e730452388402a802d01f201bc03983b30efa09541ea8101097a058409c829104ee301412d82e087ab03e420384c907e2008c3f5805b021a0f54275849700890f56248804480df086407c84c907e230bc011840d07a601bc3f5805b021a3c846d081071a6d05ae0b58f8f1f2e3b6a07cc3f100463e7c0b5805b0e0a1c0c37987831f1e382476d40f38f0e1e24379870700b62edc76d8b82816b03cc0e48f8d016903ce01c80b503b600b40388265068608b47c68e3901820ae40798cff053102d60168ced08660f4c1e883c700e23884345800507e2008c1bd822d016a38e40e483d51ce6039c2488497172a3e5c0288c4f188630ec2c38fd909d62f0c07c8ca287ab00b403880b51c7203040e48039045a0804132834301e633fc71e40f3998a32fa05ac68b000a31247108eaf008607140e68781005a01c40a28ced08660f54206868b07e2008c6178ebb016a08142ea8f6f01da35dc3ce870100b6045c61c40b587a610341f8802301e6132422e87eb00b6043405a8b7481e703a41f8802300aa04fc5748d6100b6021437f87eb199603ca757ce730f0300b4676843307a61034038868b000a1e040e681c5185e3b146244d9d82ea1fba3c0c02d0f02039c02247819c421a2c0168ced086636740388f6304ca17541a18373185e0f5420683f11ede03b46bb879d0f023aba0b5c16b170535de21d8f931aed3dbe20683f10046152c2d4838d0f121e0c383879f00b610ec0868f9316ea35de61b8d77187d3d8e710868b005a33b42198d9d185e08141e9840d07e2008c7b184c90fd6016c2d68f209ec70fc40118f9f00b61c0c799c7831d5d3c860868b751f3d34de69b8bb7821e046c5db47f1828a2e4c62087f11d753b6e7148b969c433884114822704b238f40264e219c6a3e3471081c5039a32cc0168d7519da10cc1e9840d00e21a2c6178ec59d762e4c1f880231f2e043c3f5805a9d77328c5e04e219c6a3e347104e778d1a04c2710c02d1aea2e4c659802d009a33b421983d3078e1034038868b07e2008c7cb8c2f0fd6016c087811b018230e45e08c0502aa1a347b1848d02611fae38187010f061e741c5844d188230e43f58d77189932ce6ce868b87521a2c2eb8e35005a3b146ba8c49172630e47c6817f19651a2e1d48e21044e)))) (q (q (ReplayFast.packedGroup 6 0xc924e3c36d1bf60f2c66e8ee8936b03fc4da80a3014a3d240108c7c936b00141d48f39056609ec31188850e072c0c3818c149323008456c870316d11a165ab83a182a22c0a0e0c16f0476094c1008299038219544d589d313d205f44c24115800a043434281150b4a15f208ac115021a03fc0518dc702120f2c1d0468584c2043402e411584c2043402e81148b4b125c0dc41699e92040c3438ee8823705a40c940ed87920f6427540b58236169405a811d01d9169608d8684874304341d08ee91bf615f21d0c10d01fe0acc051836d18be16947e74391892e001213ac19d152d05f60ce80230556016e3018d3e800b0acc0028c54807326643018990800b17f430c862300b60e4413080a500ba3ce41cb82750146098c12d80ff02fa2c8c63d83a11ee631f42ea85d90072001460343a184763d245e781171b2626420bec5fd0c3e1864311805b07220984052805d1e720e5c13a80a304c6096c07f82b302fa317c7e783a10b4b3d240848c8718f90e862fe861f0c32188c02d839104ea03fc0528f39072e098412d826300ba37240bec23b136a05f44c88d9316510e4613182610721016e311826304c2016c1c8cadd1dd1016e3118f390722186430f85fd04c6096c130823b01fe029413a8dc719e6169408a83a11322016c0be8b0c8ec70f343b1417d92ee0e241d2405b982e05f402d4991933226246a78978874b264c4db82e713a50a0e27f8282874326d4586899080d71ff403541ad874a0e8421681ac822b2c0c5e08115180927164e289c9099e271a64ccbc116063014648c2c503d62632643c3d31f4126d64e489b505ce264263ec34318c131e6289896d180531de31182b318a931be1bf8c698b52158a631c3451f9d315e7b9836902d2315a630c9d702b9317e1a18f491b913156072827a95df02940a14ae582863f4409c4add8022333208dc11b15de2b7408c8ae495df0444577411b823602d25b9c27b0be6023a5b2c0e51dd12c5e4dc89bd0d7a27024ebcc61020525de4f289bb05ce265a07fc2b3067e03fc58b827892df135c269892281ff0cfc159802f01fd195633180048597008c2ff89d68533326c5998c9107d6320a0e0cb391a562dca07fc9771a4a0acc19f829906de25bc32a82cb01fe3d1c0e08a9318aa06cc13085cf198a064a4ecc02313af34f4315497785660cfc12d836e92df2c5c440465585660cfc16682cb0bde09ec40383d307b20f2c32a496d92da25bc4eb84ff13c125be27e84fb13b125b64b7896d09f225da58bc5ef05992b5e58b8ad701022d9258bcb1718d201f45ad4c5d932a266c267899298b712141d1847298af0acc13d86231e1d31560b482988347069c0d14bcd8c8a205c10e833a835706ac3eb8b12977317041194bb78cba36623c4c44f1d711dc621a802d00ea011c024858901863bca002cbff18ee31e40028b228e0f06243c441a383460072217c6010c590bf60b382c50e0e0bf4122842f0ee12abe2c281d8800b0eac002405180a210d46704aa189ca0c6434945f98bde33ea2facaa105ae2aba263c5f90bea131a5bfc2c517712dee0bf8c4896eb0ab47914b5f80523f82597c5ef0bea15aa596c0c10a120582585cf43169d2a760ba8be08cab0b2c1668089098a1952521c3b514852a661dd8eea94ef0eec2614a71809a01240188e3c82b70fbc0ad4a6b833a09140df478985623c5a337c1a50f1119ae33585e50cdd0d8e15a8f2a86bf0d0c0b2428186c60a041af4a2d8da61f62501ca9d153213fc5014a2b93fa29fc27f8a6c93f7315458549f1945a27c427d8a2a93f327e453589fb09fe29da4fcca7113f213e45004a7189f613f45384b0d980e316c0f48b0c965700cc1d78df7009211ec65c83a49643331c01a4b1f875e00cc02547bd87da1ef2128c2e304a12c4e1f48e1c961f0fb47e4473383ba3362348c2bb0d211a2e0448e4a89bb184434544c387f61cca046c4c3011906c61f384dc835306c40d4465580a619523c8c0270f212c1e1ee8e4c95db089473a4ae989021462571c3b31ae928e610d841f0292378c0ea870b000601b2511cf67072e0f1c6f249b399ea11ba4d8c3f30b0639ac70e49af8b5632f22adc55b1c011fd61da8f508fe30ed466a47eb87960f1c7688ecb07391f662e0834f0d5d1f4600780488f3b0d3411c4789869a3dda3c0c2590fb115961da84611b95150e1ca83930c42150c2b2477d8a8238023b7c4c100a60e047ad43c580660e8c65c8048806f3e1c0ab83c5006e3eac03b4733884a3b62398cf671bd23912383c2c501ee1dbc17e470583ba3efa381c02108451c0605c876118dd1aae13781230e521d52348c6e70c6d1a36136875303791a2e150809904e10b8629e87d085b70b8416d868b135e0b644d8468b85d60b7c4d940c38182030c039468596422b8c0898aec8b6f16dc5118241145916de122824b14711626676834d00e515f676b8b028117064c1588fbb005e022a224c4310d55032622480c9011d151e29b868489771c9c3a58dac880f16242038e8088df008401a444b8b5e15aa217c73102f1100670b8eb487e3118469843eb8756108a079c167004a03ca1eac20302790f162608f82864b0f2c08542518c163d0202dc05b161d08b62a3857c811b11bc0464229980a0f145e042278c9a1a42102c3d309e103e61f880f883cf080c678408d811a) (q (ReplayFast.packedGroup 6 0x166a1b4cced02d109ee0028313061e0c44033829305663b740c0816d0236039413d8c390afa3e3462e427b95fe15f462e8be103ba2c6a0dcc3c907b616c20d3c08100fa2d320c0c6e906ed04066df810082db069c0028313061e3dec0d28ced04c60a4c15983770ba605a2020c9e5139e133c4ed400585660014020829306dd04e619a8d8281ff13f419e8f0881bb0ba47a040a390a6215400e407187a23bb2020c7c300e2010478a81b902da0d0c63180ff1e720acc0518e6106d20e9406e89bb12e2279c4e789e313b613f40c2818081bb0e941b4807100823c540dc816d0686318c07f8f390272037458b849d0e7a16944ee4147939a1b0c4e840dd9e7206e403880411e2a0e9406e81398c0218344e840dd9e7203fc0028c6302da0ca41a181b900e2010478a80a306d204e41598e6107220e944b285f31e7203740a3827b0aaa25ca13dcf390a4e09ec4e945278aaa26f44f48efb099e20743e385268aab18ac0c087f7137e205c784414793d627544e089ed0c56133c32087f90f6a19942ca821281bb3ce427685f112da12144b1819d01ba13f44f589d50c560aac26787f71a2a051c5de40dd9e7225ac4b98969099e18ac1c487ff0ff21f343d180dd08a202442f58ee902de15524b1c98709fa258a4b2c2b3139a2774306862b0ffe1bdc2f98983055629aa2f9c189039d09ee4e8827b12fd12764f685f113be06044f443a58566186462a43919342259c4cf89ad1356269c4d2860d09fa1ae47848181103626a43d78f3d090e268a1b4c0051ebd09ee0ce82ab1e6a1fdc40b8d151e123a6c0a3821d1769028e03880411e2a06e409c8c63000a03fc13d80a31ebe3ce41d2839109da12741b484cf163232445e24369937e07444cd40a381fe04e40dc807100823c540028c6304f60e4412080a283031af41b440a392ee3ce407f81b900e2010478a800518c604e413d83a50c1a05b41a1832912ca06044ba80a31ebe2652051c99b133a1adc27e80a284f73ce45f3827b1392266c4c9899d131a26244cc86410d6e302c5e68809198617ca4e4c9e117cd09ee373837483033bd4159861904f6211c4248989048a25e40c0803f1ea925de03880411e2a06e409c8c63000a03fc4bb89c90c321a424e4cbe71e720acc4e489a70482265a4e4cf79031a27244f0c1e1164527264cd8993133a26344c4899912f2182435b8bcd0fee3cd24bbc07100823c540dc80ff18ee25da4bac9bd13d20b9c4cc45f38dd226521c8c99f13560b9c4c441858c0618244f440a3933626744cc8f271e11010603880a3000a3ce40278391081225d47438881014a0dd42f986191dd214dc71f8e2b07b2010400e818500c126d611e8274808300cc0208fd292eb0e44204836c8fa70aac4c547c381ca352a39ec6c30d7227aa2f8c9df12ea13f44f64511806a05a224ec9b9136a277a1c8c071059604e4002805f1bc205a2165c0a5027901c60b683430272001407f8071078e0f2c083810b014a003c03c82cb02860fec0b442cb878e003c03c83ff02d32fcc5ab807f185d01c60b68343065204e4631800501fe01c40b442798a3a2fb2118cb45089e2dba038c3750dd20294774816f0d6a220431186190be217f42f98e871e720e445778cf500c2062424e804107760ecc24280710bbe15fc28985b30a2209e41188a0d143227d45058a171426281c220864105c109e65678a8f15a228dc56681a1048a0b2a118c23104f21a8427d851d158e198c61846a1985a2fc403f8b548a231a8440d87af0ff61f4c288862b0f861cf4561828315791f0e4f987c314291cf627e8c408d433a6c35086a50c8a281455484fb154d1446288881b1d361a843228aaa8a231fec3d7862b158a2afc5648f3d1421127624e87d10092042c01984c1196d0e4625e84e882d305b41a18139000a03fc0818107001e0f4c03c81691ebe0db421f868486d318ac39e8f0082d304e407f816d0686041c1e98103001e01e47a48ee9000a05a470a8375064b174c342416981fe05b41a1800505663d2413d862300860db41098168837300147af81b8840b0f1c10242f185e213442698ac085e32aec26b8aca837303940dc427997de30ac03f8b5284632f9c5ff807f169d06e6002810d02da0d0c09c80ff037209e41b68de100be0f2c1184279821a06e42be4231820e08c413c832516860bc403f8baa864b2d8403f8bfe85e32d0c088807f17a109e65f38b9f02222f12118c23104f201fc5f3811f02322de213ccb431682044c5a3423197fe047c08c8b7c838328c426b8a3482db0acc002836e82730014159834106dd04561188e270465001612d8b65000a070419280a313920f241e78cf6800b07041e58005090a0e441e380ff02720c9405189e118fa14444e4849b07920f3c08a823b1e72318c4b68c7904c2098c02e836902da05bc0f582f082db0acc77482791eaa17c40b649e1838227241e3825b19d927260208004938f0d0c0b042f185e22662051c2b301462dca4dac2e71329169635b89e0838303940e0436995e20b141b48b17166d0bc64bc899302fa26220e0c13906da3ce41598ee904f617cc2f782f1064a0acc13d8619000a04e42d28d4b1dd2045407f8f39008600841dd83b30382326209cc325014a04f409c8ee90d0f10243e44325800a03fc4da8043138e220405286231dd207fc3e48c570d0e) (ReplayFast.packedGroup 6 0x91401c40dd8682096c1bb40778dd2123401f8005061e0c4c1598077144e29f4533860301ba0d0c1bb823b04b61ce40ce8a3c81bb0014189830f007e29f42468a6705fe293c30182ab13fe0cd42408a6f0c5602fc3fb8d531a2a13fc0cd8c63150101de01f8005061e044c06e8a2500ee12045364077807e001418782b30dd20bfc5268641029629fc26b801705aa05341a183770476096c51d819d037601dc74f41bb8c121da439d8773138602440dd414d88ce29fc19b8a2b13fa03ac09c80bf0ed61cb40a6414b85aa120438c8d8914da27f412d80bf01d60cd409c814b147503760898609000a0c3c17f82b301ba28740fa8a5118c6166c6c441f5800a0b5435b863b0de90376089860909ae1ba4002830f05fe0b54159864101ba1cf451486b70b6e3a744048765102e07d239ec2d509021c646c48a2113de096c05f80eb066a04e450d814b8ed601a4396814a81bb1904304800505aa037409c87690ff618ae155862e81bb190430484d70dd2001418782d5056618ac3df80dd0e7a1ef206ec34306ee0aac3b4876d0e76204c06e86b704b629ac51f47bf8e7a28023dec2d514020d0c1bb825b147e0ccc163807781d201da39ec6410d6e1bd63de8e9c82271ba4246803f000a0c3c17f82d50566287c5328a490556190437a8a690d6e1efc39e81391d3e27dc08b811306862c245cc817b06ed1cf639e87688deb123400282ff061e292437482d50566318c24087190336297c4fb8335027202fc37a47bf891a001417f830f149200fc53285ff01ba1ef6407873d8ff63cb22dbca1d0b6e27ba0ddcd0702de06ea38cc509020d18ae37482b3068a318c1bb859b833635522c6c0170a4f039477e43a58fee18aa13dc1d112f507d674f8f0101d213d44e341479332264c4cd898d12f2180c1cb8f34823b0014187831100b9046e2b48f45072502a61a286b0807f00fc00b4067823a2be2020c7190b1a2bfa01fc6230d21005e020859b000a0c3c00b81c90922149a00bc005061e01042cd803f002e019c24684910a4e3f3c1b381f902d202a4312859b1eca11942ee8447084e09ec21f4041802e0014188830f00ba051c57f811b05660014188830f00ba22141d281470626010424e81f50cba296c53387c314f507d602e81f506d62c220fac05d0e79010608d82b3000a0c44187805d110a0e940a38313008207d411d87bd0f7e0d041208a9104822a2c54287c387122be23dfc23b03011ef632e873d83020d9c58441f5800a046c0a381f48be30d945fc41f586220c3c02e81f515e916366948ade80830c44187805d062601042cb858d15ea0d942f987fd038205cc579458d849609040e0858d068206947e7458d8be226aa295c1e313f50e960a38067000a0c3c188805d16090e5e7818f4085e3067411e8738823b304408e8b88828f051c08d82b3000a07d42aa818103f30d0c1a087be83eb0d943fe8a70828f0014188830f0626051c24e83a502360bfc0fa8a5714f6298c5258a7914e6265c36186090872037429587c7102107d60028311061e0c4c0a3849d074a046c17f82d503ea29545238a5314b62964320860d0d863a2c33441f5800a0c441878313028e12741d282ff03f20e2400b81f5182107e624e8a6114ce292453286c30c0e3aa43fd8993101e03720fac11b072d051e1d2811b00ce001418882ff062607d40208057138a015c0a38389072e07e20a3c9d3136e27440a38f311e063aa20fcc1ef182d07d608d801700ce07d40b781f90b1907d600b80670e7a0bc40fa8c3a8e7b005c002830f17ba17ce0e485268b6f190409c8ecf01b90e9630c811b000a0c3c1598d2306ce039413e8fbb0a4d046e00283130622125c2f98041061e16dc02e83650752010c44283bb00420e9457c8067000a0c3c76a811b1f9d17ce00285b7061e0c4402e83a9002e22141dd802115fe108c2d245f18be22a342688a8a8be3135c2698a888b6f0014187831117e6125c00b80670626010c44283bb0be207042db45f1849612742dbc169006a320a2d2cd6f16cd0bc60f78c7080830bc4020449d98ba169424e8a748b4b135c2698a60838316940e084d3099e25fa2d2ca33146a13444c244bd8b6e12f42f886c30b4917c65128245147516965138245147912f65b8807b166907060e08982893b134453343e187c23b9a22bc3df07b200721d2c4231ae101de1a1807702b90d7e4de81d11351070e7898af2820f0d0c1af807780420dda00bc005002e12341898311040a0acc29b8535020e0ddc1a1834100ee05a2083c005002e14d40108ec30d09023e0f089fa81170f3c1ef84f0807f070c08d4017800a0c4418984ed0b3602a418784570922005c1ef83d9097a023c01f8526802f0014188831309da02a424884570b360c3c17f84ef079e0f241d28109020e005c1a1808a874b0014187808f0a4e09ee1e483cf007f00fc709416d84f62f02033c00506260c44187816d18c63e047bd849d0dd2123403385a5074a0d0c71e45a58bae0acc0028313061e12740c083431ef60d0403b83111dba16922f5c1490f79174e20f8d328b4b2c0c2aacbf300f62d5a13dc27b18711276002816d06260c3c7e783431ef60d0403b8365093a05a2293c011009112761fe8d62874b2ba429d416d800a0c440b68edd0bae0e46010868484f7045c581416d82da0014187827b0236))) (q (ReplayFast.packedGroup 6 0xb0616084991a162ad43638ab88bef139436f8d488be716bc6e845f18ef617922b6c4e70ad903e607d834901f117a6307826c863b0c7438341478612051a2f2c247065a0d822dec1d115490d6e196835a885f0aa41b08d35085d08f611e8f1e874f38cc2cf403b80760e9a092c28b0f6211b2091c123021e04922dbcd470c5d166e1508f1c8b1b026c04b88288aff183c0ba868c8afb068400b4573992615ca2bcc6051ad1156e05c87608a8335347504371855e0c3c1b8453f865a067415287368a5703044e3408f8a56023c3f68b148a4f12bc51c450d810e3d321e9c3d31b4509ee0d2827a87670ecc2bb8ee080730fec01c44f785220a340b244f3813609ba276c09b09a21aaa26cc6c3099e0942266c0130091082e260820b0371043e0878bc0899719c433e8d9e898319e43448d9e897b1e1467287870a2e047c33184df0786166204fc087095a113c704877f0f0a332c3888ce5013d12d63008738893b029477440c5818a316a233c6070c7a14fc2f6445787ce1474255879a88a70954676444387e619741de8bb6883307242f98cd3009a064431188808827190409c41c3862a0dca078c0f103850f860f08b0503b608ec6788c1707c22c845ac43e180fe331c61843df8b1208ca1d1ccbd0ab634c201ec03d0af20e8a1ebc3e70f7210ea1eac3ab07ca104c014837b043a1ccc2c383b70e0a04843a286f30e8615bc2a987830f421f8c75b843b0b72110c26584f70c8612d21e7c4ab07e637d432e851f09b21f6a165c03315c5004600881990596202a1cbc58503da37121c6c413099a3b321b5ccf107aa35e21b3c3ed0f110d96763807281e307bc078435f89a60bec04d80ee8507180c14187ab0c590d3604b86c51d0a0a1c74842cf857618da15ac60308821f8213dc34d1f7109e626e8d1d08a909ce21c87ca84bb0cc436080d70d46205c38941c18bca17a422941bb89fe0cf41418f09030f1ec440e41858c323bda0a3c0fb07ad04ee30c82b504f9033e0678b30823b0974778411381721152083c0bb0882026423580d99a3e0362081c60f02ea256c0de40f9861a0b3a077c60904de1d5437d87a71026114c2f4866881a3161c20c86d8813b0ea4211408b8b06108436c408583da059c2a8858507de1d245af8cdf0f0e0b8c55740778e7e200c79a403f82de084201cc3bb1d6500c62868351019a1ac42fb8472802f0ce405c8d14801f03bc75a400d9eba18ba002c039007e005c002830f06220bfc189800f06d604740fa8273031a00c40428077079e0f7c00685470eae210c1258846810b063413986b50c460b5400c83c907b2151c1788109008209ec42b886110c6213c42281850fa6133c1cb4077800a0c4c18880170072003c1b5811d03ea09cc0188187003a02142a580d104ce022c1d4849107720eec2768077013a2b5a03bc00506220c4c01c81f504e6005c045849109da1214007836705aa0bfc187803f06d604740c686b5020604ec03b80f917e607044bc81e11665040e248848509da15f427686b501f207044c18981186e13e436b898681f313b407c8bef0496051a07cc49d04962fca045c01703ea00c40c6804880cf2fc413c8bee80630acc002800f06ce00ba007c031056600140fa82730b1a00e400b830f06220bfc189805d037603e41a1834506820d94033800f02060104276867708f6144c045810713f2044c03d8b5482272f1c0878ba08117144c58089f915ea090412589f080cf01742a580d104ce01241d4849107720eec276808b00ce07e4042809c81f30acc0dd800506220c3c0fa805d006209cc00b858d0072152c17f831301a2099c1bb807713ae003c04287d11fd20ea424883b909da019c04ec0f9040a009c1c687850e2202742278aff185601f45a94077808213b42488a7080630acc002858d00720c3c18882ff00ee11ec24881bb00921f4463e803118c6144c4b6811306ee0d045f8835f12f209044bd435f848a092c4c442f187060dfc1e484ef08c909ee42e885b1c5901de002830f0622017403b41f9830e188c71683e108ae053203bc2b30b1a06ec03b834114e20eec3424077856606ec00281f502de163401c803f00ed06ee01081f906ed01de187831105fe0c4c03b8995137207444d24077837601dc276835f05e2074424e8979133612f413d42f193560bc44d0435f937e26dc178c6c3099e30fa13dc19d0d862762102cadf1a5a2cfa0fac0170566039468341bb86be26620d4c0dd1b1217742f184270b89053632c8d9e8073005c29380388297098c6b2403981ca00e2083c1ef029500e615986e901ba00e42468005061e0c4417f8313029a017424b81070ec6081429a80490062318c2e281130bc1041e020810709821f44084414d802e150424084970352381c2bf85bd09e5052e7e68bc28117022c3ab411386ca29c2083c1070fa2040a01cc6e90566037401c80050622044c4bd800506260c444d582ff133e190401f89a90bfe1ba416a82b30c561fe43da814b04760ddc1a289ad03c61adc333414b800a0c4401f89a9062626ac2ff86e90e720c4c18889ab0336318c4d686b70be23f3a089c039007e001418882ff022607444de4113807200141898311007e1234089807705e1044e002831100720bfc13d897c80ef06142ff89d280730014188830f00ee25e42468993007e1ba415980dd1312) (q (ReplayFast.packedGroup 6 0x7f431a824f1631204e1bf838310231894232480f821a313436e835507b20f241bf838109e214d424485bd06da2bea2c6c10d189a1b1c40782f10b1a1264470809b1245203e36283550dba239404a809b0d961234494458d8b1a237404a883085e3122c17848098e5e243448586b912051fb61ec83c909de122c278413b8276018c0c247e58c3e19da3e5c7cb0fc91f86246882c8fa70f6400c81090e7e0412396c72d0d8a1afc4ab47d1925a026c47447cd870a0dfc7b44773870a0dfc3b944e5989a139418f861f1a861f2e3e589430d7e24fa3e5c6c90d8225523e1c8990d92227a3e0c8990d82228a3dfc6c111f51ef624c85a28f7324ec36489468f670d3c2e087af84b238623d5c39911051e2600983d100e633b42e083988ee718542b1476d80d22d5a2a0c0990a810bc61ec861705e1166e00d861b0b3504ae00980448253049c094812b06e63be419f81588ec70f241b6475781d62f02280c3c90a0201843a9c26106e91d0e43188610d86217239fc5091a2d1cf600c80ad091a02ca169c2d3182d1a461c283810d211cee4508949153a239a2dfc5bf0e76250c35b89408e771af436189568b7f254c4aa86b9127d06be1c283810b7e06ba0e5c1cb02e205cc471472f8e5e255c36089408e5f1b1c35d89428dbb1b744a986c91281053e032814e8e5b255435d8952846f0d4411b4719989a1b7436286bb07322552383cc4d1216242435b86c3121a0e6448142018402089410e8b5a8deb16b403046dd8d8a1b1c49f46cb90761b1441645598cb2156410546ab869e3862348c5bb0af51a3e1c2838112a235b4451468d870a0e044838d6d112119e61c28381128a35b444d46778c8e367a338c3db07a20d6c15b80dd0b8919b648c891b0d6e247a140c281118518d631a88a08c1f0dfc307466b870a0dfc00d8eab0c2a15a2307c60f165119a624d80448c87006c6918f71032118f61bf8c148c5718ac4a7407d86fe3204594807d132118d644886c5113d18ae4a686c5120d183e010837f1ae116f647e89190d8a246a2d7c8e10d8223a22d1c013008d0c261ec83088b37187c0ca445380260f442294543879201841b682071de10b9e17382d905ba22ea173c8ab05ce242a16fc51311560b7c46c451385b20b5c45345018792018418a836c85fb01fc5ab4179904a212404a88a681ef0b140b382fd049e091c0bc80f70e5d13ee27a847289bf3cbc15684d58176351a04fc11107da009c04f42e990a223ac174890a893f0a446be43bd879a150a184c019020a0c24085420198d6086c5b541cd8ad208042b141c587e634c465e844d0a960ef426f402f893e07340e2802f0715127e1dc8a70890f0dec1f286d8857b16b436d869284f70af413d44798c8e184c365868e88cf13e440b8d011e120a1c769445189ce37fa20bc0990b350d6e15b82631b110d2635b863b1d3908fe11f829d196a346c1ad42fb80fe01140168ad482073e7c0818adf023e2bfa160c64d0d290a260f18af48503234c36288d084e317fc742862d050e351a081cf9f15ed034e150860f02ea09c4081875505121be406942699b160a02129c6030c5d09462ff86c30c5908f61a08252844f182c0b8826d0ea608f20e1c2a1012a182c17d8d1083831b7416741998dce355a08ecbe104023292077c0ef0d21044e05d845481df186454f86171562184c55c86330c6a04740778aad02260b541718aa5067e0dca077c619153e04744b082a10c2e2ac404c86330c2a2adc3098ab9044e0bbc74c874d0eaa1bec68087a7082e11fc55a84cf0d8e03ba08ec6330c322a7c30b8ab10c262ae424c8487156a2acc0e18a091e7a1ecc3bd811d155a0a7419782ef05820d7208ec6171562186454f81c31412184c55c863309322ad42678487156617f431585a30136272c79e87ad1a321ec427d85130c2a2adc0cc8a8706720704004828b14ba067408e8a2e83830a7c1348a2f180604740e041c38c6618d430a8ab70c322a7c30b8ab10c262ae42fe825106922ab41a18f7306ee0b540e1829f04c628ba0e1c00909e629740e189ca869318cc1608c4c84a3121c55984410c262ae43198499156a133c31a8615156e186454f85fd0eaa346437d87a70eee204c6fc84511396094471e819b06922a1c0cc827b155a28bc14e82ef0afd0d2612886350c66186454f846708f20a7455642518c66186454f861315720d0c1a48aad154a0b041284479818218d43198615156e186454f86131572119c55682ef05820d6c3358c6504863eec51744679ee6070c0e0c3030b7a2972089c619153e185455b8ab90c120aec4b08099054209bc3a687550df6340437c87a71026044c5048343082e11fc55a84cf038219b42cb8d2114b9105e4b08609089a2474559849f088202ec660846b1386146c23384170956140426a87c0822718640898a9e844f348c54f862b028a0cbc2d78ab10c2e122c23c8d57156a2acc2898a2f09f6089c55c82ef0d8e3432113c2a1044e3a9c601809513960c8452e817104920d643bc87510f5e3bfc136422785aa0bb416b89cb154a139c11345af9a462a7c150861104f2115438a8d191ae63a6417582d71572297455286131aba35ec51785af02ea2ada315c0b9017e25842438ab28333348c1a082bb059e18540cc8a2f04a7095c1bb4199956e0d0454f81b502ea2f840cc825306ed) (ReplayFast.packedGroup 6 0x248c274892f0a1e23840588099175e2eb434e84ff12de19746d58bb310ee21742d885cb018d002662686b90336004c00487bd1246124c30b804b8332012a117c013036a012a004c63b189a1ae40cd863d07120024489420b87b60f6400c84990c32367c32c833f05fe382c0578184801318f41c4844d0c0e0c9c626837f00321264691847f105e236c05889110132110400487a90bda270c2a7854d0cc236ac5f0820b174d0026150863d07121bec0048417115a0b543a9419b8d32018c31e8c4d1012122c47f8125864e1254482838911f9018e31e8c4d06aa018c34c86bb10121cb424a848b064e246c49583891291018e0318957189a04941aa8953055208bc4a486010336090c3e787f70c5d066e0318957189a049436e835512a60aa4117894908aa16f423e8937087a18041cc8883065e02fc3a78c4d070a0e040cd82490b0218d431581a10bc20964140445592a618f4626838912563dd43fb88030f9e3404121839911060d2c47c845508ea24da22ac0bf0ec20b9e62683850702066c2c0862b03420e6c140846d09ea3c2a121c5b30b8216ec140862b034232c2117cc4d06aa049403189570dba254c154822f04861332124c19f033a18ac0d78280848731341c283811ada18ac12181a10f660a02121c953189a16f41c283811ada18ac12482e7048624aa173c6030c5e1fdc3e78d01090224dc1cd85751ad616cc3d5424992a620f4121892b04a6200c25183810a0a00c468b88830ab623e2121c38506fe0e0c3108cf91a0615a42d588f902de063417387ef11cd08be031812512a60aa462686dd092e11f4244883d126e24ac05d86030b6d0496193806312ae1a444a78d2311ce0a74052891b091e24ac05c8d570906126c2f78937107a28b405d88d308aa0cb40d08d0e8173239c4a4801b1142065454e40a59a46252431e801b071224ac30b8d57032a1cea031cc4d0d8e018c05280b9024a1cbc3ec85ef1aae118a092c0b900c6029431e848b064e12540d7854908fe0d3c2e087d907321acc2f786390ca613d424c8d57045e053c1978243112a249c41881251241090e1c4889b128a20dc4988125854a067c05d839b024908be449890f122a20bc48888ed122e0a940cf860901761104195822e8173018c052863d01720924245858d04861254170c3270a91090e31e847f073204ec31c8499092a0c9c2d982431126243c48a89110b76182422082e1122d090e29f8389119a226c41b8243126114fe463889510622484121c243017614fa2c6c63d1ee212542a4813b0bde355a2a4c91f12960e244964249989a1b1c31e838507021cbc4658031065a24bc2318f711a46355c6b6893b11c2185c49e829d124606841c48913093620d405d8e788173018c0528c4d0d8e092446588770172118e231841392760c9e193841288c7152c44c801b1a46065454e88e081730cb462686c70c7a0e141c08f711a46355c6b6893b11c2185c49e829d124606841c48913093620d474c80b919a1104e7b8866a8493018c052849504910c9e2d587728493004c08b804900260f4403c863d1ee2122c0a7876d119a0e24463414f90f20e2443a411780260f4403c88c50eda21ca052cc4d0d8a004c1e888610e5a045c43f80a511ee194c3ec807906aa1db414040a5822e313439683550d8a0b740a786cb04920a9414e863511ca02947e388b90f6607441404249989a104c43f8327049222e412a801307a201cc11a4249989a1cb436e8f0b0a0a24d405f835507020e142e1862b065e1ecc31a819f04921522193c87f06aa004c1e88326882721fc396835500260f442e08327850201e43b6414f86aa3134362872d022e21fc19782a70172053c3ad82f185e216ec2e0862b03420a02178c19b189a0e141c085810c5606840cf82810c6a0d3c3d7414f989a1b1408b887f01720a9c16e832f0e5a1cac3bc835904760bc42e08f0b046a13d40a742f186aa091c1404117989a1cb436e83550d8a0e041a887190e7e14240188e8d0b8223dc49a862b05022a0c16e81a1022e20ec15380bb0eb61da478680e905671e240af4117989a1b74396850906a203043c4816480c7018c0868019022e0acc6918f248567045c04882f5189a1b141aa838507061b7439686910c56118c24684751a0620ec49a88f7054e02ec19580d70e261d9468a8413034221fc14085c10e31070e1a88b2c82770d4432b4117821a3134362835507b20f2400c84f1016602bc69186dd0e5a24a434884d70c560e0424b84810b7a24d41cd8c1e80c7018c08b813b021a313436e872d0fa61b141aa863d0702070c407853509122eec2de83ab1719070e409847511ca123449a883b0176070a09dc10d189a1b7439687d307b20f2427887630081045e08b8063027604343f682f105ea18f46268381064e12541598bad174e2b9c32e8edd00be2db2193c10d0fda0bc44b78bac822f018c08687ed05e2045c5d642b385ea3134363891311b6243c24c829d1e3a11fc417875512221be40894117821a25bc26b8117125a1f4c5c0413b821a1fb41ed83c907a204ea031c10d07b60f241e8858d00c61fb409dc619030a04ec6cf82c90081018e0868c4d0d8a0d5431e86dd0e5a1f4c087880f102624a422780970d96018c31189470712125c2de406385661cb4086835507920e141c18d0310fa09f419380630312))))) (q (q (q (ReplayFast.packedGroup 6 0x65444a81cb02d5012e1d4800d0026012a02dc19d033e233a006c00900c618f41c28383121a016c46c800d064e1a440878905120e20b415080bf071223fc30b8d031aae23ac44882e3033e15fa05fc063001a02fc481810f00b60f641e488fd091e13a406940bf801a018c03cc48b11fe049431e400d80c6016c46c860b0012243462683830702242436182a3120601e468b88eb05c60034480803108e612044388475052a20b447f86b31d1a35cc2e0862b0e9a15f4140400d989a018c004890d00b62364305890905461b0c48180791a2e23ac1718641024602fc38381c30b8203a41408333001a0b1a05fc12300c624246268009121a016c46c860b05461b0c48180791a2e23ac17180bf0b7a21c424688ff0d2218ac1cd8d271ad5048e62680630012243402d88d90c16242415186c3120601e468b88eb05c602fc2d1411b82922f0205fc43d08fa14ec48084c9092e122441688ff013235cc4e187a70ea901e60318c4d12121b0c481805b11b20a8c3058009121a13d42828509120221c405f811b11d60b8c03c882d024616f409d8cc1027104ee031890905461eb468c8d730273122447f412380c62424151811b11d6048c3d888011d41048e0318909017e0024486846d0736241c38085bb05cd046e05f8063189a002448683850706194c681834b0fb216cc2dd82810c560ce40d0875d05161f543d88cb11982241431088fe80f3018c004890d189a242436189030a0a24042848871017e13d402d88d9054612346a988fe80b70024031890d189a0e141c18d23121217fc361890300b6046c68181230a1201e2091c0630012243469189090bfe3134361890300b61f4c09182b310e1048e1c183850012018c486811b1a06348c48485ff189a1b0c481805b028a01e208dc0631a4624242ff8c4d0d86240c02d88510012243431e83d9079217bc3128623027623fc278890510e2135c1c485bd087a11f429d890109ea125c05f8e23012e20b202dc06312123134004890d024623fc08d85bd08fa240402d85ef0c4604ec4828871017e125c41682ad04a6354c3fb84f50f9e090c356405b8b7a367c31c847d12022424348862b092e20b4156805b120a14f412982b50ff1016e156837f064605bc0c686350492016c0de411b80c6048c47f8909189a0024486863d070a0ea41c489050c46046c0b7818f031a22ac31a89b50492230c54b834f0b8208ec35985310bc1048e1bf83830156138c408410f864e241431e849311fe0e2424d88fc81a7236400c882d01a623fc083c0b1099e02645d640d3864e24141bf83830c2e11946ab809101a62242052c01304c6011203cc01907b2042c031887111d6190462686c312062144174813901d61da43b587290246135c47f87e1066a0024031890d189a0bc417b401781d601a4569810f167900260318c4d0d3200242df80a50d6e24240838c4d0d6e23940cd8079002d066e305823b04c2096c13188b911a2227c17c819d053e05c40db826c80f30cfc472801b00320dd41bb830106060adc15c88b910c2227c0c8883b015a05c404a8b82802f313435b88e50c760f641c2801307a200641c088f7066e06641ba819b062a21840848017113e0adc6b6867101ba0ddc4a688d1068616d443f807901d62f2c10d8b4a802f127c171829f041623440ce801706ee0d0c3ab887e802f0a3415c883b012a3c743a6801703f23452105c29f05c60d040d780dd129a0ae40cf883b012a3c743a687651a2a04e40fcc0bb10fe24d428381608337313435b88f70332127c47282e3066e182c31d8383070222e40fc88d1068206bc06e894d051e0a6c15b82b9033608cc44f883b0e9a16cc0cf88170d4e345427a80bb08e624d20fccc4d0d6e22e40e888f683370a6c15b826d02e2227a0ccc26104b6060645c81d111a1041e0048063189a029435b8909055e03740638c4d0d6e23dc4688181061e041a0c0c37504c2041e0e888b8818f0abc19f82ff06e50296031890b014a0abc06e88d3018e0c447058375067e098447c81d11175031e0c08c4d00121a64031890b014a0abc06e85bf020e10f406383d90792004c1e8801909e214ec23e851906863be417f8ced18c1060662680090d32018c48580a5055e16fc0838497052a127c1318ddc820f031c4958063121602941578c4d00121a6431e838506fe005400980190cda0e244a4862301b20dcc2b482ff03f1031e34c8c4d0012031c2df40d987b60f6419f814c814b002462686990b7e029449580c7891202e6009848d008d029606380631216313400486990b7e029406c8106814b031c4a788e70012254c1bf88a10172067c052816f02e20de42d588ba814b239c15186050c5e1fe468c88a117c22a5c5228f7f04760292083c06312161a641ed83d907060adc13181cf03520ddc1ba833f0ab1036614782931abe0a4c147801b002606cc12d8180818f00244a988e70c0a0e141c08d6d035e2284469819d048a1ce2052c0631216026c778886280130024052849b092a123c41e84831282348c495893711ce13e405d80990542036466040a5864e0024052891a80130c9c0cd8699189a1ae4004893b0916082c24c832711c612542458925106e0a8448a847f126208bc33c839b020d002662686b9064e066c15d869907b60f641e4837f07a20064004849b092a123c41a84831a46) (q (ReplayFast.packedGroup 6 0x17fc316880110061be43bd85e5104e09c406a82f305ea0bbc04888a510963f1c45f41f5804605a20cec19d07a2004c0398ced04f6011a0cec023033a0f440098ced034a08a4021800d0d6a243441f82a703ea1b9423e8955127206ce2ff81b283eb00341ec83c90dd6250c24784e9125a07362678c38833b0f440098ced00e6003435a81b507020adc37386e90dae19bc4a1868f12aa24e42ff819d123e010c41f81cb855a06ce05d8b24833b10e41cd8c8c832b06947d5417387920db44268189042d05b61ef8234823b06943ce40d980c60e0c1c080cd08e614cc7c840238046098c03185d90792097c030825907a2004c04ecced0d09018e031800d121501f6006800912ad01be64481c902fd016e00986690091012e0098d090255008e011800d07b20f24009805b0baa17640108049008a125c2488fcb11322254267806f0f920db40308203093a09840258c59111a0bbc448405b8046003402d820700420c9202dc07d00b6012e1c08385004600342e7857b0026006c12a81b304c20dfc0b783790706012402283a909220394073849b092e1bac02586a90bf6189c13b82030e0501f61bf805b02de0de4011800d079201840e585d9004203640098049075201141e4806102de03840fa826504321d0403e406f86fe027202dc3c917c21f24011800d070a0dfc1c085d50bb2016c3e68cf91efe07f4229806f01b2195404ec09d0b4a2c9a04ec0130092027457f40d986fe0e0460b8b6d01b101be1ec83c91c55016e1c08023001a2f8400d819308a607f40ca85d90baa0f243e483d906fe004c307805b0caa0a6429b84e91e72202a02dc11d16720fac64b402380b62f8402d806f1292008c4a988a107b60f641e4838507060f440b981751176239c30c8ef51a4617ec18d82030a8e0b240b6886280b7008c4a9801b00de06540c9816f1142348c35a823b070a0e042e786e704aa15ec48588d300b60cb4689406f8046254c1c2837f0c2a01bc0e685630baa190a037c02312a618541c2837f0ad1008e450823d004601bc469819d0d6a08ec1c2837f0baa158c1bc85fd02de2762037c023047a0dfc00d85d504aa1f340c883788047018c485825b00c6242c0048957068a08f445082ab04760e141bf801b0026234c037819d06961abc47c85ef066615a4130869102de3dfc0d98fcf016e2e94011423d914208ec4a4823d11a6067425a423d914208f40cf81af129d08f64a488a1047a1ad479b87ff0dee0aac11d81be847b018c12d890a845f0f746c64125823e0492114c34f1771089e36a878884171ae423341f983be3a920e3c6031385070e30884f283830fcc1cb41bd855a18ba0dcc2f5069903461be80d0835b00cc0d641b787e62eda05fc62506c5007e00f80be81ff1ae407f41b1885a0eca0d4c3210bed066e29681c683331b8c550418f87f2290a0c6c613038100f6216803c82d70d147da400d8cb600320a6c3f30451052e1f68dee826710740994149895606c209dc1e90f2104e600f8fd4824b0fcc7604123879a2c1a077c9af19e102fe0fd8fda814b0fbc6ca406f801a018c485800912ae0d1400d801304b6098c2dd81b30097004c7de400d989a006c009800d009601bc2df834506b602fc15c80dd014a16ec0d98e3c814b0034626804b00de16fc05f82b901ba02941a580ef0d86041e47988b303a2232a077cc4d009601bc00685bf017e0ae46c480c7833223da05fc00d189a012c03781070b7d02960068c4d009601bc2df834507b20f2400c82611de20dc46c483750e8613bc28082b9060202b4084804080df02fc24b800d0012006c00c806f024620fc052837501de22f4092833f018e0c0c1bb88e910ca02b415b80951a5e228a092c009001a01bc09180a501de05141ec801911f6042c3ab886502720d040924139917a074446a40ef86ea05147788301061221943ab88fa80df003400980ef027202fc21e800d001218f441f8887014a0d0c1ba837700de13dc2838939017600240068377055e23a41ba82d50096255415681250af22192037c03502ae01bc29d4139817e10f400680090c7a006409188870686029424f837506ee05740b08035024a0abc76e8865015a14b40204125801200341bb82b71146006c70588e91de222f40c8817117c1048e0068107802603be1ad804481b3108c58240bf80960034004863d07b60e141c084cd056e098c1ad8d6d047a0ddc4aa895111aa0d0c19f80d90bfe068444388fb01de152431288e905461c0405f40ef84c60adc0a5855f035102fe246883e8097012c24a80be81a7072c44d888d02ee222205fc7bd0097003400483d90792006402580bf04ce034c4a180ef0936123c41f84e9020e24b2069c01306b601240098668817f012c00682bb01ba0c9c004863d0792006c00983d101a602fc6c482610372064c0308ced1a46108c76a88e2817f002405f40d386b602fe69188e88097003400983a9009602fc1ad8048817f0c9c00680090c7a0f6c1ec854911d2185c063814c80970ea400682bb01ba0c9c004863d009611341c48549119a0d146c4835b06e6098444d82d5017e22d2025c3a9001a0aec06e8327001218f402584930a92231c1a28d8906b60dcc130889505aa22bc05fc29f044d012e00680090096099c1d48327057618f400d83810bde185c2a483451b120d6c35782610ba2) (ReplayFast.packedGroup 6 0x133c073c24f17dd03860048013008a012424280e101ce126c24b807d00c61ad401186d7000a04740c4811507b20f4428782ab0c5a1fdc3fc87650f6a06e40cf88df041623a20dcc3d907a2143c4978943037621dc1a1852b06de03a416a8e9f069223cc07d885c833f0d7c26c819f11e2216419f83031b35067e6808f3d0416221c47d886501f614aa0c4c00900260114024849707b20f4424280630dae143c070800501ce126c24883c91c5601f435a802312462484494892d11ba13e472987f7102e3c24780832911de0dbc1818c3712de215a0c3c0090026011402484970936018c37586910d6a24f44818077849e01da08ac00900260114024849707b20f44242850f0936124403183c91c5601f449f8935099e065461b40778556067c03b81be80fb002400980450092125c03e890b00122284127806300260114024802307b20f241bf8be9092238ac072892b17de113c5c2407d9282002445080630d6a004c02280230dae1b9c15c895712a6045403e836f05aa061c060800511ce394c3fb87f9102e34647808f1b11f205c418088ba830f018c36b894112ae045400480130092008c1ec83d100e614541dd86a080fb250403186d712ae045400488a100460f6400983d1068216241a188d30a2a220c122806916b9018e0048013008a008c031807d057236220b6c4f509f2033444b411589ea13f427c8883019a24da07fc93f04ea232a06dc60503390366468876d10fd02a600983d102d9003603d8afc8013003406d8115001a036c06c8937001202a44a98385070235b44a78023017603fc031890b0d6a061c46985c10176061c35588d2830f0ab40d082470acd03fe1ad80088153123c24d86d3125620f40318d23059e356447385ef05aa026405484f51d4d002600680d9126e036c1c2838312ae002435a80ff12160cc40c48953092a123c24d8633128224ac41e85fb09f202ec31c8cc1030e1a8a0c4c90b12ae002435a862905521bac2448497125620f426a8f2e81ff00344ab800901b224dc06d86e90dce25044a980ff022b010c41e40ff89f2002435a82ad1e5202ec389871b1a02200c23485e70311036606d800d00461214241847d08ee20f44a9892b055a03fc47382b101b216fc6268f2f0dd6200437c864b01aa220c04b886306223e9206cc00d01b6121441e848312a60ab423b892b022a1ad436b8f2f01b220047828882822b0d6c03140ff92a6180c15689410132035438a871b1a32200c137898b1e220b542df8d591215036e01183c900260f4406d843f01fd036e006802300260f4407f8385070235b429c85310012018c338879512ad003600680db0a7204520d9c8cb0eda21da0cec2a31482394a066c38307020334239419592aa13e449f4189855a18b20a3c2ad054e242208ec60b0bfe239208ac0db07920f446b140db8702047402180db033a00341c28d6d00460624372847d0912003435a8115028e242441684df11fd051e19881b3032a20ec74282dd028e20aa0d9c00d0d6a24a441882a90365051e198800d0d6a06ec0ca883b10463a1417982f5104a051c410419588820cc400686b5054e02ec79487130e36205c68088031d3611ac79781cb1299045600686b5002620cc49a890112420a9c0fe82710372069417982dd10b222c44788147068e04520c4c381023a010c06d819d0d3200341c28d6d00460f6c1ec83c907060f4437582bf091e18cc24184e90bf6143c32c8189032a24bc0e68920832b18ec00686b509f2240c49e883506620a9c7948713102e08a474d88cb0b6606520e5c5711a2906261bf801307a230b43508c1317e202046768035160233d43c0411d8046004c1e880ff82d20d9467640db81b6004c02383d101fe359c13d807281ff004c01183d106d1036e15b800d0dce1ba4021801307a203fc67680730cde04741ec819d0d32143c06d893509f2310206dc023056e003437386e90086004c1e880ff0b1233b4039866f023a06740d286b50bfe036c41984f9074a003435a88171e02351441585b31f55036e00686b5055a09443fb8801102e1be406d82871d3616cc119411d801a1ad449f8835125e17fc0e540ff86fe0e04021800d0dd21b9c15b819d0c761ad41c28d6d004603fc49e893f106a17fc156862d0fee1f3c40b8229119606941a082390b66171c74d8285067a32c443b893b0cde33e425040ff8702010c00686e7033a18ec35a83851ada0e0c07f894d10720ab412887f71002205c37c80db1e5202dc143893309f61a8a07fc043001a1b9c15b819d0c761ad401181f5031203fc114887f11a2047433785b3046a24d20c4c043001a1b9c41d82b7033a18ec34c802310361c5c06a8091031208f42fe860b04fa23920c4c81b0e2e0354048802307b60f240b7824311ca3bf40c4894700c222e42d8859715b5090e40d87171032346426e82a112523ca423b8934847b0e04021800d0dce20ec40d871701aa024440c87b5056e1ad41c28d6d07b60f443c085c50bbe1654333866505aa133c13b892911ca11dc1508f29126907d615b81f50bfe003435a8f270c76003435a80ff104608a4413811d0cde16cc419823589f21a7a114c5b5067507d631d800d0d6a0e0c1c082ad04a21fdc40088170df2036c79480b7050e1a8c74d84f50b6616d423988c9034a3db20cec19d03e907f600686b50552))) (q (ReplayFast.packedGroup 6 0x5e004837f0032005c02086b5013e17f430e86810c36184c30f8e110cfa040c410885710be2184426809917122e542a8819c813f031c0028017001219dc02086b507b20e141c18019015e21444108865054e0cc433a84cb0bf60b0431c8109109e2f04069809f09ea3c0440e881f0f8e1dec2948e8f06c2020416c82d705f605cc424409f9782001442882a706fe0e0c00983d1070203342398073108202dc58584fd013e0972069c2a710ca0f641bf83d10a1e216405d84f904ba300c04fcc1304e6027c61b40af808200241c28383015d031e0208009070a0e0c42e80af8146031c2fd4041800a005c00483d9070a0e0c00c8c4d0082240c42e80af01be17ec3268dd9021222645e0824f0f3102be42e800900321874309861f1c22037416a81028083313400280170012006406980e7015e0104309861f01c21f2a020c6c10012037c33b804110ca24b43e8818880830f6c1e4838507060f440c286770bf60b24020886481cf313400b800906fe0e0c00c861d08ca037c69180ac81a73134002801700120dfc1c1801901a6039c23280ad0cee03ae69187ca81cf20b44288019015e23fc2688097171d034e00288510012006430e861f1c2225640c488fe802f00140048019002e0b54069861d0d02184c30f8c4d0f9602cc06e80e110a223fc46c84d101362e3a070c01901661b24749892910c2239446884d10136091c5cf40dd800a1f2c004890310ba248c49f88e10552070c68c8e930eee232c1238cce81a7005c06980a3189a18f406f84930936248c48983890825034e00b8009070a0e0c0698675000a002462680dd000a043a069c00901a6313431e86c101be124c24d867705c1037e002800901bb19dc3e540d3802e028e004809d870a0e0c33a4017802e006400483d91cf901de48084f91219016e127824d00960c7445884f91179012e03b88a2802f005c02183a9000a0dfc6e48851108a093c0738be717d22f0404f802381ca2e1200bc0050792006c00983d1003210fc6e4885110ba028c21c8bed048e0034425836516ad0016002805b013a0022002c02306860cfc00983d10b12016c1e4804b06da0014004838506fe0e0c00c8313062e19ec00b861d08ca0394056402380b60f24025836d00120f641c283830032008c18283170212037c1bb80dd01a619ec0208848802f00641ec810910ae21d405988ef115e005c0758057118e2bac6b3824b1129008e02d802281bb00646e740d3862e0c4c15b84c11efe023a063c3d90032193433981091b91016e00486e10012031c30e867704c2096c7eb805b117a23540e888fa80b7034c1318c4d0d7a016c004826104b63f5c0c088f681a70024130825b1fae041c025800906fe006c1c1826104c6031c270861d08ca1cf418987591e31031e004826104b63f5c00288ef115e0744463404b8012004c18c80df009606642a180d31526031a025c0df0096002418c80050026248c27380a70d26150c06980c79b0a0dca025c0090632012c04ec6e106e9012e02580090632001404e85d70ba21b840b580c681a70c641ed83d907920e1400a83d1067e0d0c25c8158818f1a4c273892c813b034c06e801307a204ac12b809c80970374004831901c2139c09f86e10c3a012c18c83d9189a0dd422881290d7a193415d80c681c3002418c800501be31341ba86bd1252098c02d40df8dc20022069c0090632001405380d30dc224b428d83d907a200647b98a930a2a21d419f84fd02162efc47740d38da2257a053c0a701a5037600486e10a01034e30e804a80c7376402d404b86fe0e0c2738464800b018c0da8013009600240028e8700890016004804b1a96113400c80af01be0012025c04b00c6113400483d9079200640b8836d01da02cc06980dd0082377c08140dd8dc218f422781b50036213404c882105720374425818d060a0c5c42781d11091034e00486e1089a00640b880b3009603b41e4836d00c6064407080d3060a0c5c0c340e180121b8407082048323067c08140d3836a002400d86931a92175c0c880d31092092c5cd419f836a0f6400d8019060a0c5c084819101a62dda0c6cd490322034c4248b1103d631620c4c4d1171d05c600486e10312002418c801902e20ae47b983730a020cfc572417182e2018a0c4c0191b5d012e03181b50095061e03181710572213c42480dd03a2212a0b8c1b50255034e0da801b03220e141bf80d3023b186c2d4856a822b05bc1c2837f11ca05d40b889471172186c225407d836a016a031c07d070a0e046b680630d6a19c4031807d0d6a045408e416d91960904459411d84c61ad41ba411584c6002426085dc80fb00241c2838300fa228c323816b022a17ec3e786130c3e1fdc44f8ea1111904562d98647070a0e0c74985bb0bf6222c44e861b034232c444d407d8012018c03e804b1131038631e800900260f44676825b06ea130401a407d8d7a063444f407782da13f4433406380121b84626402386de366c15b812a80130f641e4801300120124022806300fa125c2488e2b004622640e68894804700240098049008a126c248849700fa018c35a80e10dd61a44011892911fe249c2ff80768047002400980450092018c070849107b20f24715807d0c12008c0e68186804703840048013008a012424d849100c60f641e48e2b092e01f4011893f1212) (q (ReplayFast.packedGroup 6 0x5c030836d064208ec021856d185e177c03f801901620f6c1e885c51c1e018a018c8e5006223da031c63d006a018c5b188ef05ae2372031c0350461010e0388063008501c600483c90dea005a031c0090792005c030836d06420af4031807100622392038c64d013e0aa405187f71006205c3bd85e506c20d74127807080c700241e4801700c20db419082bd0c9a027c31c83850706004c1e8838111ee235c47d82a91ca61fdc04788171ada1a8c27a84f9018a23c2021c0090792005c030836d0642004c1e886950be6184c02188e5006223dc07c8e0f00e60362018c29d12aa0b5c7478775102e3c0477d84f5032a00c443f4043801217f41e4801706da029c154862d0fee200c40b877b0bca018c04f836106ba093c038804311dd01c616b888d11d222fc77d827b10d9010e1ec83c906fe0f44460888f11ea23ec021827b087e23b4437851508720e2427e8c7e80c70aa400483c9002e0db4053862d10061dec2f28061070a0e0407c8e0f00c621ac6b68cbb049e222a00bc0170012031c04a80710bfa186c309861f013a06d411d800500121ad43e58e9304ca352416a830b00fa0a943648a8311ca0454783407d921224146ce88d880e3025400b80090cee01c40028c4d00fa1f2a04ac017000a002404a867700de22443e0809d989a01c62ec839080df002433b8005070a0dfc00983d10702097c12c8dd91ada33b43e58071189a17642ea85630392027445a88a5116e22f42da806f19590276038837f07020b4c08084231daa252c4a288cd0b6a2cea04ac017000a002400d861b0c3e0254482889111b2097c455819702ee2f8204ac0090c3e184c2fe80c7002e0254472888d0d920aa43168259100617c445f40958026027404a8045053a031c004861f0c26186c00b823b04be09640598c4d0d921ee445c80ab11a232d419681628167002430f861d003202c43408142812b002430e80190c3e027405880c70c26186c2fe80170476006c00983d101ba097c12c819719da02543648c4d0bb2175410280f102f1025600c80b1053a02ac41d892910c2025468284ec813b031c004861f0c26186c30e85fd002e08ec00d8019013a02cc06e825f032e02d462686c90f7222e4494886102ee015c04d8ae0816b005c12f80090c3e187400c80b307b21a0473e82d1016a326206ec29d112a21143e182ed013609a204ec29d018e002430980170476037407c830d013a227c3e188671ca634d465d409d8012187c309861b0c3a17bc2fe800507b20e1400d838307a20e0412f82591ada065c6cb82cd0a2a1f2c14a8473189a018c04e85d501562c3206ec0090c26186c063801701ba223c47a88f704be096436488a911820bac11f40dd853a0024309861d002e08ec19582d706b21de43fd80dd113e22543e1898a81bb0b5c14e85fd0656031c00b823b06b21de43a8826f01220024309861b07b20e141c1801904be037408581410cea313436487b9196a22e206ec0090c26005c0028385070603040a186750ffa31341a887ca818f001448180170012037447080d30bfa186c309893b018e22640ba80de818f097c12c88b311960cb406340df927e08ec5ce80ff04aa22ca069c00512060a7411d8009070a0e0c33b8943066217ec32688f305ae0d643bc875101be034c62687cb1bb20c9c44c893b02ea17a206fc5ad0b5222cc65a893a81bb005c00280090c3e19dc06f85d501b9037e004861f0cee0014481801701a603760758c4c81a719dc4a1833104760e141bf86b50db6158c49f842f1275031e14e823b070a0dfc17583590ef21d4465a826d127605bc08e40b791e6383c2f288ca8157239417588b88147029c729862d0c06237204fc331065623ea04ec8b9117a22bc43488b105520a0a047c3310fee200c40b877b0d460d84127804a80c7004c1e8838307b2145406282a90c5a1fdc40188170ef6023c03185e511a9018e154833109f2018c35289270b6a231a047c5e51191018e27c82830d4a21ec2da886a80b7002400287cb1d2619dc03186c911ca22e4126805a80c70024459816d11c2016e04782eb0d122f9a011c3211a91005e00280090046005c33b80630f950106009810f0089005e62680a3189a005c00486db008234ec45c4031819a24d200bc023001200c4626809d0082005c69d88b2802f005c0118031189a002433b809f070a0e0c02080b700b622a432685fa80b722f41988143012204fc07482a900120f64161864502b2016c3b38e9f0a263a1c0558825115e3a444c580bb0fee22c440b80cd09ea1a8a05bcd3b0011016e15488190ff2262c02d88fb06621a8c27a84f9015f0334478405b8eee2064004832b06ba0d8416b80af016e3c0427c805b11bd02de47480ab125902be3e280cd09ea055c17e8528813f002462680050146010469d88aa80ef13d406680768083010457a8be7099607ec5fa404183c22bdc26581f307c100c631480de804700243098041013e001462687cb0c7a187400983d1070202bc48189231d2633b446581b3048e00c45f7844f00461282057cc4d0012187c30d800500260f44364890511b23a4c67688c316ae01a443882370b6616ec48381a11d42324c658409f800a31343e580090792004c1e88909127e3a4c67688d101b2091c1a88bef1d06148c7f38bec8083005c004861f003218743408d5b0285) (ReplayFast.packedGroup 6 0xdc5e040418b0e12b416284bb01a100fe5f28cf5189d00c65fa8cf517a5008e0f280f280370f9c1f48c3a803337ac1ca401780a6131467140158c4236da009c3b11dc63d946dd8cb908f62c7a007c3ef0b0a059c3a487870efe1bcc3af800f0dd90026002808919ba0414345816509ee03040658e11060e02b2002c005002e313400a80090032004c24a84890045004e00a80131b0e00640028017189a0054004801b004724a435f892d0d9e3a4c11388750eda231a00dc0b900290066004801b0032005421e844d0c7a002401185490d9e3a4c113803f022d008e00b863d002a10f40028c4d00261afc6c380448037113400280170c7a313400a801b0046126401880410a921afc022c9190712251a020c01b001200543678e93022e005411380091d261b3c226863d006200fe1c4814f0eda2332018c0090033186c00c40238b46006e0028015092a11f424b801b054e0aa441d401b8012006c011861b0062251c41b893101761502011c005002e3134004838506fe008c35f8c69128d00c630d861f11c5008e00486770032252a00dc60d000a005400480230036026c04c8821107606a431788250ff2346465a401b80460244306854b002a002400d803111ca20ec30f809710c206a418f8d4104fe0ac40c94031800a005c62680090d7e18bc40086f900623ca449c87e511bd00c600488290fca20fa011c60d0012008c018862f10021be401f86770c3e237c5ba8828807f005c62680050d7e24e45ba883e8063005c00a8935107602ec06b87130e2a34043d18cc10062270a011c0170012099c0118935107602ec13c8177022a22e444f85ad04be178a011c60d000a0054004862f0ff2200468c87a30df232d479f82d505da008c42c81a91161008e00b8009038e044c2648d491049001600b863d002a001400480791212008c2fe861d0c36187c47f890511b20e2415188fd087a11f424b862f120220b43fc80bb01321e8c6a981c7006313d4264853a804700140048677121a00644828023000a005c00a8079121218046268013091223fc23e8497120220b402284410176051c0de81b51aa61fdc346869b0a7a1bf2011c0050032241431e801500120dfc1c1801311fa0e2447f84e11aea119200cc009070a31ba00bc0090dbe005600c8015000a008c00b8009070a0e0c35a867b00621f2c48486470cee3a4c69c861d0c3e230c48288ff11b200fc020889102ea05f2020c023000a1ad400480310f9619dc1c28017070619ec3238d39120a187c46c89091d26230c00a890309920e046b6890703423a843fb88010f9e1f1c65885b31aa2176c27a84370a4900fe4828909070a0e0411d8245112235b448385dd0a7a06842d985731d4100c635a8005004600246ec8040802b005c00483db07920e1400a83d10971008e00b800500120f6c1ec83c9070a0e0c00a83d10032008c16a84b900620db4275861d0cee17ec3e5864d017e0b6c0258212806300541c283db002e00641e883c90012008c25c8031025e00fa021c55117a500fe5e082d505a20b1447986c10d9223ec23c88f6806300541c283db002e001400c83d10792002401184b905aa1ad400d8031008600fc27287cb0c8e34e41098196807f002400d8dd9007d010e0188015070a0f6c00b800500320f441e48009004612e416a86b50706085c021805b05be184c23c85fb0b5e193417588a8806300541c283db002e001400c83d10792002401184b905aa1ad4018804300961f2c031825f01560b7c6cb86c911e5018e0048e93000a0852025c015070a0f6c00b801907a20f24004802309720b541c1861308f217ec2d7864d05ae1efc06940439dea1392018c015070a0f6c00b800500320f441e4800909721ad400d80310b3619dc3e5803f8ee63812018c015070a0f6c00b801907a20f2400484b90d6a006c12f8dd900de139430d81968047005c0048385070619ec6024019802e00241c28383189a19fc33985fa802f002400c83c9002e0db47438061063a04aa00cc00500320f2400b806100120db41908023121a01c4366869280470f2400b8061001216b40028019004623ac46c890300120f2400b806106da0c8434986b50062206c3fd804b1ca62422018c645066e1a6477d86a300ee21c2011c00500120f2400b806106da004c1e880f91c1e01cc438876d1185006600483c9002e01841b683210032238414e802300e20af449f86050c5a1fe44018d190ef602dc14e82d70f4a09b411d803e804700241e4801700c2008c1b6401980120f2400b806106da0064011c6b5004500660048c4d0d9a002402180190c72193404f804b12ba00c431887f71006205c3bd835d00c60b5c47486a31df613d427c886d019a237a031c8fb0d4613d427e84f9015e21ba025c0090792005c030836d06420af200cc04300e200241e4801700c20db4190837f003215b42f98695016217f4309807d048e012c46888bf119a231c413809901b62ec42a88ba88097313403880090792005c030836d0642010c2b686950bfa184c03e80630b9a10dc127823b12ba383c018862d10021f1c294804b034a02a203ec95d00fa383c04f83610ef21fec316803080fb2574047807d0ef1023e1b085e50662235203ec95d0ff61c5c316892911ca20ec04c80d480c70e141c08247049e018c0d78d6d1115018e03880090792)))) (q (q (ReplayFast.packedGroup 6 0x3052002c00508e5006e00d8081010630b200dc01b1869020e28f8c2a81033e4c2908c3680fb01f42fa8aa880fb01f417782e3154501f654a82dd153501e661780791cb6000203cc685040e05a203bc001183900f61d78df7192a00f466b406b822201aa01bc037039d01ae0ee808e80cf00940b382c503ca019c043806a80eb131c010407180a6155c010406f8cc612ac0e2406b8de20f0c0ec40678222021c0b382c50dde1c844064063886212fc2c8802080b71f9c6ea40518b1e3802025c2031f4500fe0888bc0800b00140674037800a068a01ac0050c9100c60028cda805300140c14021800a0f8a00ec0050039006e7c98c3e801f07945a440018002003c008c4370721003e0008bf301022c0a003c1a715ea01fc56a40019846014400080631b6633c41018e431ce230e45f08c050cc60fa42028b93007e0042000c05b00a20004101805d025a2f0403083cb021a081c761801b02f60df420a800f000e30445c484ad0b0a397c04386d90e161e343938dbd1afe01a4609803506fa00843f585331835001e1be8415075630e40038b9280431054291879a801f0df420a8c1718762e541d5814b006e1c742c385230a3a05146278c510892310a003c58502950006031805100b600ac1be8001081233cc72b87c900c22f040ed800717ae2fec5bf80311711001e028805b000210243e480630756003c0428be08003018c0288001000e37ec0ff8127182a10641d4810d004230e45c983e9089e009c70487850e2202842a584bc80430fa41be8c01170e00842c2844f004e1e1c3bf87850f06145c388879f0142152c1c68c090b9e3f7c6054007800e3052008c58503ca012a003c00100c6014402d8007009e0eac033800f010a0044086811f00ba0db45c183c70796201c3458cdd0012054c6cb82cd00d617bc01484770912143a014cdb101c63e9a008c067010a198c0088b831c121e1c28b81c08023081c0938e6301120f2c73e81090d160b34597817f13c9003e1d583e900560df411d8bd50052059c7ac85510e8207a40ad877f0442088c66f878b0dda0a7c1ce80bd0e6d000603183e900a2016c015837d082a2f04037800f1bf607fc008810d0a9630140a683ab07d207b41628001187a08947d78b1280030b142c281ed00e2000475a8ce90fae1672038c58503da16842e78db880df30447d88bfa801f0fa41be83ab00ce3ec45ea802903d2003a033cc01010a2f72031c051040e3122008c1c90021016e0038b5680a3001c028807f17e5014617e8b4c808b3d4c3eb40418436029201bc3ab161d00d61d58c1480432fec7048b86800f00840034031810e059c0128400800f00c421a8e5d005a001c03a838a800f00c421b8e0d1d5a051410c8007081233cc72b806106da2f040ed810d026e00dc01a8c1717f62e242c28b7f010e396201bc0051cae10d472e802d1c1a01d40278cf5080e058414880c31029001e0188ead043238340a28437000e083c01a801b182e30345f48c1103c616141be840f0ee20ea422b8c131f0a2f0425681d50ebe1e6c3eb84d30b3d001e5f98c23006210dc1be840f000e3e1401b80350036305c6088bfb182616140e084ab1cd500de0028e0d0816014407e836c800f103c0188437178200dc1f38c05008200145e08437006200dc75683e7000e00b476483a9180a046425684351cba383403a806106da084409e805101ca37040e78291057e05842858503094211342e383d70a463132003ccf51366305c0038bfa8083102c01a8c17000f078c0034037800a3ab410c8e0d028a3044600846f1366077c162840b17ba01441b68167095204340e98dcd01e900c601b80310082308a003c0071f6101066d9837d1af204346788c4b00823e140968c39180a0524620404186fa076c2028bc1187206ac01fc54b1bf900de21b80310b2a00d460a403198922fcc0188db30062312c611820f19ea35e40868cf103b60df42c3805b17c100c621b80771f2a102c67a820f00c20db40ed810d00622fac6138c0d17fa2f642c3821d06f60f9401481671bb601bc60f8cf31cae2e2c0388bc08063102c1b6810d00c2076c107806500aa10dc1be803f17ee00c45f48be70106059c1f283ab00521c3c01b8cf31cae2e145e0808704d61edc66f84b30962154c2a78792806f2fdc2058bef008200dc5e0806717e2398c2558044807f102c1b6810d00c2076c107804f007e018c6798e57178201e42c387330e8a1bcc3a587830f4201f45fd8b89011f0094038407d800a076c1f283ab0052121c75b843b095212bc226851b09d2169c34183e308662e4403887dc80f330646048b97005201c613580f680c700fc205836d021a01840ed820f189608741db856f00c601e41d5807080f32fec60883e7008101c6205836d041e03a409e80910e661d143c1806103b608743a5858707ca00a409084871d6e154c71240638e661bcc2c3837d17823e141ea8c111d46304a01fc37d08160db4086806103b6083c67a802d007e2f5c5ea83e50756018c5ee8cf31cae2e0c5e0808703f20b14099874700e22f7a031c58706fa010422b806280ef11bc60b405b8e661bcc61c8c051d460f9c020805b188101c673487231fb901be25684ab17823e14610406397be016e7c28bc080971cd4079404586ce2e1201bc40b17ee10cc107806106da2f9c0ed810d0082) (q (ReplayFast.packedGroup 6 0x6c025800b198e3124620820d040e12ac5f0870517e5000e02583bb0016387c001854b197a004400dc37b06fa3032008c00b0096000c54c80131882160c1dd854b197a0fcc2ca8cc703b60ffc7a787d7010208242cf86631809000e1f9800b00960eec54c8e1f000a0ffc00885d90a7210fc2068003003631145fb84ab1cd9006e1f9804b0016331c0ed85830b3a308c0228c4080070fcc005804b00be043466381db06f60f041be8003077e30342ce8c2100362fac6dd87d70fb6087c22687090f2e339403685b909fa136a008c00b0096017c0868cc703b60074008837d1842110c614401d80be043466381db188a110c62940118096002c66381db0842310425589b080172c0c004c04b002200240058b9280130024009c0051895002661c80130012176400e8fe707fa007c0498c1517c2312474a8696803f00445c9401d988200740088b930596308a00ec4ab07ea1084004801106fa2e4c04980a117c1004e00885651725002e77283bb0a6a117425383d31bb2002a008c005003a00446258c490012004c60a801f0fd2310200fc04b0022007c75e8c38803f0194211804b0fbe176462640138096004c008401d809601942eb855480370014613401980723062008c07b17e6012c2ec8c4d00960eec2ec80190a6a14c4008801b1846310461c837d07ea33bc71d86fe8037012c1dd85d9003214d4298801100ae016431f84210b06308c1be8c41187212ac72381b68033004402585d71892308c626858306fa006461c81ef0271006602585d71892007c602858307ee0fec2618c410ba62f04098865b03de0e9c04b401183ae012a005c3fb09d1001601c8005031e05440028039031e004400e8039000a025403b802b08360df4027840500c601e404c83b90032379c1d18bc100fe002c0144011800a00e40c78011007100661dc805300620e4c0318050800b0194002802f0aa9001601c8005021a35e40344005807200142b283b5005e01a43fa8019007200141da8d3108be116465e87f5009e17341fc84271872006c5f88c47191e01c40108c430952131432e80a7038a07c45ef401b800a00e43fa8c3900ca0ed465e854b1a62013c2e68565084e017c0528dc3198e006c23a848d03b63bc46f9804d1dfa062c01b85f9051a13dc3588c4d08862e54603835717c609ac5014069807200142e6802f16021fc457f8b091eca36ec052854b089a2c1414483ce8033013c1fc842700be029409e8209077a01d400c402f8ba2001200dc12d00bd00466d9805c800b054401c800508c236d400e4005800a01e401c81b1003a10140088730800b024403c8039003a1014002801b06da043400a805501322f0402e83f30105006e01c8405077201e4030836d03b60434096800100aa0264037805c800b00e46da845f08b20ee465e8405009e01e472181e706d60db413f8001003233f42a2802f000a0a3411585cf0c6e006c29d84a500fa0234034407d81f63dcc03e40919b6600e2047c11b18810236046809b012100e60528c15011e00e42e88008811f054401ccc4900962c0c2e8803918722a642e68bf301560fbc1bd841b18823a540474039884e00e2034c53b00362a340348a0e811b197c331808c8157387c61140a982fe321204dc6610135029e6758e88814b172403c40a39aa21ab432884e8814308940aa409f82360152033c6871d8600a472b8cf300022f04033807e800300045ff409d800230ca04dc001195102660008c308123000464e408d8002327a044c001181d01fe0008b8c80bb0004615405580023282025c001185d00f60008c6c805300045ed402397122d445eb800f17f500760008afc802b00045f6400980f62fca000c43700f200046244007895e0022000c015000e008c00084370a21002672b8bc0800310dc237800118821f242048029188210443e484091bf604341bd83e905aa00741d4803d17260024019403d811230e2000c43708de310401e8001005300a4602817b172500a661c8c0516ae14742f5804b1781000621b846f188200f40148001172500a65f08029187100f6208837b07d210247618e5719e60db4086803d174e1fcc5c0403d88222f8401e8b63179e046c257813a807b10441bd83e900671fcc5e0400185960002014c1f7089e047c0484023800e10dc237803c803b37ec0ff8418800f001c60a40178b323f0c1c740158fd20002008c42d199215dc01983af100a013c2028cbd1a62158400a801d002e0fc40144007800e008c02a80108047008c7218010807b10dc3424023886e00f403c8b03080a0ee400c81b10001001e0038000801f003c7ab8022807b00041d78df7007a0f14595807e807b00cc1d78a22800f322c01e80068013013c0938e6300ba0f2c004403b811a00ea04bc587012d0236097808d081210ac238852d0ede0b94727812280771024027842b08e212dc0cd8099004236041a8803b02ba0a5c11640998a5a2c7204bc2251ba901c6201855d0b1601c204ac3ad1a6232f4202804f073e018c3be40918cc60fb42a88e6701221e1c1e18fa881230fb475f8e66811f12ac73287d71c91022609287bb1c1100760198447088a06b400e407f878e391201ec4051c8a3d9c6788c951656062c01e4029806611ec0648029163d016e2c3822500b6003a006c07f001902160ef80f68107078c293408196f6) (ReplayFast.packedGroup 5 0x6c002859500ee3b0c21285d9098600840088477000614ba008c0110041005e017800b000a019401d4009805e002c0028065000e00ec01e400794ee00ba001c0350b25000600080030012001c7388db315fd001e00580070002000c679805c800f000c0038c1119e60002003c007004a000409a805e800f006c1f7837b07fe000420f8583005e04d473d853508ba076c73f4001801600bc72b800100162e4c02f810d178212bc4c78727000e005c00940078016000402f810d1726001c01787f500ca2f040438e1f000a006463382010e3d006600c821f0061005e00d837b07de022a003c0010bb200bc0058e57003616145e0811b0002002c01780071d863a5c5c98023004e006c1f7837b083e00dc6d28f8917aa04343eb877f0a6a154400b40079726008c013801b07de0dec01780010016107c01485830a6a001c019811b178200dc6d28fc517ce04343eb877f1dde010c00b4007803600a42c1802307de0dec017800b083e087c00f8dd50fc6001c3c7401f803600a42c1802307de0dec017800100162e4c20f801f181600cc08d8036806700bc72b800a805300a4011801b000a2fdc0208be48053002c00083ff06da006c002802f00163bbc604802307de0dec20f810d025e00ca011c029004600bc000800b1d2e1fd45eb40298052000401c800a804700bc000800b00461fd400c40238002002c017801b000a16542ee8ec302de01943fa8081004500e602f800b000200bc3fa810d025e2fa4000800b1726087c70f8031978239d46064029800a306401780010fea002a000c00300ba006c018800b08122e4c002809d0b0600a40008e55007100a67778ec30052390400a403980360fbc1bd841f09ea027c01bcbc1007e3692018cdb30111007e09b805e803b0984663401b805e007c005801b014a081c72b820f19e62f0400e8c0917ee01ac5cb401d805e00740058e1f198e076c72b801b1532308c5a486f30e1a08940478ed0805f000c61c40258006001461e401f800630ec00f8ebd0039007e00f8bf5184a0014627800b003a087c02f8a991cae33cc0868c43178239d45ca401f803a002c1ff8fe71956000c61d801d0bb232bc005801b1d86301c002805b195900761d0801b0132000c02e8e1b026e00040978135021a081c03f8bc1004a09ac04280148037006c5f0809919ea002a00dcbe1001633d400d800b1c3e309200dc00b1d2e006c6798e5700be04340028a99003a31d45e48ba315da31ca00ecc43189e2e542868bc08037000c61d4011845e143c25f864f0041000e0028c4b00063124005804b077600440778c148023002c025842100062a6470f838707da))) (q (ReplayFast.packedGroup 2 0x2fc400d802f000a116c00580071d2e000c00080a91d86300c22e8013175e003c5f04005800600bc0058409000a019476180611cae057c00385350776176400e83d30146095412f84e914e20b441a940078006000402a4003800e0054001802b06fa00bc033800a8007002400b802f096e14b40058409009e) (q (ReplayFast.packedGroup 1 0x26003804880031c940004007805a0002002c0730001000e214800196ae00bc0028003001a29dc000400580022a64025400180023102001c0030002) (ReplayFast.packedGroup 0 0x4b0006001c00083bb000a002413d8007008d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22164 : (runProg 6 (evenMask 217) (s22164,get4 s22164 0) p22164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h66 h68 h80 h85 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22164 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1134,Z5221,Z1134,Z1134⟩,⟨(R u101 Z1936 101),(R (R Z7438 u16 16) u80 80),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u8 Z369 8),Z4246,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u27 Z1363 27),Z5508,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),(R (R Z7744 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3197⟩,⟨⟨Z660,Z4524,Z660,Z660⟩,⟨Z1528,(R (R Z6941 u16 16) u80 80),Z1528,Z1528⟩,Z2406,Z3373⟩,⟨⟨Z911,Z5080,Z911,Z911⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7184 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2646 u123 123),Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1160 21),Z5319,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),(R (R Z7456 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z485,Z4308,Z485,Z485⟩,⟨(R u27 Z1397 27),Z5636,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),(R (R Z7808 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z691,Z4592,Z691,Z691⟩,⟨Z1546,Z6986,Z1546,Z1546⟩,Z2443,Z3445⟩,⟨⟨(R u27 Z954 27),Z5106,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z7233,Z1813,Z1813⟩,Z2778,Z3694⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4124,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u8 Z1204 8),Z5431,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),Z4376,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z5805,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2317 101),Z3274⟩,⟨⟨Z722,Z4668,Z722,Z722⟩,⟨(R u91 Z1584 91),Z7042,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2516 121),Z3517⟩,⟨⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R u37 Z1883 37),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u120 Z2841 120),Z3752⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4180,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u120 Z1242 120),Z5474,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2158 108),Z7554,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3174⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4444,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1506,Z6903,Z1506,Z1506⟩,Z2367,(R u120 Z3305 120)⟩,⟨⟨(R Z773 u80 80),Z5020,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1631 u16 16),Z7122,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2587,Z3578⟩,⟨⟨(R u21 Z1098 21),Z5177,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1903 101),(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 (R Z2910 u116 116) 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1138,Z5276,Z1138,Z1138⟩,⟨(R u101 Z1940 101),(R (R Z7442 u16 16) u80 80),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z437 65),Z4256,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z5552,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2260 108),(R (R Z7764 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3202⟩,⟨⟨Z669,Z4544,Z669,Z669⟩,⟨Z1534,(R (R Z6945 u16 16) u80 80),Z1534,Z1534⟩,Z2418,Z3382⟩,⟨⟨Z920,Z5088,Z920,Z920⟩,⟨Z1726,(R (R Z7192 u16 16) u80 80),Z1726,Z1726⟩,(R u101 Z2729 101),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5326,Z1182,Z1182⟩,⟨(R u101 Z1988 101),(R (R Z7460 u16 16) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3052⟩,⟨⟨Z501,Z4324,Z501,Z501⟩,⟨(R u27 Z1401 27),Z5691,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z7816,Z2276,Z2276⟩,Z3241⟩,⟨⟨Z703,Z4612,Z703,Z703⟩,⟨Z1553,(R (R Z6997 u52 52) u116 116),Z1553,Z1553⟩,(R (R Z2460 u16 16) u44 44),Z3456⟩,⟨⟨(R u91 Z971 91),Z5112,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,(R (R Z7253 u52 52) u116 116),Z1818,Z1818⟩,(R u120 Z2790 120),Z3715⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4132,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1212,Z5445,Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z554 91),Z4392,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,Z5840,Z1483,Z1483⟩,Z2329,Z3283⟩,⟨⟨Z739,Z4688,Z739,Z739⟩,⟨(R u91 Z1591 91),Z7062,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2529 121),Z3524⟩,⟨⟨(R u68 Z1027 68),Z5155,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1890 101),Z7340,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u120 Z2888 120),Z3763⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4196,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1319,Z5480,Z1319,Z1319⟩,⟨(R (R Z2193 u44 44) u59 59),Z7644,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3181⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨Z1510,(R (R Z6917 u16 16) u80 80),Z1510,Z1510⟩,Z2376,(R u120 Z3310 120)⟩,⟨⟨(R u65 Z859 65),Z5063,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,(R (R Z7133 u52 52) u116 116),Z1641,Z1641⟩,(R Z2591 u116 116),Z3593⟩,⟨⟨(R u21 Z1102 21),Z5190,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1908 37),(R (R Z7424 u16 16) u80 80),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u57 Z2924 57),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u85 85),Z5300,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z7447 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨(R u91 Z1381 91),Z5575,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R (R Z7783 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3207⟩,⟨⟨Z677,Z4560,Z677,Z677⟩,⟨Z1538,Z6953,Z1538,Z1538⟩,Z2430,Z3417⟩,⟨⟨(R Z930 u66 66),Z5092,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1759,(R (R Z7197 u16 16) u80 80),Z1759,Z1759⟩,(R u101 Z2740 101),Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4088,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1195 u85 85),Z5383,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z7465 u16 16) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z509 u66 66),Z4340,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1422 91),Z5760,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2294 37),(R Z3260 u123 123)⟩,⟨⟨Z707,Z4628,Z707,Z707⟩,⟨(R u27 Z1560 27),Z7013,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2466 108),Z3491⟩,⟨⟨(R u91 Z982 91),Z5116,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u68 Z1851 68),(R (R Z7287 u52 52) u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2804,Z3722⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4148,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1228,Z5453,Z1228,Z1228⟩,⟨(R Z2138 u44 44),(R (R Z7487 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,Z4412,Z565,Z565⟩,⟨(R (R Z1498 u85 85) u89 89),Z5852,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2342,Z3294⟩,⟨⟨Z761,Z4708,Z761,Z761⟩,⟨(R u91 Z1598 91),(R (R Z7072 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2560,Z3566⟩,⟨⟨(R u21 Z1044 21),Z5162,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1894 101),Z7371,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u120 Z2895 120),Z3786⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4212,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1331 u25 25),Z5487,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2201 108),Z7675,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3186⟩,⟨⟨(R Z639 u5 5),Z4484,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1514,Z6927,Z1514,Z1514⟩,Z2380,Z3325⟩,⟨⟨Z894,Z5067,Z894,Z894⟩,⟨Z1654,Z7162,Z1654,Z1654⟩,Z2613,Z3601⟩,⟨⟨Z1108,Z5194,Z1108,Z1108⟩,⟨(R u37 Z1912 37),(R (R Z7429 u16 16) u80 80),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u121 Z2932 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z7451 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z475,Z4288,Z475,Z475⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5600,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2268 108),(R (R Z7792 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211⟩,⟨⟨Z681,Z4580,Z681,Z681⟩,⟨Z1542,Z6976,Z1542,Z1542⟩,Z2434,Z3437⟩,⟨⟨(R Z935 u66 66),Z5099,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1763 u66 66),(R (R Z7201 u16 16) u80 80),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z2774 u56 56),Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,Z5424,Z1199,Z1199⟩,⟨(R u8 Z2029 8),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z3105⟩,⟨⟨(R u27 Z518 27),Z4360,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),Z5788,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2307 101),Z3267⟩,⟨⟨(R Z718 u80 80),Z4648,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1570 27),(R (R Z7031 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2478 108),Z3509⟩,⟨⟨(R Z1011 u52 52),Z5131,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z7297 u16 16) u80 80),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R Z2830 u56 56),Z3743⟩⟩,⟨⟨⟨(R u8 Z263 8),Z4160,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u120 Z1234 120),Z5470,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2145 108),Z7516,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3155⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4428,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1502,(R (R Z6897 u52 52) u116 116),Z1502,Z1502⟩,Z2350,Z3300⟩,⟨⟨Z768,Z4910,Z768,Z768⟩,⟨(R Z1627 u16 16),(R (R Z7079 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2574,Z3572⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5171,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R (R Z7402 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2905 120),Z3813⟩⟩,⟨⟨⟨Z352,Z4232,Z352,Z352⟩,⟨(R Z1355 u89 89),Z5496,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2252 108),(R (R Z7701 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3193⟩,⟨⟨Z645,Z4508,Z645,Z645⟩,⟨Z1518,(R (R Z6936 u16 16) u80 80),Z1518,Z1518⟩,Z2388,Z3337⟩,⟨⟨Z904,Z5073,Z904,Z904⟩,⟨(R Z1658 u80 80),Z7176,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2639,Z3616⟩,⟨⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u101 Z1932 101),(R (R Z7433 u16 16) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2942 121),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z5236,Z1135,Z1135⟩,⟨(R u101 Z1937 101),(R (R Z7439 u16 16) u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4248,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u27 Z1365 27),Z5529,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),(R (R Z7755 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3198⟩,⟨⟨Z665,Z4528,Z665,Z665⟩,⟨Z1529,(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),Z1529,Z1529⟩,Z2412,Z3375⟩,⟨⟨Z913,Z5081,Z913,Z913⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7188 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2703 37),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1162 21),Z5320,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1985 101),(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z488,Z4312,Z488,Z488⟩,⟨(R u27 Z1398 27),Z5656,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),Z7810,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1547,(R (R Z6988 u52 52) u116 116),Z1547,Z1547⟩,Z2449,Z3446⟩,⟨⟨(R u91 Z964 91),Z5107,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z7235,Z1814,Z1814⟩,(R Z2779 u56 56),Z3708⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4126,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1206,Z5432,Z1206,Z1206⟩,⟨(R u57 Z2070 57),(R (R Z7480 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z546 91),Z4380,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,(R u101 Z2320 101),Z3276⟩,⟨⟨(R Z723 u80 80),Z4672,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1585 91),Z7047,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2519 121),Z3519⟩,⟨⟨(R u68 Z1018 68),Z5139,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1885 37),(R (R Z7304 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,Z3756⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4184,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u120 Z1245 120),Z5475,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2159 108),(R (R Z7562 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3178⟩,⟨⟨(R u68 Z605 68),Z4448,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1507,Z6906,Z1507,Z1507⟩,Z2368,Z3306⟩,⟨⟨(R Z774 u80 80),Z5057,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z7124 u52 52) u116 116),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R Z2588 u116 116),Z3579⟩,⟨⟨(R u21 Z1099 21),Z5180,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1904 101),(R (R Z7408 u16 16) u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u120 (R Z2911 u116 116) 120),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1139,Z5284,Z1139,Z1139⟩,⟨(R u101 Z1941 101),(R (R Z7443 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),Z4260,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5557,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2261 108),Z7771,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3203⟩,⟨⟨Z670,Z4548,Z670,Z670⟩,⟨Z1535,Z6947,Z1535,Z1535⟩,Z2421,Z3384⟩,⟨⟨Z922,Z5089,Z922,Z922⟩,⟨Z1734,(R (R Z7193 u16 16) u80 80),Z1734,Z1734⟩,(R u101 Z2732 101),Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z5332,Z1183,Z1183⟩,⟨(R u101 Z1995 101),(R (R Z7462 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z504,Z4328,Z504,Z504⟩,⟨(R u27 Z1403 27),Z5696,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R (R Z7843 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3245⟩,⟨⟨Z704,Z4616,Z704,Z704⟩,⟨(R u27 Z1554 27),(R (R Z7005 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2461 u16 16) u44 44),Z3463⟩,⟨⟨(R u91 Z973 91),Z5113,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1819,Z7266,Z1819,Z1819⟩,(R u120 Z2792 120),Z3716⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4136,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u8 Z1213 8),Z5448,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2112,(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),Z2112,Z2112⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z555 91),Z4396,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5841,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2330,Z3291⟩,⟨⟨(R Z745 u16 16),Z4692,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z7066,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2541,Z3525⟩,⟨⟨(R u68 Z1029 68),Z5156,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1891 101),Z7341,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u120 Z2889 120),Z3764⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4200,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1324,Z5481,Z1324,Z1324⟩,⟨(R (R Z2194 u44 44) u59 59),Z7650,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3182⟩,⟨⟨Z621,Z4472,Z621,Z621⟩,⟨Z1511,Z6920,Z1511,Z1511⟩,Z2377,Z3313⟩,⟨⟨(R u65 Z866 65),Z5064,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,Z7135,Z1647,Z1647⟩,Z2592,Z3595⟩,⟨⟨(R u21 Z1103 21),Z5191,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1909 37),(R (R Z7425 u16 16) u80 80),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u57 Z2926 57),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u85 85),Z5302,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z7448 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z465,Z4276,Z465,Z465⟩,⟨(R u91 Z1387 91),Z5587,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),(R (R Z7787 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3208⟩,⟨⟨Z678,Z4564,Z678,Z678⟩,⟨Z1539,(R (R Z6955 u52 52) u116 116),Z1539,Z1539⟩,Z2431,Z3432⟩,⟨⟨(R Z932 u66 66),Z5093,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1760 u66 66),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z2748 u85 85),Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4092,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1196 u85 85),Z5388,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z7466 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z510 u66 66),Z4344,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1423 91),Z5767,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2296 37),(R Z3262 u123 123)⟩,⟨⟨Z714,Z4632,Z714,Z714⟩,⟨(R u27 Z1564 27),(R (R Z7023 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u108 Z2467 108),Z3495⟩,⟨⟨Z985,Z5127,Z985,Z985⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z7288 u52 52) u116 116),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2806,Z3724⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4150,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z5464,Z1229,Z1229⟩,⟨(R Z2140 u44 44),(R (R Z7488 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4416,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6885,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2345,(R u120 Z3295 120)⟩,⟨⟨Z763,Z4724,Z763,Z763⟩,⟨Z1603,(R (R Z7076 u16 16) u80 80),Z1603,Z1603⟩,Z2561,Z3568⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5163,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1895 101),(R (R Z7399 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u120 Z2899 120),Z3787⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4216,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1350,Z5488,Z1350,Z1350⟩,⟨(R Z2222 u123 123),Z7679,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3187⟩,⟨⟨(R Z640 u5 5),Z4488,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1515,(R (R Z6932 u16 16) u80 80),Z1515,Z1515⟩,Z2381,Z3326⟩,⟨⟨Z896,Z5070,Z896,Z896⟩,⟨(R Z1655 u80 80),(R (R Z7167 u52 52) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2616 u52 52) u59 59),Z3613⟩,⟨⟨Z1110,Z5205,Z1110,Z1110⟩,⟨(R u37 Z1913 37),(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2933 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1151 21),Z5313,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),(R (R Z7452 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z478,Z4292,Z478,Z478⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨(R u108 Z2269 108),(R (R Z7804 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3214⟩,⟨⟨Z688,Z4584,Z688,Z688⟩,⟨Z1543,(R (R Z6978 u52 52) u116 116),Z1543,Z1543⟩,Z2435,Z3439⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨Z1773,Z7203,Z1773,Z1773⟩,(R Z2775 u56 56),Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5428,Z1201,Z1201⟩,⟨(R Z2032 u56 56),(R (R Z7476 u16 16) u80 80),(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z522 27),Z4364,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z5796,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2310 101),Z3268⟩,⟨⟨(R Z719 u80 80),Z4652,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1571 27),(R (R Z7032 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2485 u80 80),Z3510⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z5132,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R (R Z7298 u16 16) u80 80),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,(R u120 Z2837 120),Z3746⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4162,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u120 Z1236 120),Z5471,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2154 108),Z7519,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3158⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4432,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1503,Z6898,Z1503,Z1503⟩,Z2351,(R u120 Z3301 120)⟩,⟨⟨Z770,Z4980,Z770,Z770⟩,⟨Z1628,Z7108,Z1628,Z1628⟩,Z2577,Z3574⟩,⟨⟨Z1095,Z5172,Z1095,Z1095⟩,⟨(R u101 Z1899 101),(R (R Z7403 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 (R Z2906 u116 116) 120),Z3814⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4236,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1356 u89 89),Z5497,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2253 108),(R (R Z7719 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3194⟩,⟨⟨Z647,Z4512,Z647,Z647⟩,⟨Z1519,(R (R Z6937 u16 16) u80 80),Z1519,Z1519⟩,Z2389,Z3339⟩,⟨⟨Z906,Z5074,Z906,Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7177,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2641 u116 116) u123 123),Z3619⟩,⟨⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R u101 Z1933 101),(R (R Z7434 u16 16) u80 80),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,Z5256,Z1136,Z1136⟩,⟨(R u101 Z1938 101),(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z406,Z4250,Z406,Z406⟩,⟨(R u27 Z1371 27),Z5549,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2258 108),(R (R Z7759 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3200⟩,⟨⟨Z666,Z4532,Z666,Z666⟩,⟨Z1530,(R (R Z6943 u16 16) u80 80),Z1530,Z1530⟩,Z2414,Z3378⟩,⟨⟨Z914,Z5086,Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7190 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1164 21),Z5324,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1986 101),(R (R Z7458 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z497,Z4316,Z497,Z497⟩,⟨(R u27 Z1399 27),Z5671,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2274 108),(R (R Z7812 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z695 u16 16),Z4600,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1548,Z6993,Z1548,Z1548⟩,(R (R Z2457 u16 16) u44 44),Z3447⟩,⟨⟨(R u91 Z967 91),Z5108,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z7242,Z1815,Z1815⟩,(R u120 Z2781 120),Z3710⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4128,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u8 Z1207 8),Z5443,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),(R (R Z7481 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z548 91),Z4384,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1455 21),Z5825,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u101 Z2322 101),Z3277⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨(R u91 Z1586 91),(R (R Z7049 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2523 121),Z3521⟩,⟨⟨(R u68 Z1021 68),Z5148,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7337,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2858,Z3759⟩⟩,⟨⟨⟨Z300,Z4188,Z300,Z300⟩,⟨(R Z1248 u72 72),Z5478,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2168,(R (R Z7563 u52 52) u116 116),Z2168,Z2168⟩,Z3179⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4460,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1508,Z6911,Z1508,Z1508⟩,Z2371,(R u120 Z3307 120)⟩,⟨⟨(R Z775 u80 80),Z5058,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1634,Z7129,Z1634,Z1634⟩,(R Z2589 u116 116),Z3589⟩,⟨⟨(R u21 Z1100 21),Z5181,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1906 37),(R (R Z7409 u16 16) u80 80),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u57 Z2915 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z5291,Z1140,Z1140⟩,⟨Z1958,(R (R Z7444 u16 16) u80 80),Z1958,Z1958⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z450 65),Z4264,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5570,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),(R (R Z7772 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3204⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨Z1536,Z6948,Z1536,Z1536⟩,Z2427,Z3388⟩,⟨⟨Z924,Z5090,Z924,Z924⟩,⟨Z1735,(R (R Z7194 u16 16) u80 80),Z1735,Z1735⟩,(R u101 Z2734 101),Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4080,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1184,Z5333,Z1184,Z1184⟩,⟨(R u101 Z1996 101),(R (R Z7463 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R Z506 u66 66),Z4332,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1404 27),Z5716,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R (R Z7849 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3258 u123 123)⟩,⟨⟨Z705,Z4620,Z705,Z705⟩,⟨(R u27 Z1558 27),Z7010,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u108 Z2462 108),Z3465⟩,⟨⟨(R u91 Z977 91),Z5114,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1846 108),(R (R Z7279 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u120 Z2794 120),Z3718⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4140,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u8 Z1215 8),Z5451,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z4400,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5846,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2332,(R u120 Z3292 120)⟩,⟨⟨(R Z747 u16 16),Z4700,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),(R (R Z7070 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2547,Z3563⟩,⟨⟨(R u68 Z1032 68),Z5158,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1892 101),Z7347,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u120 Z2893 120),Z3780⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4204,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1329 u25 25),Z5485,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7652,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3183⟩,⟨⟨Z628,Z4476,Z628,Z628⟩,⟨Z1512,Z6921,Z1512,Z1512⟩,Z2378,Z3317⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5065,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1650,Z7149,Z1650,Z1650⟩,(R Z2593 u116 116),Z3596⟩,⟨⟨(R u21 Z1104 21),Z5192,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1910 37),(R (R Z7426 u16 16) u80 80),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1146 u85 85),Z5304,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨(R u91 Z1388 91),Z5591,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2266 108),Z7789,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3209⟩,⟨⟨Z679,Z4568,Z679,Z679⟩,⟨Z1540,Z6956,Z1540,Z1540⟩,Z2432,Z3433⟩,⟨⟨(R Z933 u66 66),Z5095,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1761 u66 66),(R (R Z7199 u16 16) u80 80),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2753,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),Z5401,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z7467 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z511 u66 66),Z4348,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1424 91),Z5773,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2299,Z3264⟩,⟨⟨Z715,Z4640,Z715,Z715⟩,⟨(R u27 Z1565 27),Z7026,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2472 108),Z3496⟩,⟨⟨Z989,Z5128,Z989,Z989⟩,⟨(R u108 Z1855 108),(R (R Z7295 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2824,Z3739⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,⟨(R u120 Z1231 120),Z5466,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2143 u44 44),Z7509,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4420,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1500,(R (R Z6886 u16 16) u80 80),Z1500,Z1500⟩,Z2346,(R u120 Z3298 120)⟩,⟨⟨Z764,Z4728,Z764,Z764⟩,⟨Z1606,(R (R Z7077 u16 16) u80 80),Z1606,Z1606⟩,(R Z2565 u52 52),Z3569⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5164,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),(R (R Z7400 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 Z2900 120),Z3789⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4220,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1353,Z5492,Z1353,Z1353⟩,⟨(R u108 Z2250 108),Z7685,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3188⟩,⟨⟨(R Z642 u5 5),Z4492,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1516,(R (R Z6934 u16 16) u80 80),Z1516,Z1516⟩,Z2382,Z3327⟩,⟨⟨Z898,Z5071,Z898,Z898⟩,⟨(R Z1656 u80 80),(R (R Z7173 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2619 u52 52) u59 59),Z3614⟩,⟨⟨Z1111,Z5207,Z1111,Z1111⟩,⟨(R u37 Z1914 37),(R (R Z7431 u16 16) u80 80),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2939 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3885,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 Z1152 21),Z5315,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1972 37),(R (R Z7453 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z483,Z4296,Z483,Z483⟩,⟨(R u27 Z1395 27),Z5607,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2270 108),Z7805,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3219⟩,⟨⟨Z689,Z4587,Z689,Z689⟩,⟨Z1544,Z6979,Z1544,Z1544⟩,Z2437,Z3441⟩,⟨⟨(R u27 Z941 27),Z5101,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z7209,Z1787,Z1787⟩,(R Z2776 u56 56),Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,Z5429,Z1202,Z1202⟩,⟨(R u120 Z2054 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u27 Z528 27),Z4368,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1428 91),Z5799,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2311 101),Z3270⟩,⟨⟨(R Z720 u80 80),Z4656,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1572 27),Z7037,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2490 57),Z3512⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z5135,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1876 37),(R (R Z7301 u16 16) u80 80),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u120 Z2838 120),Z3747⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4164,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1238,Z5472,Z1238,Z1238⟩,⟨(R u108 Z2156 108),(R (R Z7535 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3172⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4436,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1504,Z6901,Z1504,Z1504⟩,Z2353,Z3303⟩,⟨⟨(R Z771 u80 80),Z4988,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),Z7113,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2584,Z3575⟩,⟨⟨(R u21 Z1096 21),Z5175,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),(R (R Z7405 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 (R Z2907 u116 116) 120),Z3816⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4242,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1357 u89 89),Z5506,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2254 108),(R (R Z7728 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3195⟩,⟨⟨Z648,Z4516,Z648,Z648⟩,⟨Z1521,(R (R Z6938 u16 16) u80 80),Z1521,Z1521⟩,Z2392,Z3341⟩,⟨⟨Z908,Z5076,Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7180,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2642 u116 116) u123 123),Z3620⟩,⟨⟨Z1132,Z5219,Z1132,Z1132⟩,⟨(R u101 Z1934 101),(R (R Z7435 u16 16) u80 80),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2946,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R (R Z7441 u16 16) u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z411 1),Z4252,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1372 27),Z5550,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2259 108),(R (R Z7763 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3201⟩,⟨⟨Z668,Z4536,Z668,Z668⟩,⟨Z1531,(R (R Z6944 u16 16) u80 80),Z1531,Z1531⟩,Z2415,Z3380⟩,⟨⟨Z918,Z5087,Z918,Z918⟩,⟨Z1712,(R (R Z7191 u16 16) u80 80),Z1712,Z1712⟩,(R u37 (R u21 Z2716 21) 37),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5325,Z1180,Z1180⟩,⟨(R u101 Z1987 101),(R (R Z7459 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2998⟩,⟨⟨Z498,Z4320,Z498,Z498⟩,⟨(R u27 Z1400 27),Z5685,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2275 108),(R (R Z7813 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3237 u59 59)⟩,⟨⟨Z702,Z4604,Z702,Z702⟩,⟨Z1550,Z6995,Z1550,Z1550⟩,(R (R Z2458 u16 16) u44 44),Z3449⟩,⟨⟨(R u91 Z970 91),Z5109,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,(R (R Z7244 u52 52) u116 116),Z1817,Z1817⟩,Z2788,Z3713⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4130,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u8 Z1209 8),Z5444,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2100 121),(R (R Z7482 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z550 91),Z4388,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1470 u25 25),Z5837,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2325,Z3280⟩,⟨⟨Z737,Z4684,Z737,Z737⟩,⟨(R u91 Z1590 91),Z7057,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2525 121),Z3522⟩,⟨⟨Z1026,Z5150,Z1026,Z1026⟩,⟨(R u101 Z1889 101),Z7338,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u120 Z2887 120),Z3762⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4192,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1307,Z5479,Z1307,Z1307⟩,⟨Z2170,Z7643,Z2170,Z2170⟩,Z3180⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4464,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1509,(R (R Z6913 u52 52) u116 116),Z1509,Z1509⟩,Z2374,(R u120 Z3308 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5059,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1636,Z7131,Z1636,Z1636⟩,(R Z2590 u116 116),Z3591⟩,⟨⟨(R u21 Z1101 21),Z5182,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1907 37),(R (R Z7423 u16 16) u80 80),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u57 Z2917 57),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R (R Z7445 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z455 u89 89),Z4268,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1380 91),Z5571,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),Z7774,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3206⟩,⟨⟨Z676,Z4556,Z676,Z676⟩,⟨Z1537,Z6949,Z1537,Z1537⟩,Z2429,Z3394⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨Z1737,(R (R Z7196 u16 16) u80 80),Z1737,Z1737⟩,(R u101 Z2738 101),Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4084,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1193,Z5381,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R Z507 u66 66),Z4336,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1421 91),Z5736,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R (R Z7850 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3259 u123 123)⟩,⟨⟨Z706,Z4624,Z706,Z706⟩,⟨(R u27 Z1559 27),(R (R Z7012 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2463,Z3488⟩,⟨⟨(R u91 Z980 91),Z5115,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u68 Z1848 68),(R (R Z7283 u52 52) u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2797,Z3719⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4144,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u8 Z1218 8),Z5452,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2135,(R (R Z7486 u16 16) u80 80),Z2135,Z2135⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z558 91),Z4404,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1496 u89 89),Z5851,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2341,Z3293⟩,⟨⟨(R Z749 u16 16),Z4704,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z7071 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2551,Z3564⟩,⟨⟨(R Z1037 u116 116),Z5159,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1893 101),(R (R Z7349 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u120 Z2894 120),Z3784⟩⟩,⟨⟨⟨Z346,Z4208,Z346,Z346⟩,⟨(R Z1330 u25 25),Z5486,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2198 108),Z7664,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3184⟩,⟨⟨Z637,Z4480,Z637,Z637⟩,⟨Z1513,Z6926,Z1513,Z1513⟩,Z2379,Z3321⟩,⟨⟨Z883,Z5066,Z883,Z883⟩,⟨(R Z1653 u80 80),(R (R Z7159 u52 52) u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2606,Z3598⟩,⟨⟨(R u21 Z1105 21),Z5193,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1911 37),(R (R Z7428 u16 16) u80 80),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2931 121),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z5306,Z1147,Z1147⟩,⟨(R u37 Z1969 37),(R (R Z7450 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z472,Z4284,Z472,Z472⟩,⟨(R u91 Z1390 91),Z5599,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2267 108),(R (R Z7791 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3210⟩,⟨⟨Z680,Z4572,Z680,Z680⟩,⟨Z1541,Z6972,Z1541,Z1541⟩,Z2433,Z3434⟩,⟨⟨(R Z934 u66 66),Z5096,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1762 u66 66),(R (R Z7200 u16 16) u80 80),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2771,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),Z5402,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2011,(R (R Z7474 u16 16) u80 80),Z2011,Z2011⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u91 Z1425 91),Z5778,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2304 101),Z3265⟩,⟨⟨Z717,Z4644,Z717,Z717⟩,⟨(R u27 Z1566 27),Z7030,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 Z2473 108),Z3508⟩,⟨⟨(R Z1010 u4 4),Z5129,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1857 68),(R (R Z7296 u16 16) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2829 u56 56),Z3742⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4156,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1232,Z5467,Z1232,Z1232⟩,⟨(R u108 Z2144 108),Z7512,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4424,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1501,Z6891,Z1501,Z1501⟩,Z2348,(R u120 Z3299 120)⟩,⟨⟨Z765,Z4732,Z765,Z765⟩,⟨Z1621,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),Z1621,Z1621⟩,Z2573,Z3570⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5165,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),(R (R Z7401 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u120 Z2901 120),Z3810⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4228,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1354 u89 89),Z5493,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2251 108),(R (R Z7693 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3192⟩,⟨⟨(R Z643 u5 5),Z4504,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1517,(R (R Z6935 u16 16) u80 80),Z1517,Z1517⟩,Z2385,Z3331⟩,⟨⟨Z901,Z5072,Z901,Z901⟩,⟨(R Z1657 u80 80),Z7174,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2632,Z3615⟩,⟨⟨Z1113,Z5213,Z1113,Z1113⟩,⟨(R u37 Z1915 37),(R (R Z7432 u16 16) u80 80),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z2940 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z5318,Z1158,Z1158⟩,⟨(R u37 Z1973 37),(R (R Z7455 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z484,Z4304,Z484,Z484⟩,⟨(R u27 Z1396 27),Z5616,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),Z7807,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3232 u59 59)⟩,⟨⟨Z690,Z4588,Z690,Z690⟩,⟨Z1545,Z6982,Z1545,Z1545⟩,Z2438,Z3443⟩,⟨⟨(R u27 Z945 27),Z5103,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,Z7232,Z1812,Z1812⟩,(R Z2777 u56 56),Z3691⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4120,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1203,Z5430,Z1203,Z1203⟩,⟨(R Z2059 u72 72),(R (R Z7478 u16 16) u80 80),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u27 Z531 27),Z4372,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z5804,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z2316 101),Z3271⟩,⟨⟨(R Z721 u80 80),Z4664,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z7038 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2493 57),Z3515⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5136,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z1882 37),(R (R Z7302 u16 16) u80 80),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u120 Z2839 120),Z3749⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4168,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R u120 Z1240 120),Z5473,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2157 108),(R (R Z7542 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3173⟩,⟨⟨(R u68 Z593 68),Z4440,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1505,(R (R Z6902 u16 16) u80 80),Z1505,Z1505⟩,Z2354,(R u120 Z3304 120)⟩,⟨⟨(R Z772 u80 80),Z5003,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1630 u16 16),Z7115,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2585,Z3577⟩,⟨⟨(R u21 Z1097 21),Z5176,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1902 101),(R (R Z7406 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 (R Z2908 u116 116) 120),Z3817⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4244,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1358 u89 89),Z5507,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2255 108),Z7743,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3196⟩,⟨⟨Z656,Z4520,Z656,Z656⟩,⟨Z1527,(R (R Z6940 u16 16) u80 80),Z1527,Z1527⟩,Z2401,Z3372⟩,⟨⟨Z910,Z5079,Z910,Z910⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7182,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2644 u116 116) u123 123),Z3632⟩,⟨⟨Z1133,Z5220,Z1133,Z1133⟩,⟨(R u101 Z1935 101),(R (R Z7436 u16 16) u80 80),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2947 57),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22164 ok22164)
