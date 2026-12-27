import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 206716307144760) (lf 114362497499206) (lf 57349)) (node (lf 6510092319) (lf 3187075) (lf 6510092319) (lf 6510092319)) (node (lf 103916399665309) (lf 8486529178191163850776) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194654) (lf 103363622961166) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1188972293469028356) (lf 17114833137) (lf 8560172059089269456956) (lf 1188972293469028356)) (node (lf 3825541157) (lf 1134992877333479452) (lf 3825541157) (lf 3825541157)) (node (lf 1459212463387459588) (lf 8265006123018195828766) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029942616135) (lf 8191093040436098662420) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371454885892) (lf 3326241) (lf 122060555403356) (lf 83418980840616371454885892)) (node (lf 1071953480082833550) (lf 837765197531136046) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972615) (lf 1135017070146060352) (lf 14966972615) (lf 14966972615)) (node (lf 1126030764565946594) (lf 8117306067439661121562) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043618172539877081226) (lf 3375445) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 1135030264486920288) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 130851279847436) (lf 8255152219) (lf 8255152219)) (node (lf 62129722499121) (lf 127554355527716) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1335429) (lf 16980599003) (lf 1933420) (lf 1335429)) (node (lf 1351717) (lf 878287699444989976) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 900812294920142876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181475939) (lf 7305793436785970806798) (lf 7181475939) (lf 7181475939))) (node (node (lf 11610988677) (lf 16712081601) (lf 8707863105269526151228) (lf 11610988677)) (node (lf 1044936280432255142) (lf 1026927928028200990) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118210990497927) (lf 8855247895680004816936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1044962122311188646) (lf 8191147083631627206676) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7822230218758660702340) (lf 3211569) (lf 8707908159957497610334) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 878307492936286266) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898670280) (lf 9150621013826612281444) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104396091627) (lf 96767358402586) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 1144046259834699888) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 114358605185036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16175177961) (lf 8707709969688055742500) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 303109) (lf 14020088509751603462204) (lf 7305793455477668479024) (lf 303109)) (node (lf 125905692598437) (lf 1116999920173121560) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 9371720694350722990108) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 120955809267726) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202703) (lf 3178761) (lf 8781641078763290329156) (lf 14027202703)) (node (lf 130304007577765) (lf 1026927928699289640) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557309112516) (lf 8855473075661373751336) (lf 127557309112516) (lf 127557309112516)) (node (lf 13282196226605860028456) (lf 8560172037099036901396) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10671546503) (lf 3391803) (lf 10671546503) (lf 10671546503)) (node (lf 16174817457) (lf 1135012668542779456) (lf 16174817457) (lf 16174817457)) (node (lf 51132995510293) (lf 8559955859918876213260) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856897071) (lf 8560172040397571784730) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990878240020267148) (lf 3506535) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004373065261210) (lf 7822131139562495524888) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733455517) (lf 6051198666989325418510) (lf 121510733455517) (lf 121510733455517)) (node (lf 1666398940121808978) (lf 8191345250811324891172) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 122887) (lf 139104127525053) (lf 120958090969136) (lf 122887)) (node (lf 11342766243) (lf 109961632899100) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 8412724189696705167388) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 84672327663636) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161191059) (lf 3293455) (lf 8560280150977884684358) (lf 14161191059)) (node (lf 61026184060943) (lf 864785695783780396) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053962173398139018) (lf 8855446056262632734764) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8855486620552901755048) (lf 129752305074196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 32437673615379) (lf 3293509) (lf 32437673615379) (lf 32437673615379)) (node (lf 134702859460757) (lf 1117009268907638868) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (node (lf 140203773255855) (lf 8560280126788628873242) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421577519247) (lf 3457393) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 8412490000317058220056) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 7674539167076483022862) (lf 69825364418591) (lf 69825364418591)) (node (lf 7852564565) (lf 107764756545596) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 548869) (lf 16712016057) (lf 127556637229126) (lf 548869)) (node (lf 6510092313) (lf 3416479) (lf 6510092313) (lf 6510092313)) (node (lf 139100906021021) (lf 9150620972045170425880) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1163278) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 17114800353) (lf 8560181066288524214332) (lf 106507)) (node (lf 7046832169) (lf 878294296917508126) (lf 7046832169) (lf 7046832169)) (node (lf 117111478853765) (lf 6641602578033813061672) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208364209916567371814) (lf 107762072190996) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 99516339626131) (lf 3309861) (lf 127558247841886) (lf 99516339626131)) (node (lf 1450033) (lf 1026927929101942830) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 9150593972437638709312) (lf 14966972559) (lf 14966972559)) (node (lf 59930565189677) (lf 96767358402586) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (node (lf 8120639541) (lf 1080989264223535204) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 8117360102938608271372) (lf 6376087579) (lf 6376087579)) (node (lf 13577312605488242360368) (lf 7231916400593078714404) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1335431) (lf 17114816699) (lf 129757136912476) (lf 1335431)) (node (lf 55528357437477) (lf 878296495538143256) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 8855193845887406506012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 8560172033800502018062) (lf 15772459235) (lf 15772459235))) (node (node (lf 1171471) (lf 1144052860462170304) (lf 8117459212916736180292) (lf 1171471)) (node (lf 26941055082509) (lf 1135014319085289502) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 8265006128515753967656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 7231970434992514236436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1677910035) (lf 3375413) (lf 1677910035) (lf 1677910035)) (node (lf 11879702701) (lf 1026922978950807610) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 5682236762817187397644) (lf 6107619411) (lf 6107619411)) (node (lf 139104396091621) (lf 7305757414586021543962) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51131384569869) (lf 3342687) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 6198808653873847435288) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 129751768203276) (lf 68725987057749) (lf 68725987057749)) (node (lf 16175177905) (lf 8191237164420267802660) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630618117) (lf 139105067180253) (lf 8191237171017337569328) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 878288799225069596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 6862999529118679597084) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 130851414065166) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 114361021612172) (lf 3293449) (lf 8707908145663846449220) (lf 114361021612172)) (node (lf 103915460010125) (lf 1080956277062393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 647179) (lf 8855220876281263800364) (lf 647179) (lf 647179)) (node (lf 132506789404873) (lf 8117459186528457113620) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 117661167542358) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 84671790792716) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826438324271) (lf 8191246166121964421146) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 900812294651707416) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 7305577264003856629774) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056419) (lf 8781650068370359042084) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1543626759) (lf 1720444884832075838) (lf 130853695766576) (lf 1543626759)) (node (lf 11745419427) (lf 963856091493089308) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 9298167905236374257692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134706081079493) (lf 84672327663636) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1220629) (lf 3178773) (lf 8781650087062056714310) (lf 1220629)) (node (lf 11142328850567662002214) (lf 963864887586111532) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 900825490267832366) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 8781641052375011262484) (lf 1925227) (lf 1925227))) (node (node (lf 85232590957988797898440714) (lf 3227975) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098981675520925844) (lf 1080981571400237142) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12617996332616565440534) (lf 8707601870102859120652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372026984762365821102) (lf 8707863086577828479002) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218043535) (lf 3424627) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 9371720692151699734552) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 8707556835206096961550) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712114389) (lf 122058407919676) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 548871) (lf 8389615723) (lf 120960238452816) (lf 548871)) (node (lf 1297089473536049176) (lf 3408255) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115557073053) (lf 6641539521041959993372) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 129751902421006) (lf 6510321745) (lf 6510321745))) (node (node (lf 1171595) (lf 17114603713) (lf 122058407919676) (lf 1171595)) (node (lf 128104984289447) (lf 878304192522305566) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026930679425286276) (lf 7895981175048344272936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 120956211920916) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108525703317) (lf 3457321) (lf 130857453863016) (lf 117108525703317)) (node (lf 35737416622121) (lf 109964250480692) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 1035953272043389028) (lf 184724396580942) (lf 184724396580942)) (node (lf 68727060930605) (lf 114359544709146) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129237069845) (lf 3473751) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 1135032459752079460) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 8117414146134136815628) (lf 14832853203) (lf 14832853203)) (node (lf 132507192107217) (lf 8117360116132747804708) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597579) (lf 2072701) (lf 130856782774366) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 109964250251288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 6862963500321660567580) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 8117459183229922230286) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105864873598986) (lf 1135043461647171776) (lf 8781587035567761784900) (lf 9961593105864873598986)) (node (lf 59926672416781) (lf 878300894658461736) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1035937876733116456) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454243881) (lf 8560136008302017871892) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5838659603) (lf 3522869) (lf 5838659603) (lf 5838659603)) (node (lf 12953460911) (lf 963877535526600768) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 78074720927756) (lf 14698602707) (lf 14698602707)) (node (lf 1080994218402152620) (lf 8560136011600552755226) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 103914386186381) (lf 3375461) (lf 103914386186381) (lf 103914386186381)) (node (lf 67624059232283) (lf 900805697581842456) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 132506789224625) (lf 8781541981979301953572) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 10000375941) (lf 16980549853) (lf 108863462883376) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 878296495806578716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132963) (lf 8781641049076476379150) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1204243) (lf 3244301) (lf 8191291226307494019142) (lf 1204243)) (node (lf 846773498580074636) (lf 1144006673658003496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 132506789388489) (lf 8781541973183208931348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 466969) (lf 3408193) (lf 466969) (lf 466969)) (node (lf 11363716799950966136852) (lf 131954818703472) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134705007206549) (lf 8117261023746805940236) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332567638062) (lf 8560226083593100328986) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504365) (lf 8855193843688383250456) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 8191020979543525720078) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208351879) (lf 17114816735) (lf 8781641067768174051376) (lf 11208351879)) (node (lf 15503515783) (lf 1008892084880957468) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 8855473069064303984668) (lf 811075) (lf 811075)) (node (lf 9003074085041039229124) (lf 8707556838504631844884) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 29139004497941) (lf 3326229) (lf 120960238452816) (lf 29139004497941)) (node (lf 131403519221927) (lf 1026927928967725100) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 9297996781644673400884) (lf 5302181903) (lf 5302181903)) (node (lf 7449960547) (lf 8781695095570539806740) (lf 7449960547) (lf 7449960547))) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973103722518) (lf 1026943873429831776) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 107761535320076) (lf 122060220809414) (lf 122060220809414)) (node (lf 62129856946281) (lf 96768029491236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552459926) (lf 3252619) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714830349899919622172) (lf 8265006119719660945432) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025097375) (lf 6936714440123032567822) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980549813) (lf 108864805060676) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833403) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 6346436651858344083484) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 103363622961166) (lf 15101321425) (lf 15101321425))) (node (node (lf 1206988890263601156) (lf 16980517089) (lf 8191345264005464424508) (lf 1206988890263601156)) (node (lf 128105521225897) (lf 963877533244899358) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027664488512300269574) (lf 9150359772062875484200) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 130851816718356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136348821) (lf 3408175) (lf 8781650099156684619868) (lf 117110136348821)) (node (lf 62125695672361) (lf 1026927929504596020) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 1117019164847833190) (lf 132506252353737) (lf 132506252353737)) (node (lf 13429788193594314407980) (lf 127553684439066) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 4093878293) (lf 3195229) (lf 4093878293) (lf 4093878293)) (node (lf 12416622761) (lf 1117019164512288870) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 107761535320076) (lf 16846151899) (lf 16846151899)) (node (lf 132507192074417) (lf 7231970443788607258660) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050675347548) (lf 7231970450385677025328) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 1026904287253135384) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341883) (lf 8264916049926136627228) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 8781541969884674048014) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 13892837519) (lf 3252619) (lf 129755526299716) (lf 13892837519)) (node (lf 59927477723149) (lf 963877533915988008) (lf 59927477723149) (lf 59927477723149)) (node (lf 114362699792580) (lf 8855446054063609479208) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500738601) (lf 7674728321559367811092) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268893319) (lf 3473719) (lf 10268893319) (lf 10268893319)) (node (lf 12953460909) (lf 1026927930309902400) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 6936642381429482881036) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 7674728324857902694426) (lf 1957999) (lf 1957999))) (node (node (lf 121506572181645) (lf 3359079) (lf 121506572181645) (lf 121506572181645)) (node (lf 105016045559963) (lf 8855139800492854706200) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 8707908114877520871436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 958563) (lf 122056797306916) (lf 958563) (lf 958563)))) (node (node (node (lf 13221666949) (lf 16980353213) (lf 8707755012281399296048) (lf 13221666949)) (node (lf 2751782919) (lf 837755301926486044) (lf 2751782919) (lf 2751782919)) (node (lf 4362575929) (lf 8265006121918684200988) (lf 4362575929) (lf 4362575929)) (node (lf 130307497681061) (lf 8707908115977032499214) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570256915) (lf 3162383) (lf 127556637229126) (lf 5570256915)) (node (lf 1062952877763625100) (lf 810742500255236140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925315) (lf 8855301941074556616748) (lf 1925315) (lf 1925315)) (node (lf 132506789159081) (lf 8781587009179482718228) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12349284502) (lf 3178821) (lf 12349284502) (lf 12349284502)) (node (lf 101716973625493) (lf 1008922877850550356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 90169349013516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773485287) (lf 127553684439066) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 17044242358287) (lf 3309935) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 900814493674995736) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 6051225688587089690638) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131061) (lf 122057602613296) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 891803995751956615) (lf 140204578824415) (lf 8781713125362212110384) (lf 891803995751956615)) (node (lf 3288670247) (lf 1080949681804935196) (lf 3288670247) (lf 3288670247)) (node (lf 1859779) (lf 6346436652957855711262) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 6936714443421567451156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83417800140907063963435012) (lf 3326235) (lf 130855843250256) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 1116999921515298860) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 9298023806540972556346) (lf 14027448519) (lf 14027448519)) (node (lf 15906726115) (lf 6936714446720102334490) (lf 15906726115) (lf 15906726115))) (node (node (lf 6862900449933387776138) (lf 3244369) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 1080987063388209219) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 120955675049996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 62129856913457) (lf 114360215797796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4362330141) (lf 3449251) (lf 4362330141) (lf 4362330141)) (node (lf 106115557187757) (lf 8265096191712208519192) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612319) (lf 8191093037137563779086) (lf 140202699612319) (lf 140202699612319)) (node (lf 9298276040562678857908) (lf 122058944790596) (lf 9298276040562678857908) (lf 9298276040562678857908)))))) (node (node (node (node (node (lf 90117) (lf 1693419988130267192) (lf 1622086) (lf 90117)) (node (lf 4362313753) (lf 3219847) (lf 4362313753) (lf 4362313753)) (node (lf 139100906021045) (lf 8855464059666025971736) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 107761669537806) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 145138219417606) (lf 17114833121) (lf 8781532987974186729532) (lf 145138219417606)) (node (lf 57728185999397) (lf 1135014318951071772) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459221259480481796) (lf 8855301933377975222302) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273252903) (lf 8707601874500905631764) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83418980840616371656237060) (lf 3522851) (lf 127558113624156) (lf 83418980840616371656237060)) (node (lf 1071961176731410574) (lf 109964250431534) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714439) (lf 1144024269400817728) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 8191093043734633545754) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 1144037463741677664) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 6936768482219049484300) (lf 6241869851) (lf 6241869851)) (node (lf 62129454063665) (lf 129753378816036) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597573) (lf 16980598971) (lf 1949806) (lf 1597573)) (node (lf 55528088969251) (lf 711652313336627224) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401697948) (lf 7822176177757792567324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6778806307) (lf 107761669537806) (lf 6778806307) (lf 6778806307))) (node (node (lf 11611119757) (lf 16711950529) (lf 8781695117560772362300) (lf 11611119757)) (node (lf 1044936280432255140) (lf 1080950781316562974) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 127007083520135) (lf 900822191330246696) (lf 127007083520135) (lf 127007083520135)) (node (lf 1071984270166769830) (lf 8560081965106489327636) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7822230220957683957892) (lf 3244337) (lf 8781695136252470034526) (lf 7822230220957683957892)) (node (lf 11216124835161333678124) (lf 109964250529850) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167571) (lf 9150666049822886068324) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 8117360110635189665818) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537050976269) (lf 3162463) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 1135043458626453624) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 120955675049996) (lf 1810525) (lf 1810525)) (node (lf 132507057856721) (lf 8781496945983028166692) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 565253) (lf 16980599021) (lf 7674728336952530599984) (lf 565253)) (node (lf 125906229469349) (lf 1134990678310223896) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 7084333436405832597532) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 122055320911886) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14027202701) (lf 3211529) (lf 8560289157077627813956) (lf 14027202701)) (node (lf 103915728511117) (lf 1035935127954047016) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 9150620980841263448104) (lf 647235) (lf 647235)) (node (lf 132506789404901) (lf 8707745989688981749780) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429708439) (lf 3440955) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 1135014321366990912) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327135043605) (lf 8707529812508821061644) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574799) (lf 8707745992987516633114) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 990895282651873428) (lf 3539303) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 137451571470490) (lf 8264852997332330070040) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053766813) (lf 81373390077966) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056437) (lf 8707854084876131860516) (lf 2056437) (lf 2056437)))) (node (node (node (lf 188423) (lf 9335178535360133824700) (lf 122057602613296) (lf 188423)) (node (lf 11745435815) (lf 109964250284060) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 8486511165991677591580) (lf 12953559225) (lf 12953559225)) (node (lf 134705812644037) (lf 7231817312605183361044) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403111059) (lf 3326223) (lf 8781641079862801956934) (lf 10403111059)) (node (lf 61026049777679) (lf 878307491996762156) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 9150666019036560490540) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 130851816718356) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (node (lf 134702322458773) (lf 1135023667417153620) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470535) (lf 8117306059743079727116) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017742) (lf 8707854079378573721626) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014032031887) (lf 3482023) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 8855211858086892765208) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 84671925010446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 7852433461) (lf 108864268189756) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 90119) (lf 136905574121656) (lf 129755660517446) (lf 90119)) (node (lf 1297071879068287000) (lf 3539325) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115557138605) (lf 9150666008041444212760) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 120955809267726) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 122891) (lf 17114800321) (lf 8781541995173441486908) (lf 122891)) (node (lf 89464347826477860678582308) (lf 774706006654812190) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907571875973) (lf 7084324435803647606824) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208337187768711561254) (lf 108861583835156) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 117108525670547) (lf 3375401) (lf 129757271130206) (lf 117108525670547)) (node (lf 26941189365801) (lf 1135014320159031342) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 9371954901322555981888) (lf 16040714383) (lf 16040714383)) (node (lf 68726792478765) (lf 103364428267546) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6241361947) (lf 3359063) (lf 6241361947) (lf 6241361947)) (node (lf 4362543145) (lf 1080989267981631588) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 8560081960708442816524) (lf 6107586587) (lf 6107586587)) (node (lf 13577312604388730732592) (lf 7305703376888051138596) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1597575) (lf 16846250171) (lf 130856648556636) (lf 1597575)) (node (lf 55528894308389) (lf 878300893584719896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 9150341751067296202780) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8707745986390446866446) (lf 15369789603) (lf 15369789603))) (node (node (lf 9961448981879698046982) (lf 1144052860462039232) (lf 8191246189211708604484) (lf 9961448981879698046982)) (node (lf 59926672416805) (lf 1144001176099864606) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 8855301938875533361192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 7305757411287486660628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2080579607) (lf 3391797) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 1116999922454822970) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 103364428267546) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86322065875085) (lf 3440993) (lf 86322065875085) (lf 86322065875085)) (node (lf 9150449853405299277976) (lf 6346382606463792283672) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 130851279847436) (lf 53332555767837) (lf 53332555767837)) (node (lf 132507057660081) (lf 8707745998485074772004) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483200005) (lf 139105067180221) (lf 8560172052492199690288) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 756690508633669660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 7084360458003596869660) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 8191345238716696985614) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 114361021612172) (lf 3326217) (lf 8781695121958818873412) (lf 114361021612172)) (node (lf 130304812884133) (lf 1080971124227833896) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 6862999537914772619308) (lf 876635) (lf 876635)) (node (lf 132506789404841) (lf 8191246162823429537812) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 204823) (lf 3309885) (lf 204823) (lf 204823)) (node (lf 33538661720085) (lf 123158725681248) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 6936669403027247153164) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438291503) (lf 8560181047596826542106) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080595991) (lf 3195245) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 8264898033328603856920) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 7674512145478718750734) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056403) (lf 8781695104366632828964) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2617368583) (lf 1720444884831944766) (lf 8191345257408394657840) (lf 2617368583)) (node (lf 15503515811) (lf 963877533110681628) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 9371954881531346681884) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 8117261028144852451348) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 15944596496403) (lf 3195157) (lf 8707908146763358076998) (lf 15944596496403)) (node (lf 91277957943850287122137102) (lf 1008900883859898412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 1080973873409556526) (lf 5436465167) (lf 5436465167)) (node (lf 7449976939) (lf 8560289130689348747284) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421711769747) (lf 3293511) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296204436) (lf 1135024766928781398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631495) (lf 8781388846397831544844) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762097385646) (lf 8707908122574102265882) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365592719) (lf 3473779) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 7822203197156533583896) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 8781343811501069385742) (lf 123710025195679) (lf 123710025195679)) (node (lf 16712114357) (lf 127555966140476) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 286739) (lf 8389615707) (lf 122059750096976) (lf 286739)) (node (lf 1297089473536032792) (lf 3441023) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139101174472877) (lf 7084261378811794538524) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 130851414065166) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1269899) (lf 16980582641) (lf 127555966140476) (lf 1269899)) (node (lf 101716705222821) (lf 864777999202385950) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 8264916056523206393896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 122055723565076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190661) (lf 3506473) (lf 130857722298476) (lf 99516071190661)) (node (lf 62125695688745) (lf 954870335466537012) (lf 62125695688745) (lf 62125695688745)) (node (lf 184725470322766) (lf 1080989268317175908) (lf 184725470322766) (lf 184725470322766)) (node (lf 68726792429613) (lf 1261594) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537051025421) (lf 3490135) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 1135032463510175844) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 8191201122429109239820) (lf 16846135515) (lf 16846135515)) (node (lf 132507192107185) (lf 8191147092427720228900) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335443) (lf 68727732019293) (lf 129757942218856) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 954870333587488792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 7084324429206577840156) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 8191246159524894654478) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671480967) (lf 3162371) (lf 120959433146436) (lf 10671480967)) (node (lf 33538124849165) (lf 864783496760524840) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 1080973873006903336) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500754985) (lf 8707709960891962720276) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 16174686383) (lf 1008911878976176192) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 8781289767206029213708) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399415980) (lf 8707709964190497603610) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 121506572230797) (lf 3391845) (lf 121506572230797) (lf 121506572230797)) (node (lf 67624193450011) (lf 7822122132363240767512) (lf 67624193450011) (lf 67624193450011)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16174948529) (lf 114360215797796) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 11074117765) (lf 16980549821) (lf 8117459201921619902512) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 783712106397941788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 7084387479601361141788) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425541) (lf 8560289127390813863950) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1812111379) (lf 3260685) (lf 8781587036667273412678) (lf 1812111379)) (node (lf 1062952877965025444) (lf 1144021519011135528) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925327) (lf 7084387488397454164012) (lf 1925327) (lf 1925327)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101165338640532) (lf 3440961) (lf 101165338640532) (lf 101165338640532)) (node (lf 11363716797751741415444) (lf 136352865214584) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704470204565) (lf 8559982881516640485388) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192090855) (lf 8781587012478017601562) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2080563215) (lf 3342701) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504349) (lf 6420241640352802766872) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 8559955861018387841038) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 13355835527) (lf 17114718431) (lf 8560289146082511536176) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1008913529384468508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9150620974244193681436) (lf 1614019) (lf 1614019)) (node (lf 9003074085041039229092) (lf 8781343814799604269076) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46731190542357) (lf 3162395) (lf 122059750096976) (lf 46731190542357)) (node (lf 105015240155279) (lf 1080958477897957420) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 900825490670485556) (lf 7449862223) (lf 7449862223)) (node (lf 8255299691) (lf 8781713109969049321492) (lf 8255299691) (lf 8255299691))) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1035951072684589152) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 108861046964236) (lf 122060220809366) (lf 122060220809366)) (node (lf 62129856946257) (lf 103365099356196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459918) (lf 3375481) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95509714816837451367415836) (lf 8855301930079440338968) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862815) (lf 7231862345302922264590) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443547861) (lf 114362363281476) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1106053) (lf 8255266875) (lf 1802332) (lf 1106053)) (node (lf 15235063971) (lf 85771235647516) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 6420223628153316507676) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101305041) (lf 8117414147233648443406) (lf 15101305041) (lf 15101305041))) (node (node (lf 1206988891270258698) (lf 16980517057) (lf 8560280145480326545468) (lf 1206988891270258698)) (node (lf 828759099802173604) (lf 1008893187278503966) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12027736546106338197510) (lf 900815594260381736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 7231916391796985692180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6641530511650192507012) (lf 3440943) (lf 8707908158857985982556) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 1080971125033140276) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 1117024662405972080) (lf 15101206729) (lf 15101206729)) (node (lf 13429788191944845590572) (lf 129752707727386) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6241361941) (lf 3244381) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 1135033563021803622) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 8560172032700990390284) (lf 14967070875) (lf 14967070875)) (node (lf 16175194321) (lf 7305757420083579682852) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1089541) (lf 14020088513050675347516) (lf 103365904662576) (lf 1089541)) (node (lf 99517413499043) (lf 1026927927625547800) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228243487) (lf 8412490002516081475612) (lf 4228243487) (lf 4228243487)) (node (lf 55531981545509) (lf 114358739402766) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 130855037943876) (lf 7600842271574514024582)) (node (lf 11068532865974057410596) (lf 1008898684836642856) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1044949476249747652) (lf 8486529186987256873000) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642281) (lf 107762072190996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429659287) (lf 3506487) (lf 14429659287) (lf 14429659287)) (node (lf 16174686381) (lf 1080969473014235200) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 7231790286609372577804) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826572574827) (lf 107762474844186) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 121508719730837) (lf 3408231) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393243) (lf 9150287705672744402968) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 8781695091172493295628) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007715) (lf 127554355527716) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221798021) (lf 139104664527069) (lf 114361021104176) (lf 13221798021)) (node (lf 6912548903) (lf 878304192388087836) (lf 6912548903) (lf 6912548903)) (node (lf 4362575921) (lf 8855301932278463594524) (lf 4362575921) (lf 4362575921)) (node (lf 125909316706469) (lf 8781695092272004923406) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10109185061857406386195) (lf 3211535) (lf 129755660517446) (lf 10109185061857406386195)) (node (lf 8707709976289488437388) (lf 878300894926897196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925339) (lf 9298023798844391161900) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 120956211920916) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12349284500) (lf 3195205) (lf 12349284500) (lf 12349284500)) (node (lf 134702591025301) (lf 1026937272601968724) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 6493992581253686394892) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 131407411994799) (lf 129752707727386) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52228882915343) (lf 3375473) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 7822194189957278826520) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 84671925010446) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389566565) (lf 127555160834096) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1188972293469028356) (lf 140203773386943) (lf 7305793462074738245692) (lf 1188972293469028356)) (node (lf 7046766631) (lf 1080971123422527516) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 7231862348601457147924) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 8781650092559614853200) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 1135001673426501676) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 1026930679088971840) (lf 14966989007) (lf 14966989007)) (node (lf 16846266603) (lf 7231862351899992031258) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043492070650799079562) (lf 3260753) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 1080987068958376032) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (node (lf 62129856716849) (lf 1343524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509813789) (lf 3473785) (lf 6509813789) (lf 6509813789)) (node (lf 106115557187741) (lf 8855392002071987912728) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 8560027918612425900046) (lf 140202699579551) (lf 140202699579551)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 155653) (lf 16712114409) (lf 120959567364166) (lf 155653)) (node (lf 6509797401) (lf 3375485) (lf 6509797401) (lf 6509797401)) (node (lf 103916399599773) (lf 9150611964845915668504) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918370892693662) (lf 108861181181966) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 145138219417604) (lf 17114833089) (lf 108864268189756) (lf 145138219417604)) (node (lf 7046766629) (lf 1144000076588236828) (lf 7046766629) (lf 7046766629)) (node (lf 11953940565910645915652) (lf 1080973872335814686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 8781388850795878055956) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516071190675) (lf 3195173) (lf 129757136912476) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 954870335063883822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 8412724209487914467392) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930667) (lf 8707601877799440515098) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946378261) (lf 3424597) (lf 1946378261) (lf 1946378261)) (node (lf 3825639465) (lf 1035953267949748324) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 7231916387398939181068) (lf 6376087635) (lf 6376087635)) (node (lf 13577312605488510992464) (lf 130852890460196) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1138823) (lf 17114816747) (lf 122060555403356) (lf 1138823)) (node (lf 55528357404707) (lf 756688309610414104) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401632412) (lf 8412471988117571960860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913024035) (lf 8117450176030667472910) (lf 6913024035) (lf 6913024035))) (node (node (lf 95118293049477) (lf 16175079617) (lf 8781713131959281877052) (lf 95118293049477)) (node (lf 1417261) (lf 1080971123556745246) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 8855274917277769089064) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071983720075411622) (lf 8707655917696434176020) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 8781713150650979549278) (lf 7822230220957885309060)) (node (lf 11216124835161333678120) (lf 954870335869190202) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (node (lf 130307900350637) (lf 8781442897289941483546) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 51129237020685) (lf 3211615) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 1144052856904466556) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 122055186694156) (lf 68725718605909) (lf 68725718605909)) (node (lf 132507057856689) (lf 107763145932836) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1409392645) (lf 16980599005) (lf 107763951239216) (lf 1409392645)) (node (lf 125906229502117) (lf 1135014318682636312) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 127552879132686) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11812323468) (lf 3227913) (lf 8707863109667572662340) (lf 11812323468)) (node (lf 130304812916909) (lf 1080956277062172683) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 9150666016837537234984) (lf 745551) (lf 745551)) (node (lf 136904835916005) (lf 8781532965983954173972) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642887) (lf 3522875) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 1144021520621748288) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 8781316788803793485836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826572574767) (lf 8781532969282489057306) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990895282651873420) (lf 3309929) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 137451705688218) (lf 8855148807692109463576) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218709) (lf 6936642382528994508814) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007267) (lf 8781641061171104284708) (lf 2007267) (lf 2007267)))) (node (node (node (lf 319495) (lf 2089087) (lf 127555160834096) (lf 319495)) (node (lf 11342766215) (lf 954848892238331932) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 8855446047466539712540) (lf 12953559217) (lf 12953559217)) (node (lf 134705812644005) (lf 7305604288900155785236) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161240211) (lf 3358995) (lf 8560289158177139441734) (lf 14161240211)) (node (lf 61027123585039) (lf 109964250415148) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465223) (lf 9372026947921477763116) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052579047833768) (lf 8560280123490093989908) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 85232590831888008332066826) (lf 3162439) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846777897163456660) (lf 1008923977362178134) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232641372183) (lf 8191093036038052151308) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762366017710) (lf 8781641055673546145818) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606218076303) (lf 3359091) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 9150359763266782461976) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 8191048001141289992206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980582645) (lf 1540156) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 155655) (lf 2056315) (lf 130855172161606) (lf 155655)) (node (lf 1297089471254331416) (lf 3359103) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115557138589) (lf 6198817663272125448220) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338141) (lf 122055320911886) (lf 6510338141) (lf 6510338141))) (node (node (lf 221195) (lf 17114734817) (lf 114361826410556) (lf 221195)) (node (lf 97318121824421) (lf 878300893987373086) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 900814494748737576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407277777123) (lf 114359142055956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136283283) (lf 3408169) (lf 130856782774366) (lf 117110136283283)) (node (lf 35737416622125) (lf 878304193998700596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1008922878186094676) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 107762474844186) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944730714125) (lf 3408215) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543129) (lf 1117018061242564708) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 7231970430594467725324) (lf 8255135771) (lf 8255135771)) (node (lf 132507192107241) (lf 7674638258362913259556) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1204363) (lf 16846119099) (lf 127558247841886) (lf 1204363)) (node (lf 55528894341157) (lf 878304192119652376) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 6420241642551826022428) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 8781532962685419290638) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961593097067773902854) (lf 1144052859925168320) (lf 8560181070686570725444) (lf 9961593097067773902854)) (node (lf 33538393350157) (lf 1144021518340046878) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 1008916278968844328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 103364025614356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1677910023) (lf 3424565) (lf 1677910023) (lf 1677910023)) (node (lf 106114751783081) (lf 1135014320964337722) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 6936615359831718608908) (lf 14698586323) (lf 14698586323)) (node (lf 139104127590573) (lf 8117414153830718210074) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 103914386186389) (lf 3490145) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 6641530511643681980440) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 8191345237617185357836) (lf 68725987057693) (lf 68725987057693)) (node (lf 16175145169) (lf 108862657576996) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4630683653) (lf 139105067049149) (lf 8707746005082144538672) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 878294296783290396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 8264952078723155656732) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 8560280120191559106574) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13960085646) (lf 3178765) (lf 8781713136357328388164) (lf 13960085646)) (node (lf 130303739076749) (lf 1116999921246863400) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328519692063621130) (lf 7084360466799689891884) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835915977) (lf 8560181044298291658772) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 204821) (lf 3350935) (lf 204821) (lf 204821)) (node (lf 64325524299797) (lf 125357748936804) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 7231817308207136849932) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361578709332567834702) (lf 114359544709146) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080595983) (lf 3244397) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026781) (lf 8412471985918548705304) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 81373390077966) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1859795) (lf 8781713118765142343716) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4764852231) (lf 14093884496544365527102) (lf 8560280138883256778800) (lf 4764852231)) (node (lf 11745419399) (lf 1008892084880637963) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 8855464061865049227292) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 8191048004439824875540) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 29138736029715) (lf 3227925) (lf 8781695123058330501190) (lf 29138736029715)) (node (lf 11142328850567594819598) (lf 1008913530458210348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989319) (lf 8855446057362144362542) (lf 6375989319) (lf 6375989319)) (node (lf 7315742819) (lf 8707863083279293595668) (lf 7315742819) (lf 7315742819))) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675319459988) (lf 1144031966183538774) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 96766418878476) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372022478413690945710) (lf 8781695098869074690074) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 855771350710796430) (lf 3506547) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570810909) (lf 8855247886883911794712) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 90169483231246) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549861) (lf 129754989428796) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 548883) (lf 8389615675) (lf 127557308317776) (lf 548883)) (node (lf 1335331) (lf 3473791) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 8264852999531353325596) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212113) (lf 96766553096206) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 16980582625) (lf 129754989428796) (lf 1155085)) (node (lf 128104984289445) (lf 109964250300446) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276495052932) (lf 8412490009113151242280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235077) (lf 3440941) (lf 8560289170271767347292) (lf 117108257235077)) (node (lf 62126769446959) (lf 1008913530995081268) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756686) (lf 1117018065336205412) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429788193594314408036) (lf 120956614574106) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129237069837) (lf 3539287) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 1144039659006836836) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 8560136003903971360780) (lf 14832853147) (lf 14832853147)) (node (lf 16175194345) (lf 8707655926492527198244) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597587) (lf 68727329366109) (lf 130857453863016) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1008889888743620632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 900814493943431196) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 8560181040999756775438) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3195139) (lf 122058944790596) (lf 11745222791)) (node (lf 59927477723173) (lf 109964250382376) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 1117002670025932840) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 8781496937186935144468) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893331) (lf 3408183) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 1008913531800387648) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (node (lf 1135037413930598572) (lf 8781496940485470027802) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121508719730843) (lf 3424613) (lf 121508719730843) (lf 121508719730843)) (node (lf 1414197357364871227) (lf 8264843990133075312664) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839492374438441861148) (lf 8707863078881247084556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8892402629997261095088) (lf 8781587017975575740452) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13221601413) (lf 16980484317) (lf 8191246178216592326704) (lf 13221601413)) (node (lf 2751782947) (lf 878297595318222876) (lf 2751782947) (lf 2751782947)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 8707863079980758712334) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5570207763) (lf 3293453) (lf 120959567364166) (lf 5570207763)) (node (lf 1062946280693858444) (lf 783720902490964012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695883) (lf 8855274919476792344620) (lf 1695883) (lf 1695883)) (node (lf 136904835899561) (lf 8117504222524730900500) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268885140) (lf 3522881) (lf 10268885140) (lf 10268885140)) (node (lf 103916265447589) (lf 138551888470140) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 8707556834106585333772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192058031) (lf 120956614574106) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 4228112399) (lf 3162479) (lf 4228112399) (lf 4228112399)) (node (lf 68723570860085) (lf 6641602569237720039448) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 8707529813608332689422) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8121131109) (lf 1441840) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13355901063) (lf 17114718399) (lf 8707908134668730171440) (lf 13355901063)) (node (lf 1384489) (lf 1026906486276390940) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 8707908163813707907236) (lf 90169885884436) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 46732801155093) (lf 3195163) (lf 127557308317776) (lf 46732801155093)) (node (lf 131404458762415) (lf 1080971124496269356) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 9298023803242437673012) (lf 6375989263) (lf 6375989263)) (node (lf 13355992209000642732130) (lf 90170288537626) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 1080987063388209163) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 114358605185036) (lf 118211594469526) (lf 118211594469526)) (node (lf 62129856946225) (lf 107763145932836) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552427150) (lf 3408249) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 95509714830349899516968988) (lf 1080973871933161496) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699612375) (lf 90169483231246) (lf 140202699612375) (lf 140202699612375)) (node (lf 16443547829) (lf 1605700) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138821) (lf 17114833147) (lf 1818718) (lf 1138821)) (node (lf 15235080355) (lf 94567328669740) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 6641584557038233780252) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095056) (lf 8560136005003482988558) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9887652997285959254020) (lf 16980385985) (lf 8707854098070271393852) (lf 9887652997285959254020)) (node (lf 8560118009301034123428) (lf 1008913529518686238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736550504384708614) (lf 8264925063722461151272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071984270166999238) (lf 96766955749396) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7822122132367603810436) (lf 3457327) (lf 8781695135152958406748) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 1116999922052169780) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948553) (lf 9298240000213807661152) (lf 16174948553) (lf 16174948553)) (node (lf 13429788193594314358828) (lf 130852219371546) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 4093878285) (lf 3277149) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 1117024662070427760) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 8781532961585907662860) (lf 14698569883) (lf 14698569883)) (node (lf 16175194289) (lf 103365099356196) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 106501) (lf 14020088513050675216444) (lf 8707709976285125509168) (lf 106501)) (node (lf 125906229436579) (lf 1080947482781679640) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 8855211860285916020764) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971973) (lf 8191291195521168441358) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11879440525) (lf 3547567) (lf 8560280149878373056580) (lf 11879440525)) (node (lf 103915728511141) (lf 1008913530189774888) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839325892) (lf 8855464068462118993960) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282160193960349040680) (lf 8117450179329202356244) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671546515) (lf 3522871) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 1080969471201927232) (lf 12953460905) (lf 12953460905)) (node (lf 46734814781461) (lf 81373255860236) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856929839) (lf 8117450182627737239578) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 121508719730829) (lf 3424615) (lf 121508719730829) (lf 121508719730829)) (node (lf 104466222637210) (lf 6346391613663047041048) (lf 104466222637210) (lf 104466222637210)) (node (lf 123709890977949) (lf 8781713105571002810380) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007699) (lf 129753378816036) (lf 1007699) (lf 1007699)))) (node (node (node (lf 882795696851353733) (lf 139104664527037) (lf 8560226095687728234544) (lf 882795696851353733)) (node (lf 6912532515) (lf 864776899690758172) (lf 6912532515) (lf 6912532515)) (node (lf 11806208975238779568176) (lf 9298023790048298139676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134706081112293) (lf 8781713106670514438158) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10134659219) (lf 3244303) (lf 130855172161606) (lf 10134659219)) (node (lf 1433647) (lf 837764098019508268) (lf 1433647) (lf 1433647)) (node (lf 1794187) (lf 1008916279237279788) (lf 1794187) (lf 1794187)) (node (lf 9150666052579048063176) (lf 122055723565076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 1026937276360065108) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 6936714439023520940044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773485231) (lf 130852219371546) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882882575) (lf 3408241) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221977645) (lf 7895981166252251250712) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 6936669404126758780942) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389566549) (lf 129754184122416) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 145137145528324) (lf 1148555359906676926) (lf 107764756545596) (lf 145137145528324)) (node (lf 3288670245) (lf 1116978478823964700) (lf 3288670245) (lf 3288670245)) (node (lf 55531042021381) (lf 8855193846986918133790) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237074) (lf 3211553) (lf 8707908152260916215888) (lf 83418980840616371656237074)) (node (lf 855780697969049742) (lf 1135014320024813612) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040730831) (lf 1080973874617516096) (lf 16040730831) (lf 16040730831)) (node (lf 16040943843) (lf 7305649328194964455450) (lf 16040943843) (lf 16040943843))) (node (node (lf 8043618172539944263818) (lf 3293521) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1368215) (lf 1117015865977405536) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 127552744914956) (lf 6376104027) (lf 6376104027)) (node (lf 62129722695761) (lf 120957285662756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4362330137) (lf 3506553) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472891) (lf 9298113859841822457880) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194702) (lf 8707601871202370748430) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 206716307144808) (lf 129755526299716) (lf 206716307144808) (lf 206716307144808)))))) (node (node (node (node (node (lf 286725) (lf 136905641238713) (lf 122059079008326) (lf 286725)) (node (lf 6510092317) (lf 3391869) (lf 6510092317) (lf 6510092317)) (node (lf 139100906021037) (lf 8855473066865280729112) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 114358739402766) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1138699) (lf 17114800369) (lf 8117459208518689669180) (lf 1138699)) (node (lf 3825606697) (lf 1144021518205829148) (lf 3825606697) (lf 3825606697)) (node (lf 125908377215173) (lf 8855446048566051340318) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 103364025614356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108257235091) (lf 3227941) (lf 130856648556636) (lf 117108257235091)) (node (lf 1071961176664227982) (lf 1026916381881040942) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 8855446067257749012544) (lf 16040845519) (lf 16040845519)) (node (lf 68726792478821) (lf 8781388854094412939290) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1946378253) (lf 3473749) (lf 1946378253) (lf 1946378253)) (node (lf 3825639449) (lf 1035953271707844708) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 96766418878476) (lf 8255168603) (lf 8255168603)) (node (lf 13577312605488510992432) (lf 6936768495413189017636) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1204359) (lf 17114816731) (lf 127558113624156) (lf 1204359)) (node (lf 29140078370853) (lf 774702708119928856) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 8486258964412544385052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 8191237152325639897102) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907278172292) (lf 1144052860462170336) (lf 108864805060676) (lf 774704907278172292)) (node (lf 33538393350181) (lf 1134993976845107230) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489772093634) (lf 900825489865179176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 8781442893991406600212) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3326257) (lf 8781713156148537688168) (lf 1237015)) (node (lf 11216124835161333661736) (lf 1008913531397734458) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5704933395) (lf 5460875833932270125068) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639725) (lf 7231970438291049119770) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51131384569877) (lf 3318163) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 127552744914956) (lf 51133398294557) (lf 51133398294557)) (node (lf 16175177937) (lf 8117450188125295378468) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2483134469) (lf 16980598973) (lf 8117450194722365145136) (lf 2483134469)) (node (lf 125906229436549) (lf 711654512359882780) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 8855220867485170778140) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 129751902421006) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13959807116) (lf 3260681) (lf 8781650085962545086532) (lf 13959807116)) (node (lf 130304007577741) (lf 1080956278874701864) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 9298239969427482083368) (lf 876623) (lf 876623)) (node (lf 128108608659657) (lf 108861583835156) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7895918115861830975622) (lf 3178813) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 116561655914580) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785989) (lf 6051225687487578062860) (lf 121510330785989) (lf 121510330785989)) (node (lf 61030076833839) (lf 108861986488346) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 990895282651824268) (lf 3441003) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548349) (lf 6346436649659320827928) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 7231790287708884205582) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007251) (lf 8707863092075386617892) (lf 2007251) (lf 2007251)))) (node (node (node (lf 581639) (lf 1720444884832075870) (lf 129754184122416) (lf 581639)) (node (lf 15503532199) (lf 954870333855924252) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 9150593952646429409308) (lf 12953526449) (lf 12953526449)) (node (lf 128108474179749) (lf 7674539170375017906196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 945840594210685075) (lf 3391763) (lf 8707863110767084290118) (lf 945840594210685075)) (node (lf 11142112670088899641358) (lf 954870334929666092) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 900818893197967406) (lf 6376005711) (lf 6376005711)) (node (lf 9150666052578913616040) (lf 8707854076080038838292) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 85232590957989897477251082) (lf 3211591) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098981675520925860) (lf 1026938375871692886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1540282755446358038) (lf 8560027917512914272268) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8855513644349823500462) (lf 8560289133987883630618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365592731) (lf 3391859) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 9297933715856727310360) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 8559982882616152113166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712114405) (lf 120958896275516) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 286727) (lf 8523849851) (lf 1704016) (lf 286727)) (node (lf 1297089473536049180) (lf 3383707) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139101174472885) (lf 6346391615862070296604) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 127552879132686) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155211) (lf 17114734785) (lf 120958896275516) (lf 1155211)) (node (lf 128104447402149) (lf 837756401438113822) (lf 128104447402149) (lf 128104447402149)) (node (lf 954873085387358340) (lf 7822194198753371848744) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643271) (lf 1212436) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 99516339658901) (lf 3424553) (lf 129757942218856) (lf 99516339658901)) (node (lf 62125695688749) (lf 878307492533633076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 1080987069293920352) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722662957) (lf 108861986488346) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 33537051025429) (lf 3424599) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705081) (lf 1117018065000661092) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 103363488743436) (lf 14967087323) (lf 14967087323)) (node (lf 16175194349) (lf 96768029491236) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1335435) (lf 9372081034554964132026) (lf 129757271130206) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 864774700667502616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 6641602571436743295004) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 108861181181966) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105863866925062) (lf 1144050660901912768) (lf 8781541999571487998020) (lf 9961593105863866925062)) (node (lf 59927477755949) (lf 878296496611885096) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455614661) (lf 1026930677478359080) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 8117414150532183326740) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5838675991) (lf 3473717) (lf 5838675991) (lf 5838675991)) (node (lf 11879702697) (lf 109964250579008) (lf 11879702697) (lf 11879702697)) (node (lf 14295916691) (lf 7231763265011608305676) (lf 14295916691) (lf 14295916691)) (node (lf 1135039063399416036) (lf 8191201130125690634266) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 121506572230805) (lf 3514795) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638710399003) (lf 7084252369413516525592) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718556701) (lf 8560280119092047478796) (lf 68725718556701) (lf 68725718556701)) (node (lf 16175145137) (lf 8707755005684329529380) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 8781532981377116962864) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 774704907143184412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 8855247889082935050268) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304034852) (lf 8707854072781503954958) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13960085644) (lf 3195149) (lf 114362497499206) (lf 13960085644)) (node (lf 130304812884109) (lf 1135014319756378152) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695939) (lf 8855247897879028072492) (lf 1695939) (lf 1695939)) (node (lf 136904835915945) (lf 8707754996888236507156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825410069) (lf 3375425) (lf 3825410069) (lf 3825410069)) (node (lf 11363716799950966136868) (lf 126457260564582) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510330671253) (lf 84671790792716) (lf 121510330671253) (lf 121510330671253)) (node (lf 110620845065368920025317422) (lf 8117504225823265783834) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228112411) (lf 3260781) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311931) (lf 8486258962213521129496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 8117234003248553295886) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 137455329886418) (lf 103365904662576) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 10134610055) (lf 17114816751) (lf 8707854091473201627184) (lf 10134610055)) (node (lf 15503581351) (lf 1008892087766876188) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 9150611967044938924060) (lf 680003) (lf 680003)) (node (lf 134705543946405) (lf 8559982885914686996500) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46730922074131) (lf 3277077) (lf 8781713137456840015942) (lf 46730922074131)) (node (lf 97318524477583) (lf 1026915282369413164) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 7084387492795500675124) (lf 7449731143) (lf 7449731143)) (node (lf 8255283307) (lf 8707908119275567382548) (lf 8255283307) (lf 8255283307))) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 466967) (lf 1026943869671735392) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 103363488743436) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974385) (lf 8781713113267584204826) (lf 1974385) (lf 1974385))) (node (node (lf 999886538786652302) (lf 3539315) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570745373) (lf 7822284261949826400280) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 6493992582353198022670) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549845) (lf 130854501072956) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 548899) (lf 8523833435) (lf 129756331606096) (lf 548899)) (node (lf 1306097770557636643) (lf 3506559) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 103915996946589) (lf 9150296715071022415900) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321437) (lf 8191147080333092323342) (lf 15101321437) (lf 15101321437))) (node (node (lf 1206980094170578948) (lf 16980582593) (lf 130854501072956) (lf 1206980094170578948)) (node (lf 128105521160357) (lf 954870333990141982) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 129752305074196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136316053) (lf 3359023) (lf 8707863122861712195676) (lf 117110136316053)) (node (lf 35737416605737) (lf 1026919680415924276) (lf 35737416605737) (lf 35737416605737)) (node (lf 184725470445649) (lf 1080990367828803686) (lf 184725470445649) (lf 184725470445649)) (node (lf 13429734148749317144620) (lf 122056126218266) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1946329101) (lf 3178845) (lf 1946329101) (lf 1946329101)) (node (lf 12953526453) (lf 1080990367493259366) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 8781496932788888633356) (lf 14967070931) (lf 14967070931)) (node (lf 132507192074449) (lf 8781442902787499622436) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597603) (lf 68726792364093) (lf 130857722298476) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1008913529116033048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 7895981168451274506268) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 8707754993589701623822) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11745353871) (lf 3227907) (lf 127556503011396) (lf 11745353871)) (node (lf 59926403915789) (lf 954870334661230632) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1135017068535447592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454227497) (lf 7305793440084505690132) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10671562903) (lf 3424567) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 1026926277485690944) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 6493920523659648335884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135039063399366828) (lf 7305793443383040573466) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 103914386137229) (lf 3457381) (lf 103914386137229) (lf 103914386137229)) (node (lf 11585104751533025091610) (lf 8412417942723020161048) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492372788973043740) (lf 8781650055176219508748) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007733) (lf 120957285662756) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11074183301) (lf 16980484285) (lf 8560181059691454447664) (lf 11074183301)) (node (lf 3154452519) (lf 878300893853155356) (lf 3154452519) (lf 3154452519)) (node (lf 4362592305) (lf 9297996768450533867548) (lf 4362592305) (lf 4362592305)) (node (lf 130307497681093) (lf 8781650056275731136526) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1812127763) (lf 3326221) (lf 122059079008326) (lf 1812127763)) (node (lf 1062952877965025420) (lf 878297596391964716) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794243) (lf 9297996777246626889772) (lf 1794243) (lf 1794243)) (node (lf 128108474212521) (lf 8560226080294565445652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101165338640532) (lf 3547567) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916265447573) (lf 139651400097918) (lf 103916265447573) (lf 103916265447573)) (node (lf 990909030104334484) (lf 8781343810401557757964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140203907735727) (lf 122056126218266) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6375596047) (lf 3285391) (lf 6375596047) (lf 6375596047)) (node (lf 33539064438813) (lf 7084324427007554584600) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8781316789903305113614) (lf 1826911) (lf 1826911)) (node (lf 8121131093) (lf 120958090969136) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13356032135) (lf 17114587327) (lf 8781695110963702595632) (lf 13356032135)) (node (lf 2751782949) (lf 1026927927893983260) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 9003056068993060733092) (lf 6493992585651732906004) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801187861) (lf 3277083) (lf 129756331606096) (lf 46732801187861)) (node (lf 131403519221903) (lf 1116987274916986924) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 8265006138411358617658) (lf 7449731087) (lf 7449731087)) (node (lf 16040960235) (lf 6493992588950267789338) (lf 16040960235) (lf 16040960235))) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515671) (lf 1080987065200279648) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 1146892) (lf 122060220711062) (lf 122060220711062)) (node (lf 62129856913489) (lf 108862657576996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612377) (lf 3424633) (lf 2080612377) (lf 2080612377)) (node (lf 106115557187765) (lf 1135017067461705752) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 8117306060842591354894) (lf 122610245099679) (lf 122610245099679)) (node (lf 16443416757) (lf 120959433146436) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204357) (lf 16980599019) (lf 1900648) (lf 1204357)) (node (lf 124255955353763) (lf 702645114081869848) (lf 124255955353763) (lf 124255955353763)) (node (lf 7084401006900703232156) (lf 7084306414808068325404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913040483) (lf 8781496933888400261134) (lf 6913040483) (lf 6913040483))) (node (node (lf 10537246853) (lf 16712081633) (lf 8781641074365243818044) (lf 10537246853)) (node (lf 1044931881915957412) (lf 1026907585788018718) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127008023060679) (lf 900818892795314216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166999206) (lf 8117360107336654782484) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7822230220957885309074) (lf 3178801) (lf 8781713149551467921500) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 1135014320561684532) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16175079633) (lf 8855473108646722584676) (lf 16175079633) (lf 16175079633)) (node (lf 132507057873125) (lf 7231916395095520575514) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 6241361933) (lf 3293533) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 1135039060579942512) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 108861046964236) (lf 16846119067) (lf 16846119067)) (node (lf 132507191877809) (lf 8117414159328276348964) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 172037) (lf 14020088513050138345532) (lf 8781496952580097933360) (lf 172037)) (node (lf 99517413531813) (lf 1080971123154092056) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 9297933718055750565916) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971941) (lf 8781587005880947834894) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14026924173) (lf 3383707) (lf 8707854102468317904964) (lf 14026924173)) (node (lf 97318390243469) (lf 1026913083346157608) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309112518) (lf 9150611973642008690728) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282196226605860044840) (lf 8191237155624174780436) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14429642899) (lf 3359035) (lf 14429642899) (lf 14429642899)) (node (lf 16174686377) (lf 1080971125838446656) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045637) (lf 8117234002149041668108) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826572574823) (lf 8191237158922709663770) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 846763051944411276) (lf 3457383) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 137451705696443) (lf 7084261376612771282968) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053766869) (lf 5682263785514463297550) (lf 139103053766869) (lf 139103053766869)) (node (lf 811091) (lf 130852890460196) (lf 811091) (lf 811091)))) (node (node (node (lf 1105927) (lf 139104664395965) (lf 8707800048277673082928) (lf 1105927)) (node (lf 6912598055) (lf 878307490923020316) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 1080973872201596956) (lf 12953575601) (lf 12953575601)) (node (lf 130307766132933) (lf 6051225691885624573972) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403094675) (lf 3260687) (lf 8191345269503022563398) (lf 10403094675)) (node (lf 61027123601455) (lf 878304193461829676) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925259) (lf 1080973873275338796) (lf 1925259) (lf 1925259)) (node (lf 9150666052579048063144) (lf 127553281785876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 32437673631771) (lf 3260741) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460773) (lf 1080980471888609364) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 7231862344203410636812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140203773452463) (lf 8191345245313766752282) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52231030431759) (lf 3441009) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221977629) (lf 8264916047727113371672) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 7231817309306648477710) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389566517) (lf 130853695766576) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 145138219270148) (lf 17114833145) (lf 8191237177614407335996) (lf 145138219270148)) (node (lf 57727649128485) (lf 1116999920441557020) (lf 57727649128485) (lf 57727649128485)) (node (lf 1459221260487139394) (lf 8264916051025648255006) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 57731273482311) (lf 8117306064141126238228) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 83418980840614172431630340) (lf 3277089) (lf 8781695128555888640080) (lf 83418980840614172431630340)) (node (lf 1071961176731410598) (lf 1144008872681259052) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448463) (lf 1117002671636545600) (lf 14027448463) (lf 14027448463)) (node (lf 16846282987) (lf 90170288537626) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043618171440365453450) (lf 3342673) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104465954029718) (lf 1135030260728823904) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869907) (lf 129751768203276) (lf 6241869907) (lf 6241869907)) (node (lf 62129722695729) (lf 122056797306916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6509813785) (lf 3539321) (lf 6509813785) (lf 6509813785)) (node (lf 103916399665325) (lf 8855446045267516456984) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265145767599913156766) (lf 8781388847497343172622) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1693419988130267192) (lf 130855037943876) (lf 1693419988130267192) (lf 1693419988130267192)))))))
set_option maxRecDepth 524288 in
private def p41862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da247fc9d711fd4ab64908322a557280c4cc52a9926e27e448d82ec926f24dc1b852a78a9215d2952c50d25254a8e4de89f914254a864e7918f0b694a7e2c78602a537163c439929aa53b163c94dc6170c054a660d085b4a52f11cc02a866709214a5604980df23914a1e01e9286a5270c240675291833a026a947c0df0b3605ea946c03d01314a2e28b8327251349a44be5287898e49da81fd03f250e0ab483c5287a14a40fe15882b9207d4a1604b88cd119e280450188f311860594006807e900f201c3e75283807a01fa940c11d081a048293fc18724c2034c91348f793ae23da93ec6111b45211e42388530f9d49ee31f8fa4a4f309fc8ce522b9392274450089a711e623549155277a4e6026293ac837057206a438c914b013549ce8a58718a4e31ed4937c2891965466e01e8289233549b634884b1095549ae4188718a4d3269c492526792fe268428884c50b65487e024921ea4cb00b400f80a6a4c701642a7848ea4c302240228197012d497e12d9128a4bb184428b525b934e274292cc05b092518161d281588c0318142688600a4af134c26d85fea4ab04fc2b9423b87fe0da41b383bd00ae08ec06f8038a4a70e9c1505251901e1d14434524f821e49361cd8368a497024c91e524980fa236646c8a01118125ce4b984cca48f256c4bb52458092490e04c92418a2248fe46b894d12fd48f622583bca4230244908523b91a201fc901c9f111892d065a08a5907b2293a5a0c3db07de2b72599c4dd09aa180c51785fc9537480c5064a939406272a521ca43168128d62ec9062945f024c0488445028607b2511ca2316662a6c51a4a239526288c5174a9384122a4a0abc11102ad48e60478091018948de0af83b6a46b024c0488aab86ee0dcc0f64a8f885a10cc5478931155548ce5078a0ca46316240ed8164a45f034c0b2522da43a0262915c097000a0592914c8db12b7280c4ad522782ca48968a788cca43f487c04b5223828648862958574a43f120490ec8d7129a258a90dc96913e223724aac95512ae282a496c9f912592dfe07a8350927f283c49f4a238402288a54dc1fd04122a6a521cb7f0412290a580c42d085e2c02365c6cb242d48660498403238d485e13386a0a423110c90852158ca21f3a909c1f306a14846131832d05f947be1c491eea41f11443b3498b8fae4504401920313154566145837122b2242a8fec36b08160932498c44d23f922f645e8930930728244c1520d8126023c905c197241306140cd8d50a40f103c1cb92058fe20da2901ca0f13e524464f189108657024419591f8a4030dd417e51ff812602442f981eea3fb024c41483c4a3f7254c4fbc9f913ed2a4e0ff8a92a3f31d5c18051e78126479a8fbc80323eb24444f189faa3e70e5c1b451f187261f6411391ef90060d3c0f9c92b13e907be0f7837b03e547b610688cf23d7280c47e51e9917a25528f3c441077927964c889bf93c626fa45fc8bf13ca1f028f2c6270d41478e4a8892b941224aa499c8bf12660dc2487c9f9121d26e650789b893c3278c4f051e1903a1f3a8efc7f506d5051e0a3837ea3bb20a43e74ad995b208a41138b1695b32bbc1158ad8a3b702446f682e11f0947660478d6d9ee23f7415b8d6ca3af0ae47e751d5886a474e40a83b4a3a308a414551cf9372283c4854303941e262a180c30106f20c0a8e6c481239a03ea139c21904e547364af88ef93ae23ba8e5c52b0ab547262ca817aa38f208c1e151c58276470e295857297db2fcc5f683df177147063e48672a37f1fbc43151bd86e245644a7467b84d618bc34f46758f861f2c2ac415b8cea1f1433d415582b60ddc0aa51bb874e46e63f4880aa36f037c0bd51b58fe619c24e2c3a50541117e233845f06fd22ee45d89c4a36727348d8c9f112b9157e02a849085d70bac1b8891b13f224da255c4750955155e2ab87c70abd46be3e187cb0aa946b650a891d93c624728d5c13b02b146a643986190ed2136c2fe42a384ce1a8a14fc29f06ea0a8a8d3c3a71015469608b855aa3470ea440551a184de467e313869ea33b011c154919b813246661909197919e280c490519588d618f48c9c043090522e604c88d111722574241519191a6463e4eb899ca31b11ac3228482a31711ac322804f0905462637b9189006e008410f86a10cda1d8c24a872f104e1fbc29687cea31309ac1348766a30f0104142807ea30b00dc01784fd23071bdc270518186ce0e6c08e517f809e11ac241823722fb2584484c9a7121145ee2cb87cea2f31e4437b8730a2ef01b48bac2e122cd45ce2cd84e0a293011c8a48098a2e320dc38d4099811202628b7c7a30e6145b6027916b84fa45a6033807ea2cf022c05751658c5e09ac10f51638ace1f044c691619412279a8afca0112c945763ba8716a2b70d3c1b8892922b3283c4995157829a08328aac06d015d454e4669151940223628a7ca0111e5453647a8a0311b5452e4e889a711a94526119914791a2241e4f88906a28b18fc38b51438b521f7441e49ad935e26b28a0c5230acd44fe283876aa27b113441483c0a2771f843879132a273142c05d513787420562692c75f198b09bc3524cc3998a349435b8cc2998b1aa43568cc4a26b099c34f51338d52187c3255131866a028c16d512f827615ca896c29905220dfa895c38307921172894c61f0d11) (ReplayFast.packedGroup 6 0x138c30c879b1b76136c2cd92c9038a113c62d81ed1b970ddc2344dbb90e64b542fe844508d2050c2ba83a30f8e1f2c43188a69ad711a41d188a71062372a4b2c2af06122732261c8d71906400c2788d9d098618542c782af09c6131c43985fd028615d429585cd106235aa261cd9d19060abc46b90030c2a163c27184c7098621cc974879b0bfa20c42b08719016e272489f8a010cfa2594033849c9b3b43e446b4d6b8e3227444d388d51aea34c24e7c5510f9e4b8c23c84e0939b07940e292c492bb0abc479c30909c61864439879b0c06166c0e292c291af400c27784f11c92320c80188d7017e13bc2788e490392079427784f11b5623cc7ae48d79906400c27784f112ba235a4e5c45b0645235e46b900309de13c426484c7139634cc72e92751ca1272e80184ef2226235c80184ef13960abc9488daa93970abc271809109de0c2426484c7106e36cc22d809b11aa269c4e889250e2e0c8c193863505ba09d413e80bb25be3f1246bcc83200613bc27888d712bb02fc72448d791ae252618480c491af138c2c78c830c2a17fc80184ef0992130c04889491b7a116c156803d0136235446b89a7129a24944a5896306460c9c16e8275051209f405d91271f9a006c014806f12ba20c41fa8345049e18d433384832199257691085cc9293138c048900309de131c26182af239a1c644e589cd139e280c4f889d7124225744a4929108b60fd41918327068a0b7413a828904fa02ec6dd8d6b003600a412786350cce464c6ce5291898e1c644e889a711aa35d28e6c4e3190618542c785ff10621734301830925e926f64fc89bc924f253449350f989c64a6a80bc52b0f9d38fe404837e9907400c6418e3ea02b4a8438c4ed5851245a271fc4e5211938f6504863713cf279c3e04c83a00613b42729013200638f49498c8320063b5471f4fb580a206ac06f81229e9f04dc22781ec9dab3b5427281e51f6a06240d08f4e9f6b3b540e482af09ca131c7da87191396273c50189d711fa24844a4845b07ea0fc427784f106460c9c1058385086a095c0a592a89f6b20dc8084ed98c12083a76ac08f09ca3b640c18189033206847a7928f1da93b6627182af09de139426384c520323b6438c89cb139e280c4eb8921133a40442da860908b621cc30184db06460c9c16e82890ed21e5480a4ed9906e3b627a9c02904993b6627290f09907400c64184ed09ca185c8794e3f89ca13c47034e3d89ca405a6f0d2db19b1372e38c89cb14064ab26bac4c90135320e80184e51906405a479c18908b6132426282ad2522235446688cf134e2804501892511e623f4191832702ca059c1058257086a035c1c892a89907400c27784f109da139427184c7055e43e438c89c9139e28044eb88f3129235d40478c831c7a38fc2c788732536116c2fe81c902864a9c6e58199245e0fc46f083ad036605fc2e8803501ca21449754c83a646131c1578719139e275c4a489cb1406248447e89c9140223cc27784e509c64734641929b039207940f492a71ea6116c76c4f53831206647334ed984163b640a68e669db348bc7464c8388b6138c26484c5064e09f47da8053190607240f28f5303124bc40b283f504163b640688345029206e408d4c83a53a22044428d07190633640fd92db8146316a6bad003055e131c87c871913a2269c46a84e5252235d28e6c4ef09ca138c2c792e90ba217340c181b90366116c76c8f5301a614e42c784ef09ca0c2427192f1239a072485880550a9a151c97e51cd809a130c0a691cca1f320c480184ef09e213b427284e321f238f471f858f25b543e6801883109de139487c932389da139487950f989c64ba487c531790e64c5a990c0490c7a22e298fc51f0a3633f298ec5b326374aac4bb53199396280c4bb5317915a229c1d1846903d60bec30184db0ed14ba694d81e925d123ae4618085940623aa041c0850002020a98ac4b525e54c4e89b83a126230dec23448c5918a27c4491530588e64c142e6530f8a9a151c971530d8b2a0c2426389d10e2e18d498685c125854c3623985d5092a01640df530b826e44da984c68d0d9a22c423483970ff21f3a983c8d311fe084a982c54d0a8e4baa97ec5ff0aea04ec09f92fca60722b445383a308d14c063cb8520a5ff17f40a18574a5fb17fc301857510e221dc1bb81450f9e11a423c8a2309c218c401c48ed93e223b297dc801135727dc4d5498f93f2263a97cc26305fd4bd643b92f4a5ef009c1df8180a5eb14ac048857506fa01bc17f80baa5e71eb429052f1829a48bc10588f3140223ea96cc87325b14bbe4bf8901929a2402976c5510a924bae97184e0a5d3163c30b88730b9a4b9e91085fca5cb0ef441752e38dfe1bf43e752e188b6083a96fc01b00520b5c12652dd872e11a296dd29b10e6173496cd2230bf94b5e12790d386b20dfa868d0e921a613cc86850e989d2139c87452d585ae3362969c0d301f14b46144807ea59f00d427052cd82920472965c87b0c05335616b83bd19a94b263cd92c790e61da2962c79b25870b5c61e52c18f3621cc94d88ad0c0622bc41092bf8fca218a95ec44b2577208c1df52b988f21f3a95bc3a108d148be26484c5245d4ad641483bea567275c4a452b1929a235a948c4c9252148ae26484c5030e48aa953c8730b1e06e430b85cf254e17f2957c79510de)) (q (ReplayFast.packedGroup 6 0x24da4c2c9f9136925364fc898491f3253447c48f1929a23c2471c94d11c5133650184cc8033280c00c4905940624124c9c9af132526264d78988936f278c4db49b39412279a45aca091169269e5048a06934728244d949419412250206dca0f01b5245e50789169297269c4a548b793e222da4b4c9f112d1240e5008902916728044594971940227524b7ca0113451f064f787c0927727b43e0493993d21f0249ac9eb0f811bd64e386f4899b25c4266490392de13321b8c93b06e1239e49c837091cb24d41b842179206085a06dc8e501b522d647380da803322d400c48b7916e0062459c8b300314b16049809103dd4736235863d008647328aac4f101164552928c43d24a149562999254a4b311cc92c51c9812647220bec09302f905e6049817882ff024c0bf418181260602256c4750959129e23a84a6a273024489c40bb812202ea0bdc09302f514de23b8536814f023c05344a988ea12a2319c4790c651236239848c892b11cc24a449388e6124a248c47309214afe23992bea4c711cc9314a8f88622a3a2afc4730abd4b0e29c85cea44f02240c680d3244e0272960c95b11854afe02d854d0cde125295ac50309c140062c99000a55b13442e752a785de09ca4ecc9a713b14a8632986630f9d4a4623984bf09214a3e16e874ea50f015c12640af80da022c23688c311b6259c03e807f015a02bc24c812f0876095c8f5528580920adc32288b8a40319f437051938112464a8f5d28300fa0e448ac51cfa39e0a2a8e6c483236f46cc38b5193807a464a465c94d1195464e2898977119e025a8b0c4c521f720dc2da50f980ce4a0a868c3710f82458449a4253852e0dfa125c2530042092a616cc33062a30b2852c7ed10c542861cb83a1023540fe29685a0a02b07841bf50018b221f3a797d0d109da13bc87d493d86e2255c49e4f2d915a4afc45740e39e5a038a47aca0311e93cb6272900e9bc31aec3ff4dbb806604826bdc39f08d126668f5899891e71b9c37286270d49132625c86e081c7038c80087812015130e16b8252891f11cc24740e38986400c2788e190986320c80184ed0992038c8508183017e36ec6c99287030e067c4188f2f2132165430d85d081c7138c64184c903060244261900309de02fc4798d7b1b96166c0f2817b004e00d407280e30aea44e4270875d0c0d372e6cb8d4b031636426cbc187033e3cb26bdcd97033e427a479cc83017e138c26481830986400c277858f0c2a173c2e888311af623cc94d4dbb856235ba6bdc309214a365c81f92868993130c80184c91af536ce14480829b3b230c467ca03119d35ee27690908993320c05f84c89aaf090414f4d4588ee13824e8c2b11fd913262618d6f2006320c26190950c32138c6a284c90562026c26388d5134e274438c8d5712c935d6239805b092135ae01e8ed49aaf0c24418851d262d3516277909693af024c947499d933a275c4af4d338b1e173a671c8370e31249601e82890132465c19348d7807a4a12261d00309e213b42618e43190602fc80184c3124a400c26188d719c5339643a82fb0ed1338e2768da509da132426392752201235e261900309e213b4721900309da320c26188d7017e06746d248d79906186c261900309e213b446b8e42999f11146e581f4941b4c440a948d7990602fc8018c830986235c492845b09da13bc88684e506120abc3cd8a0c9993112c1e04a0d8b4628340f192d505ae11a4670838107460e5c6718ccf0fb24bec3094a0da5aa11144e6c46906ee07c246bd0031906130c27684ef221a0c2449282af11ae4b12492c4ed2215235e6419003098613b4277910d11ae16543cd82af08b6024418484e325aa249489c8a0d05ae1d7457a84e0924b009c015818109c2110437f92f691af400c26184ed037e35ec15784e31906400c26184ed09de443422d80911aea23544d3892506460b7405d802b11ae25963cd852091af249419182dd098e274438b86350e3220c40488c830612138c28e88d709b6164c2c8930d0b821da43b38875261212f246bc4e325da1732261cc83200613bc27884e30986186418488d7139a25940c18cc9017e33560ce818903423542664c59b03ca02440be860325964ad24e6c9cd017e068472849cd833a06846d948d78306163c2e885cf11ae4b6494d48f383d223ca4aecaaf15c60c4456b48f390e64b9a46bc58f030606740c4819911ae34cc6f58dd7011e037c8e4817f03ce4aea46bc58f017e02446ab8d4503ca46da261d00309e2130c47988d71c8e182427882af12ba390246bc8f30986320c46b830909c625964e68965088648042344a0d855e28324b2c9cd0f3621cc96491a909b61bfc3018445028611a41d188a712ca218a506c309098e0b742218d6a939b1e6c43992c1115a22bc3f288630f96166497f495d898e131441b90148987400c27888f31c22116c4798c830986235c27182af12b925963e3857492bb18542c7929b10e61e6c2fe8de10286488422285cf036607b2479cc83017e130e18480c512ca130c46b895d19060c244e688f292cb130c80184f11c8e138c80184ed09de320c46b84c31b3a07940f5845b06124ba405b895d05ae1e6c43992d519aa33946648469112e10f440c886d07020e5c6718a0d199e1f6450789f3100125761568d7e8987320c46b84c312ba259422d82af0612) (q (ReplayFast.packedGroup 6 0x15fc021849900fa04bca4054838e1616d2966c5392599520624084830932126c29f861f22c54cd606f8fb5266a029aa3fc24506cd51f64398762a8f712fc931547985c202c2a3bc17f257a05ea8bac4f722e951d62a0937d133a4d7aa39c3890ffd51c61be82fea8df257c4b188ef119651aea3580faa8db17442e787ef103e1f3aa35c00d00f951a6069941ea8cf112c0bf537d809a4df2a32c9a7107546f68de845ca8c714ac2ac546183ae1834a03545f8b3e1674a2ec6570cd21f3aa2dc067007e4bdc9a793daa8b34d7c9fe945791c62682a2ac74f28a72764470540180c25002a28c03f00c24f6c46188c111ea4544a00544f839a4b6aa26c64522b9512e2bd8902a89318d48a4515d8dd64572a23c8cf24c151163f68672a88707842b9544189e6240a9e4d3c9013950fe22483bea87b0be417d837ea87715249e25439817650de0f4943583d60dfaa19c5330ae94d7e306935ea863003407d542f835e50b606f817ea7c7048c0f093e2a85713840bf882b077d50a62c785cca84f230c46792f0a84b03842b585368db3092c36c8730a84705241064945847a00e23e0c9450f8150861b981f0a83f07442c48164a713065c9c493daa83b01bc038837ea837016c2cf859d25fe125297bc4ef25ed40560f19014a7e7037c9f992f48b1b162c2c685451277262449d54198582092aa0bd3c509c14fce0bf81e327e55056291861f0a8a192c4db8986a39f096c8e7925ea827148c2b3854513062632a08c93d132a159c8a0857f0b65503e2c181cd26860592a06c029049d45ce97191728edb1da4361876ca8170544a04c93d13294f5623a93d4a80f4ff4106940591fe237a942c1af2509500e03b837ea7fb13d49fe5401839a48be91780aca7ff034c07d53fd83ae02b29fdc06d09e207340c393f9815a454c04b53f790b615442e953f58dee45ce0499172a7e74aec2e953f18ba64af40bf53ef8cda4d8a9f6c66d25d94fae1429168a7d301642a793e7823a048c9f2c13727c70e6c0ac53e180c201f29efc0490c7a4f769e48096a7b7053403e53d98936486c05651a98a0646a29ebc2cd00a6029a9eac6f725694f4e04b88ef11a54f461548098a79f046c3fb811ca79b01241548641279702649e4d21d09054f1e4678098a78b1bec9e1c6f90f9d4f0608d811d0fee0d9a9dfc7a910aa1cca9dec49b05ba19f43b353bb906216c29dcc125045d4ede80087cf0df613829dac63509054ece23984e0a7631f342b953af84ea01fa96fc6f70a061e3496f53ada666236403d538389ea4e0a9d5c0e10a6d4ea6019824ca74f19b46ba53a5855209f49c2d38521f14a1e9438368a747126c90d9154824b0d1408fc125003e047a9d0c2a904fa4e7e9468d9d25054e760079148a73700f4142935925824a0a9ccc6570cd2121c80085d3272f1c8c27053958b3a1f3a9c9cd9d01314e464dd89a30c954e3e3978d4590b621248008d450f9d4e36160829500ae0934019811ca717112495d5341839206349a053899b3a025a9b1c6f705824d8a9c3c2a922da4e166ce928ca6af4d5c946538383b602b237ac9390de94e0642787cea6ff2154397537d8a8212029bdc5310bea15ca9bcc76f26ef20c43975375919a02729b9c05b0cda12529b8c8b1115e207443e444d889a20a443e52158cba48529b7c64b136e24d29b6c4d30e614dae4df88e6a6d301bc1bf5367906216da9b2c6f726c71e4c398533389ee4cca9b0c6f70f1a1cc29afc57d0b654d769588096a6b7233404b53598c82120a9abc04921f208a424153558f4a198439853538cd21cd43f78494a6a3259c4678096a69f457c460534d8f4a197c398534b8a5e039a9a4c8730bf94d1e069819102c94d168a880aca68723dc46f80aca683034c0b2533f90621c6a99ec691094d45ce2839172a6771c1419353398fe619ca99bd2c109054cd608e87f5048a0e6c1b3533380c245d2965c21b25954cc64d989baa65f1adc03f532d85e60efa995c57d12e54ca6282807305ba02ea993c21900714c962c18166a647152c3e75321928a286298bc05909294c3638c9309899616d297fc65b0cde1f3a97ed14f0b064bf40b24169a29e160c0b492fd802a240a97dc58301a605a297bc68109354bd606f817aa5e300f404b52ed80b2153c24a52e98962498a973c50325bf1a443b34a098b12282296dc06101594b66158928ca5ab140c25452cb8caa1a3431952c980c2459a957c95510794a6e282807301754a1606f811ca4ff180c936c829089a0efa918c2e122a9489e0ed89e3243f003405651ef8066046a8f5c6eb05c21d428d4c6910955469603989aea3270184466915122cd462601e91eaa25713448c450e9826e0562797c089243d3396046927e941f061497848b9809222e2504c045244d281e2729192940713942894a0188d64c824fcc7d923dd27c628391a893df11ac94249ed8a1633924f5c6ff255d27a628392c893cf141c96549e3811a48c24eac7f7234912062358480890b11ac242447f88d611fa241c46b090505a6046816882cf02340b3449d88da127224dc46d0935059604681648163022c05840ab811602aa056c08b015912662368498938f10b489540978112025a04dc08901350276044809c936b3cbc27290e8935f140c93649578a0e4a6a10bc957042d25164ab8944927327e449c493793f2) (ReplayFast.packedGroup 6 0x57d627495f38ef6144aaf8c057024257be019824eabdb13c4ac055eb89d61442af4c1db25b5579e159809cabcb06ec08f55e38fae20026fdd5e31be637ec31e8dfcabc7578c32086451cb1578e715863f1c5104560de80a6820f04540838038abc34bfcaefc05b09290f8e1f183e907ae33ba665cccb199a30bc1e48c32999b332c1e683d319995776160954e99b70184a82807e99af40cc15c8fea99a70ae478d4ccb9862332c1ef8cd299a3577466d8cd10792335aaeed5dd19a60f5466655dd879e0f8466555db855e0aac7b95393a72601f209cc043266e575a09ac139026a00e2aecc483248e1442aebc04300f957560248098aba713ac8b3524989d601849249166aba321642ea55cf84fe32f2ae6c9750a25572e322863f1b35489e8a7915109ea489a47bc8f712f5572646789770a25571e31e8482ab8b1e3caa755c38ca240029eec04927b9570609f8038ab7f136c26887952b7b1a343b355bb8d2e12b27c3c2b9056e3e1a7d0cfa1207a0acc7ca4fa1855a0aa47d04d679ace19146dc55b990a21fcc2ea55b780c202aaadac9a7142156ce2ec9140ab6313ac28955afa48e144aad6c04d090131a66268c5507aa31a261dcc3d18761c3461f55ab85620aac1578d5c97cf2f9c5f1870d17c156a626d878f0e5d51ce3ec9472ab4f27dc4ef4c718d6631c2ad2c049245a1202ad1c0412b43018403f559f80ea12aaacec0612aa1532e02b811aa94b49a4a65514d8d9a202a4f1d14d13c5346e36391e49a2b015ca52811c996b32d468a8d130d72346a68ac6b70d76345265accb3196a1ad4657559b8f06280a72ac4ed1ca95666466809892cb13f44b255978dd613a448155958f0214529a2c061268a2332ac9c2b10eea1c62ac8c1c90bfd563e90f8164aaef06542c18164834b0694abb958da32216caac5d4e512ee256c9be51618c224582ac4c57d09ce1332ac3c8d1119e46c44bb84810a2214e430485d4ab0b01b424d5451830a5142ac1c0492a1949ce939809cab0301b424c53478b064d1aabfc99d0b6d55f647c89a0aaf712044ce85b2aaf300f403092c9015a4a0c03e843b02560c2c12b9188aaef01140d28096aaeb019c24c5573a48e1202ab8c1952803012404b48e9829a061406980fb11d245448a79400aadf244449a556d8db6469aab5c26f0d3d55a62cd817caacf00e4134837e9043207c41084e0aacb10f44345563803600a41285561915e22b43f291a6a993011c31f94c8917311ac45c555f8fb2200aaaec7dd0b5e20f2aadc80f10d12dfe3ee838d07c22dfaaacc41b249d33260b68cc89a33346465a8cb10d5632ba68ccd190d721acc6884d199a321ab468a5557a32a47348d89555898e25e428955538f02280aaa8c4eb0a2653b48b3554f8dee1ccaa99c7a30a4152ae04581db0b1252ac056518d91a2233c8d8918d2a66120aaa6c58f0a0e1382a6cc05b29b1552e02382b7013155263c9850b0ecd551e27487770a2544fe439913eaa8b019caa1d2f70eee55024b5c6bd117625aaaa0d4d7140554fe15f80a6aa7b14dc9e1553b90621732a9cc6e910621ccaa9bd15f24065202a9ac78713be26f44c786890f7e159aa81d503049954ce03388c312ce01f403f849b2a630e448e7552fa4064b32a40c0670afa5202497c911125d519ea3392f4921b0a2c486864aaa5b019c9c4804308d6230c4b3897700fa1264288814b0c1e081404b8f2f11a2504c8d887e1090554ae9f8817aaa53136c39855278b2a173a486c9a31219549626d85ceaa471ffc8fd845caa43185c9a4551f80a206e4053551d807e4f6aa8dc5532645541e3d28055058e197ca8355198b36545e0d592f4aa2b01543338295092a0afc1258119014d544e0e483bf03015446a87923f29c9543e01e950d833e025aa85c8310c121732a84d4e10a21541e05384950b961cda9a4c507269154169a288c0a71b19849c65503842a00629e1c7370e62207c9e155018cbe4bb2a7fc2b71fd953f632f9360a9f7136c39754f98f9a1c02a7bc6fb0df21534a7ac5470f9d53ce30894f1839a53be27594e90a2153b6471897ea9d7240c4ba54e992ea454496d54e7839a02b2a72c6110a21538e3be804127d6280ca70c8cb12fd537e00c88e5916a2392a5fd4bf0935534627294d1140d53760339389807a4e22a6dc8550b9950663369418a9b319b494854cfa5760602a63c4e5007a531c9e394cea9af25a44bc54cf80ce230c4b394cea9ab4c6c2dc54d38a1217faa68c067012e2334468915f2406533e24d86b121f153369d592e2a99725f428954c98e2e452c04c54c7807a531650194c3a47e0262a60c583099952fe3569168a97b454448f54bb8c2e1742a5cc4f503ae02c2a5bd151290952d62cd81f4a967091408f54b192b61202a57c6f70ed152b62e9881f0e0152ae4718972a953010c27892db245348a424154a783ca275a05cc4d101724bd299ac055266951fe3fa947ea94b03741bf54a3890625844b18909119608cca50c00f00fd524e0219492a93f12fc2af549d877e20ac270549b90621cd21e0c823078152660a48120a2fb45f41195497807204241285495919601faa49d16d0c8a4cdaa48c00d00f51b6608c93c50db1523e31387cea91b16642cb945ca91718aca44c269043d52160369484a90f13dc056548589e202b2966c04309024b3403e54818b02)))) (q (q (ReplayFast.packedGroup 6 0x1ce419583111fa90cae466809314a63c4c1da832b244e25045428a1110d918e6386831d20cd0ec615e8f7a81b3027446a8909119a5aec1a284df0126023c26a8221045e08dc31a80d92dd60ec4205841714ba2a0431c8ad515e60b547ad911306520cec913876910e6442a579c4df058a1cbc8118fd50f1a09fc80f4ad581221ce481082c512733f54180831114a518e604787030e1a0b5419d8a7887630364b7583c7013a23544848345046e18d446696bb09be024c0438a1d149e2bec39a840d2dce1f6c5708815085a0ec427b8f13076a40844a186eb0c7224e42c5890287630d1404e88d5121208bc11b80d9149e5bac57d93e5144e0e441d8840d15c25b9c21688150c6a137c39a96bb15aa2bdc1ce880b204640843ca870d15e52b5635c87db0722233440196bd13e60734104922724662a2c575886d23fe2bfa1d8d6e7102a1f6c1e38093011e1fac1b08af70d72200c4fa89a702c307042d1883c81b3027446a8909068a08dc117822102c2293c1d78af70d72036431a8221003a407c9de902326c20db481081190c8a12547fa40d9ad7602741a288d5121208bc11b816127ca289c1c88221075e5af457b87d5149e287431a88cd229e45444688093003a024439c8fe5277a0d9c1b6837506e60e5c08c83bd060e2b8424a8add15aa2c047fa83b104ae18ec06c53bd8c6a137c00e87f70fe2125439a8ff50c8a40821d7c39d0fd60d9a0b0c09302c23c4a12cc4f12779058611084df011e0b6404e88d512120d1411b863505a20cec39787f106da0d9c1ce838110620ca411788cd229e45444a588d12d764f94043801d1fca0fcc1d883af2dda046424a8ff508d6191c31d80d904ae09640558161116d0366901808727c2018445b80d701b24342b76d14f22a2287c5298a7914fa095c35b87d5100627cc03080d712655bae20d8419149d5ba620c85d2adcf105c2008adcadab137c3d396d4a5674acc4694937926e246c17440d78256035cb72c4c501590cde26f808f073208fc16882d906ce0cdc3fa87f10e5d5b8e3fb811923e55b860c3819f1ea95b7e0c38f2aadbb0fdc8f356db830e065c734418d831a3c4ab6cc4df2daf1ea4b6ac8570e655b4e487828aada3061c6bb56cf839a3c4ab5dc0911c114f969f2808f1aee5af4b5d810f2d8d5b3604896c2ad97480c03d56c988920ef2b63c0911c125b160c381cd148d5b0e0e681d11c855b061589020ad77023c6bb80932d763c4ab5fc8610e655af60498f12ad770d140a48e8f008a034c0c693d301f112860a284a1244128361d08a0ca32f0c9c8cb809aad731fa48d156b7a4364bdab43d6870bc926a647189a8ad6b02c4a5e8322ad67067c04d56b186420e2c19156af837a5a72b56c1b3014d4f4602393d0ad571a54139485f90be1f3ab53c58f09f65a9ab54c27d05520c9a06bc0d702560592b0ac0632c295a9e30a8602ad4b0a9cb2a56a3a6660b84b5055cda2a25732507c18f039a116c0a68a0eabd313d4af456a1a97a0c82b4ec0532d3950163e792e308f25532507ca0f0416501496d569f8c221452b4ec2c9014d455e0cd9156ad370e9414d5699a9c2145ab41c0672d055a5e1be829aad075a0c501562d829a58b2b4ac21f00715a4e03692f6ad230f3c107568fa63616d2a75d4eb0a1d5a3603481d30159493e3f5924eaa0b541403e4f5380363d4ab45c0290cf612aa9f5c04127d55a262779644ad0f26a447180ac8103020447580f8ad0b13ac03085132d07538403f534f9406538487c516980ce45a49a792f6ad030684970567f86ba0922b3ec073235159ee0d694a6acf306540b25677a322026ab3ac66b0cb21f3ab39c2750c6a092ab38c4e70a2954b6272952cacdf130427c84bca4e720dc3759272acdb10dc49e566b84b659a630f868aaccf075c66d566583aa4b6ab31c50b00e61a5c25554bf808625dc4ba897912b6457c90194bf0905598627487730a29597e3c18516a59f024c2cf83bb259d56062789580acbb19ac32c9000acb713a428956598dd61bcc9b755c7ab5e571ab2bc661059a4d829dec06d22a2457c9de9166acab116c19356538b06062c0b25651834218342be90faac9f067404e564da6321c5ab25c043090159260248480ab2312bc24653318c3e18f43779331225156068af915100da560405685612b214e6e030939aac8f136c39085d2ac8b019c24d564390621c52b20c2b1013158fe32b866920021732b1ec4c7056e1c5a961c183258558ee240899d0b6158e62959637828615cab1ac6610e6d58ce257848ea6bb16d49ae89a0ac6318643d38520ac5f1fbc2ac562d84fa020ab15c8570e6d58a62c7861729b55636ac6809aac4f04cc8a05625901e219ab11c3891001500e03a9402aa4f06cca934153874a054ab10d2271199587e0309388ac3b1ec43734c558b1e14042fe4c4d98aa31641e48c4cac37015424a561980c213aca84d50900f9585e0e68f5aac2b0194499561390b64082b08c33505ad583e0198021024136ee02b8dbb04a158368fb828aac17028c16b56098a461512b03c8ff2c0b25ec28852b588ea4ad2b01c34b1759580603084eb25b62364aeb55ff830e5002afed4e1010557ee039850509514cf6281933caabf0d4c49589f52abd57e609d8574abef0dec1b981589cab13c472a49a39006268c4fa52cfa59e05faa06c01b2819) (q (ReplayFast.packedGroup 6 0x741289611049d0cae9a292f0825b024c20391c6824f48cc4344045811e01146bb40d78c32286406591e906121172055c5d715e5011602281872d79021e8a38236808b024c78980d7008a02ac0e480872036160cb3c92250135021e0098005010d02ae05596c6808b011405596c7054a02ac925812715022d047f241278156492c52c812715762972093c093012207bc26e84d5145e227444285fc808b4f940558a1f2d760f1c02292192dd6103c52c8a5d2d8a215c049809103de175c1c6842d2d821174104894f14de48cc8ff8af31509011605596bb2d8a035c05593e509ba024c00e84d5005a02440e481ef0656293c022811d0a72406c2c18127084a0eb4498844b02ce07b48a789970b66050c30485fc824f03a41d882a908ca3f52022c0ab03920cac0968093012207bc2eb923501ae0d14747804501a6049c52e8a2f14d20cdc29c93d302010cde9f28a1f025e0074532849522821fd4512899306d6292c4fe86670722578c31c8a7c824f024c04881ef0bae2a0422a84251262112c54281ed078a10cc407886b024e050c33a8a1314d229944c791408657035c152832b000a011419b8edb2ca64894b594337854a4f940558a1f08162974195804701ae0074016835d023a3edc29c82090b065632096cff50156035c9f2801d005a04b408e8a651d1e150480d412d8156286c29c8f2e81af02ac049809101ae04b452784dd0122290c2e88aa715d2291a096c12d148e07bc26e8859297504b626e8091154e21642e840d7854a00f419540ab8156011c7bd8093066e023c20b81c5037e02ac024824525da3fd2055c337054a162c049808f082e0714b5d93e5025a027400988cd22a2453c05581c924720ce406b86171445035e04980912d864ff47ab40ab89be024c05680ab01ae13ac27a84f705ba3d347ab89e91eb90cde51e833710da023c0488fe5144e5b64b6a80ca944f1dbcb5d96c11faa1ecc810900f056e56c41d88941a88e25da436c3c7057228743d49020866f28f49f28345144e0cdc1e3894115ba2a2c57083cf10da2bea545c89b114a2bda4a0d3e52dba492c5634337ad7625040498401066e3caa4a0ca8b147a250457f840d15ed25064528940951728f4559889b15fd28f69f28093011e02445518a3d083607145218a2715d62bfc0ff888515162ccc0f7486d8126023c0e28a431062026c46a894b10da0fd2521cfe5057221548104a3d95464f9426f873315ee103457f8a4320421c4459d8a3d04122dda57fd3e5144e2bac1048ae095ef1374049808f037e071408c85cc9547137c559873315460f1c206840112822bdc0498f13203a4084b668589056e33941d84af78126023c81082b7076203a430b81c095e7206443549418126024457d8ae115ba10b440a8af3151607bc8ff85d715fe21ac508894107692bce57093e503fa289a551c4df15661cccb5d8093011e02440e28ae915462a2c553861715a3075c7ab4aa381222b445538aa295d3024c048861703dd2a9e30b96c295472a8c5538ad58e224082568c09319a63caa563ca27151607f45704ab38126023c20d8ab295770f2c7f24ab38b92071253cc03d00c2509c03f4a538f265772512c3990fea090c1b54a1d9faa0ab47f2493988160b5a48bc63527b9162e0078001010d15a625991a886575aec04e88cd22a2453c043800f0026073406b40d98fd618e206bd6e502c9021e04e88d1119a453cb5d93e50126024406c812d144e293c195840d2dce2b8421696bd244e035c043800d00da01ac0e68a8b03de0e340e481650b1615a41048aea8ad317bc57494090ad1021e50e8087116e034c1d8cf7b06ba3a3a06bd14f22a2035a195c12d149e4f94513809d2d763f941958ae107622b741e78afb10db024c04781c50412172457543b181263c4c19bd24b039a2a2a195cfe501263c4c46988ff11aa252cb5d834509ba023c22a96e307ea071441881cd1db21732096c09d11aa252cb5d834509be023c096832b08aa0ce420582d1048a3f947ea83f5076220c4170872f0f1e408a195c12d01b20cac1658f7a86570cac52e812d01b2024419b8a4b1ef60b047ea8311063a294c53c878f06010cae09680d9013a3dec20b833711aa0d1412282c11fca3f54195845b0763252c93484df06464de41fa432bad760b84811845b15660c4c3c78b3a82c71e0c289412d81b20274047832b05b20b5c19b824506120ce4194833b025a2334b5d8093011e3c4c913901d02c60714049808f07620d8c0df43b189ba185c2e688b1023207661ce836882c72334b5d80931e26489c80e90211fca454446a894b24b64f941a28087003a20c43f8921907ea0fcc580886d092a3fd423583b110e6408c27b86eb0e32240c3b8816303b10ec63f8901d122e172490c8b0101263c4cb5d93e509be13543b4929d115e408c0e4863909ee1a9c0ecc0b103b20ec248bc093011e0712436c1190b9619d48df4639873a202a1d8c4df09aa289456383b115a21da43a290228763207443185c904122aea0ecc38b04ae0a2c485891712660ba40ec8069290d04b6184809d119a453c8a896bb27ca024c50f8a5d149629d45298a79071a095c21786b70516244478988e701af04b406b432b81b20274b5d808f01220f1cb75840b082e0ffc52e83b105aa08fc1228a4b127229745408a750c7229e452c842d102a) (ReplayFast.packedGroup 6 0x5562910c13b24414b2e37e92caa643134c3995301a58a144a943d28704954bae23a84e0a59b165495a52c5a48e120a961c8550e6d4ae609b81f4a53b218481e52958eea1d3a948c483248e551a92cc57d0bc949364158700a4971d142f3520fa41e1d8a91cc0572cfd48d63be95c6a44b199c92c5219ac924b0ca00521188d63cba906c7a70e6547fe02a80a6a3cf053407c51db835e4a528ecc61b0a41471e2c9945ca2fb1dfc38b517780ce575a8a3c4e52c89434e155944ca07b16540da85d29e9f066ca3a41a58c1a15f40d24f4d80da13c4b5b917696df0b449b048f7951623dc5b74ed98a0213823b5c76b0bcd041608280389bc3139c30585109b9714e4ad24a8b89ce2a2a66ac76121a5334e03093fc972b15f42da4a05917e281441e4b91856228025c6c47725712e2627e9300970b0a24532919496ef06e406f859527e2545a5b7c18528d12d6e02f92cc968316d4374949a96770b3439a48f18c22010c2a0814d0336499c46588f128d52cde0d594a696670534594c18527fd2c5eb268a02960f09644604b0180f62bfe007823295f711cc2a385bb25d52bde27487730a252bbe25a8aeb8cce35d2574c03d1ad63674b204ae188da15f4276890295bb18d42464ad980b24a42563c4b52a652afe25a865f09212aee2d984e71567463cb024aa7850a0104b424aa389d653a4a724a9f92b2258c8d89151119625e48b3807f0626144a547d17d09052a2e3078510950b075c27a860d0afa5a1a53ac4eb29c929be27a80ac94d301440534a65a92a258a52ec52b0ae129662be9440948f1bac3b8871694871df45014a3d8552027251cc1d7280d2866203938a8ed710e440c83b5264221a23b2c76b09a61d92505c0df02f11d8623a8077264d1d763ae876109c124c640a883c92531f6c40a870d107522f666a8dca8c73176cb13458b8fee045c92644d584be1d04894440187ca1c4c41d43378faa1ae4186c3930ffd0b661ca95e282c31c6c8a5809a825b27dc40040d7ab6a20ea055c38b0d761f64a914045811e29940228b2912622e54055812d1722035c184833506720ca419d8abf166e2c1c5c488a90716095c21992511426286448791e914de0f1c16c8a5d04421a9c14540d792622e540968b91101e023c16b82d5078e0fe41ff8221166e2c5c2198fd507061f7c1a78929117a48cc505955b10760cdc3ba8b88815701145948a650126023c57780d723ce471c50f8b3717222c1c1f2830d0156360c8eb903c8157011459480d723ce2cdc5778a1f160e0c3404991c717220f949258a8f12622e540b08b1701560e0c19f845d1712253c919925082c30114594809301ae0f0c3e183bd06e62bbc017801d02c209341b340d795de01145948931172a02441e392390612119459b843301ae48645c88161157e0e2c22e894f2466556c39c8401066611245c483070e7e09bc5c2440181ae0114594840114ea0f1c4988b9524322e4440792390612119459b843315de058455f838b08ba25444d3955d16b61fdc4a792331436175c1a187af0f6618e45c688ab0fa620f42d1861c82c301145949219172224c45ca8a6509be135419f832f17121da458387110e8a40da06bc045165224c45ca923908ca2cdc2198309078e2c5c1c1845d12a6253c496923301560cfc1978b89160e49443a28b912aca102442c87b714ea48341a840ab86122cdc4988b9508662c5c1c1845d12a624b40498abf15b229641a78b8d0fbe2e444118893078a11241a14045808a02ac59b808f0122035c19c80c481af02ac59b8a65011e00bc00e809115de094452384650b16032c06b8b07061e2e243cd91db05520aac6d440d7812248441808abf0f360c645c440ab82c201145218a3d14722c5c1c18aef079610b4047809103fa2a7c96280d7015528f6017801d02c201141288b1715de29940478a3d153e35dc5348093012237b40e68ef494d3024c04882b72c2e3842521ca4316dd292e3f4956c9487011458b816115de08041048a9f147228f6216809301224b142eb8a3d026e2c1c0f6830d08a6271c5218b94815747fc96280ab172905860b08b89066f0cec91c416194ca05845258337129e24fc2168953125a27dc4878a6923a62e42540c7d31bc129a6047887f171a0e3c5348419162e1f64a39834f0d76088455f833505a929a604782d905ae0884184833506522afc58386bb1447095c1454337885a29bc91c41618ede10b40478091172a288c5088a191256269c8f4816114ea0f3453780c482c310b422a83ad14ca023c19b8b6f14d22e441e78a6f05ae105c0b08b1701d20e0c53ec7df06a129be184833508ba0e2c55f4a69883a1724537433788aa29940478609115a107416c8045066d288e40c842d0122288c4348b070e720ca41804a658126137c532872f10ae471c594885514d22cdc537c093011e071453a83cd1b9529a626f8a650e620ce491c4a65811e02443d487a70195297604983bd07860dcc3e1880a94b30e4c58b8ad90fb20d3a527c7f106cd292e1e48045162d291e58b808f005e0074577825107a23dcca7f8d6e82c32ca41e38b170126023c5c884230fbe20540b04a43929e48cc5794a3d812602447a74a2f856e3de2513c7d92c45288e3a288192ac9287e04996c89437203c435486d88920f122c5c08f23b20b5457743b188921da219bc08f005e))) (q (ReplayFast.packedGroup 6 0x33a815c1b30b2a029c81585d2aed31584aba5767808648d2bb2c04312ee256c2418979240625d48af80672c8a45dca98807eaec70b743b25405908a2144a0257538c224182071c0e31fa95d4641583c2ae9712a4256869109815cee34d84acae3f037c0f85435a282279492f51aba4aa048c08e839b235549aea8f975520570a9493540e381c64084aaa8f7a85bf528411740e3a0421e0407182df286a57d492e902aaaaf1e04157965485bf038c16f95f52045542e10d863285bf038c810878100a611ac4bb897d12ea25e44bf8a93010a256c93492031202592c29c950b05be408c3758e8f2a3e3354b9d42df8086120c31b86352c961f84b57878108d60534a8e853d2e3e020c005806300ca0a9414390231fca1bacacb89cb05be1c62a85c78108d6542caab86eb1d1e547c5bb973b854a1c6441897550af6565c0468f12ae3f0534041827500a6029c1258183068a5b1aaabc5a32e964032a85d6af0f0211ac0a6951d22ee002c8068fe30dd6565c157845b033215ec38c950b0425038e810878101c6555c92e901aaaaf038ca1ac781008625dc9558a9312b6592c24185390c6a50d4ba8901b0c224c347f25435a03646de4788e8e81c71e0402196af2e762a2c28984c701c601cc7f282af2aae46dc31a901d203e5c7c348879512ae07a4129943510121b7ab9dc7810e72168cba596af008625dc4be897f12b649a4480964b090614e431a97632e763f9480e8e8f0c1e5cc45bb8f12ae7725fc480897d24d225dc54996af0f0202442c7973b055e116c4e5965505ba09d4ba988310e32400c37492b4aea7174c0c19752ae77163cbb288311d0e3f8ca8f973b25695d962c797551d595d8e0a68fe52006116c4e581992652082aba5c4e500ce5d2ab9dc2a52e755d861018c28aebf14e4af8575d8312084aba3c08d2e8d52ee2c794baaeb702dc3b257598d2212b249dc52312765822986c2af106e0684986575790f220babaac1b90ba55d4602982c92ea15d4e2e985cd0c12083c0e4913901463d4aba8c1b706ba5d3e091803304a103be07788b2a85b06aca1653918c3e4e4434455558f025552ba6c08d2db126ce4d989bb24bd5d2e0218a032d0625dc4ba8979297e09e44ad915f2406120424196452aea54743f091292c125d264c489c0a93325e4545543d841a0344a4c5435a87a44e41399434ae8f160cacb547186f651c2ba2c445082211a2ba1c8730c2e22baba0c3e113f15cae322972aae7f013c32282ab236d5cf60269234ae771ba438c57398ef6444ab9bc51325120c82b9ac7831406491e9239406a1a30de40f842df85be204c8685733835a05fa4e5c2af13955cc60e89720ae5f06ec2e7572d83e6289aaaad18b009e191415591b12aaa46dab95c6eb236d5ca63be877320ed5c9e3bd8783224d4a3e27486eb251e4a6ab92c32326530724994572386ba5792b90c18925c15c7e0f582fb2535335604881af23b6037c09181e103c63352671c2af19c55c6692a8038add3160cb8c4b019212480c5804b779f6a06ac2ca951f2dd22ddab8ec2c906ba06dc213571b86ba1082080c01302015c660c585b2ae2f009c0d980b323915c5617d81eb22715c4e04685832d3e5c46acb8974ae1f0b2491c4253851e094a97ed69f25fa25d2b86c5950ba509ce34982728bcb07442c485e4ae17037c0d5811cae13037c0d694caae0f06cc2ca817cadab0234b6a55dd8b365772b82d46d09c15c0e2228468ae0306ac505564dac9a593a4ccc1a10c1a59444cc92e0a84f1bdca13542f8b2a50ba4a2c197030e067c7354247848e25129d4c01f27515bfe149835904955bf60a68082adf705fc07293c4ac8f136c39950998e6e591c39a4d97830606740cb8d972132529c75756f98a561552b7bc09d243a1202b7ac2c52de7218439b56f18092530ea618512addf0b14b5f56ed833e4d7ab75c72f09b61732b73c4ef2ae95b9603394beadc71ea428482f70dee4b1ab6ed2c515155b6627396d58b12240ab66c35d1b7736ec125814904ea020ab64c33f04955b1e0a6951d001a03e2b62c8d1240623348af84ed21f21ab4b2256bd8f4a58d21aac29306a95aee2c481d102cd5a1e308860f204959fe2748ee2acf3015c125825104ea00cca658123029214e404192c12c9559c628481e5065202eab33c0df035a599ab35c0df2ccf015c1ae8122a72b167c9ca564f8c1e59c2b18c481248e145ab11c4db0e69584626084aaac0b008c01b824886ab0d5412555dd81be0602ae3d3c50e6956ee2698734ab6b1fd41b355858f861f2433b555982860dfaaa4c91d13f5548e210816d085153a6207824aa84f1a44a1354d18c824a42a64c049258a280aa55c4832937491c6f0549586ba092aa43d23f2d3d2a3e0278a8ea4e70ae4939547589ea52aaa07c18b281d05a60468168a5fb023497e44018fb61002055c31d0155333627a966687c70f8c666546989ca5392a26c03d29a1511e15b94c8a66b4cd4b0d51eb8eea47aa93ac08924e9510601e964e91d300fc4744f8785623e1a8ebc2b123ad509e17b9548a80f01049ac535585824d524f8c79b13e14ffe318924c89ab1aa426a53f18866286a9f2c4f12b092bce21c8af2a7a71ab4b3553bd89f658c29c5c5032b7545363f4914ca5f7064497d525f8d5a497a8dbd1b709054de620696e2a68b015424753278fe2) (q (ReplayFast.packedGroup 6 0x3b8ab2cc0db2cb227bc7c08e75032e4f7ab2cd65913de01247c0863d27be5b740c181871efe529c77a565993de01247c08ded09d648d2ae4c2bd036a4ea48e451618a92154432a83bb0f9d036e06d900e96b75b9c489d15f119921ae3d782e68a4b48cc435425589d21dccae4926081b75fa435383090092036cbd480992cb2095429282f70a162d6c48980bb00be4e247634913afd2036c45c863506121a9c02497a90132596412a89ef1f5a0a5429282f70f3209cc14a847b0972244c3734e3f857a0b9a5adc0db117218d4bf489ef00925ea418486a70132596412a8fad052a14943cc82f72f9622e431a805704e6142c0248099119e25dc54588d3231e23448d8920308f612e4373891301762d6c0c1908521ae255c86a91612a21244e0248099119e25dc54590d7101250da292c04901320c2435397a92cb24372139c07104e5095606d88b90c6a5fa423d850500e6095414a85252d564a6c48987990d225d2c3b286df0286114c71f491380925ea481145a7a21a07947ae452580925ea417b902284ab012406d8099119e25dc54597e900e61414bd489ef08f6095494d8fbf0f321a44ba587650bf63ee212ac2f71f7d036ebf486a706120a9415c8255052a036c4898525131240342d38fe292270ae418482f70a4a262480645258612012457b852512ee3f8c467895b24c2120cbf28e8a8b4f1e64173452595ee25dc46792f108d65f5c024895b0902169c29284830c8625e4901897522be1dcc4f7891281b7095414a82a52fd211ec28280732cd25aac94d80db0f320d0cba5814308bd59a617b80dba046125c05486a70612036a12ac9ef2fd202a4353830904aa0bdc48c8f8484ab5fa405486a70612095448c9669131327bc27280672eca59644c4851125e21c3c1028138acd327bc7bb491993de012423584e90ee65f5c57b951112ee25d44bc88cf12b6457c90192f10906120432185251226036a12ac2b913de3dccbf4807325361414152847b04aa1e64348974b0eca050c229912d05cf11941a1425586121a9cbf480a9092e036c4f78f8481b70124044846b09d25f5c57b951112ee25f44ba8979119e256c4ec920325e249842418481030e190c29280db00ca0b9c4c1854481b701fc03e814b0a8a26044c180db05ce095445942e78ee613a437589bb123259a4a1a874d087a0b9abf5d7cb12b64ed2bf4c095018d48a602484eb2452464c04c57e78b4213821aac2bd06a95f9631a97caac1b0e4cb0657e389ea240abe1d25b2f855f8615b8f7aafbf462404b57dda80615bc25655b18efa56c2a82c0612a095f6e2be85b0afb3191431e8fbaafaf0224b88d71115ed5f561a186df05ba19f4a1a57d3880605fa010c0330042048a8c6c04923194ace95983f0afa35f2c700518d89e24632be7d28d1b3a4f82be6d18925195f2e15e9494af9325dc54997c2a79718d49e557c7af824442be2c4eb2985462627b8061119a23448a89203015a459c8c4807caf731ebc28186912f72567cbdb912caf871bac3b98718af831bac3b98716af731ebcbdc57bfa72a0602ab9d5730a255ef695d926d115949ce0d49272af771694481522980c20124275955125921c3c91454b18a7252c2bdcc5030d2246a4372959f00ee20241bf97b785ea21d43b257b58dce1b943138678a31304ac21d82e3231159660249658a433233c4ad9218af67199432a87ceaf63186c4b254c980e612a2a1ed4c903a250f2b7bc0490b9a174429c81832ded5ebe2ca81b50ba15c261ae9708af5b06bc2ca93f2a5e7186c979570d835e5c32a14c61528515eae91f92f0aebf18d4baf55af8ee613a4ad757a98ee613a4a6153b9801e4ee25adc02716b55e9e26888590ba52e563068b94af4b0aa41588fbcaf4706bca5357a184ea0d1412555d183765742bcfc4e5248916362c1858c930f261c0a8891105155c7e06e971eaf3b11041fe92ba81df03bc03e579b833e083ab6ac4ed2da95e661449168af2f405494d50ff8eea1dfc87f579588f2086c01c46f38de6161c48157938d7231b2a64c187283d46668cc9640a86b13a4bc9498993de0124044846b09ca281c03394c9140648d4a1a864313121c244bb897512f22b84b2484cd22be480c2928912a39f012491a498992b2258c8af88cb228e43e48bb83910452473a489d34f228e45dc1c8825b01e60a2c2a2898912255966272918c88c7118c45746f18de25962bc6c4e7224955f627996d48eaf1d5c3af86dea68f5e34abe9346af271bac3a7572b8ee65caabc8d37d133a5e32bc7c56103924962a1ac043140625dc4ba897912b6457c901964b286a120abc6c5830a8206442d9578b86b2047abc4c6810d7950d6021943500fd5d26b04974924bd5e1e0979140a86b55d424d9177025e50d214ec26305395dfe22182fe81c7038c807517f808605341a581992efe45fa969c189029a0d2c96951b3890646cc38d57858dd62962bc1c52b225e046abc0c6092a4d5dfe00980f8aefb1fcc2aa577b833203eabbcc6c709595dde0a68ed2ae1f06dc1ae970f0066532abbac6eb09de240aa50c6eb09de1332547c04323161914155827d12c62a3c46594a0aee7264cb1351638a7e14ec8b1546f808605349be8541033651babb8c35d036e014c08f8123029200cc04182752e1d5dbe03e807f2edb052413a95f0aed7015c66a40e381c6) (ReplayFast.packedGroup 6 0x4a480f42918dee4dfa094d7f11f96382414880492f9e4a3446688d12b4a480c8d88483130204a402497cf2b4a4a34466915122be23449019003009256841c8806109e257b4b22948522aa04bc12d843b06e24ff4bb9412985225fc470487a500924a3446891b1090618d4be792032b420e4413a95a50a7223340a4806101d211ac04a808909f212cc290961d264254f416082c506520ebc0e2815d1ef609dc115822319e6339c459842f0a4e04a4472553d912a1cda183c34306e60c1a4c0c0e922a2457c3f085a313025d948014981809256841c884f12bda04bcb04953d13015d963d2915100c213e425985210c2a4ff480e4fcb9f96403aa9ec061259202b412b843b12653f2e70482911f95532e162873710ba4f0a679c63506720cd4653961d04560ebc679538da85e476c22596f5077e4aec37d872ea6431e949c6811f075e4806162962aa313136c2e94e5789d2395a8c2c63524013fa6024809911a246c424188cf12ee23348af91512b4a5f14bf795ea9f9701247f44291a03e5fc43d282a505220acc1848e091f96015c14a86612a520934bf49185033a4622948c8952c39462602497df20453f2e152829105665fc47048309033a4f7431a976485230a447f24f2f8d4a1b7a48bc4f52a091ec60c1891685235fa4152804908d60c2414887b10f564c84a658f2f27ba025c29c863511a24d949019291009229e411491891f95532e152804908f6060c0c3819f2a7a015cbe689631196532abe6c4832fe618d4b7a8f60aa7b0a9481388612dea5bbcb2386f927ee19da990c2911c1d1ec6be68291afd25fe413a829105325fc470487b1054a012499095a114f2230c0c18187033e256c24184810c6a14e4a94873710ba3c5406f973325ea0ee4aac953caff35fc470497ed054a5fa418497f927ba29e431a82292ecb4d94bb28fbeaff30a9499097f7833e406a990c7b103764c82699c6151a655bce0c38f62a6435bcc4309320aa7b54a4a9e57f5839a594a990d6ef0ca21974b23932109be13642e98549276d5fce06f8483090218d429c95290e6e05fc201c40302455fc606d9020afdf28bcb6657ed8cc25f2abebc1fb040a5412be8c8430f9d532e02494cb04ea5682be6c0db20655e9e4308734af4337846fc536d8f4a4db2bb2c0492fbd5bce3d296f2aec7218484c574b83ae5212b6cc67d2ec55b369f295ed290a455412f912913ca18e29e3c4470ed14b5e02493c685e30bc496b56ab83765e9aab7c1ad25e94f7e0e49484a5af0bd41bf4cd7a47e560a48cc483090218d429c8918945f45543a093e49233015c15e835d03765d3a06dc0db19ae03048ca896311964ac4353870308f64f7c5008183054a0ae45179261030e2464030928304ea55bc74749199c02370c48c827501060524b848de280df015c014806f25ad4af625984f925e545868ed942f257a5c3266bc0db0182458466b8e4500c24e2476f5679868a5dba66bccd7145e458406d80490132234490195a50a7222e431a9291119a454446a894b13de0c243d990931c8a067403097cd27fa5dbc8889109068a03644398619115e229c22a966b90620fd28b0c0db01824584704966980c246369c48e8ea2c328bc66b80db009202644f78309231a4582b2cc12f28254636024809911a2480cad28539117218d494882950f62463437089ef06121a44704804920463f940ce97dea31b12cc024809913de0c248b0ce090092400c8c4918c99af1c0c024847b08d60a94517916119ae5964b34809727ba3cbc46886350a72480c476929112823a52b34c183030e067c0cb8f19204e3a54b8491db03c2181448c56598e0628bc8b08cd7054a383c03093891d2a59a4b2c827514f159a603093891d2a060c0c3819f29963c6481382932e1243a48ed516181b628bc060829505720a940249161012e4f744688635240623b44a08e8f2cb34f7431a82b92f963f928b0c2a5032e3a3c0cf818703060a548b0956f9fca532e02497cb06ba48e431a80330906532c4b1814911964f828b0c2951c02376c70597d1285e4584b354a2f93de3dea271d56f0515036eb2c919512c6232c95884e301b61c0c23d93df1402060c15282b9211a49840c38a2f1d1a246413a808302925c24788565989c6036c87a5291857a5b324a0c14d1281138e06d84e31402407a914c073051a1a6c9534fe98132233c4bb88cd22a213acbe78989a5b61c260ff95ea89c7036c381804908f60a9415c965924524a44b5596690e1218f43be9195246a4f7cb6e89632362138c0c18187119625e428b82050272020c02f82750176262473081e51d25262648c8fe9294e3c2a48cc05706ba5f2c91c8033043646d40914709854a0ae4b3492912d560c2448c8e950e721c244c4929b201159a60248197029a49849ee88d10c6a480c476894181065e84b634709854a0ae494896ab00921c249ee96dd0306061c81694a71e311c263818cd706ba0a94044846b0c6a1c241aa97cb2cf20a340c181ad286e4bc478c902d2db2233248cd03512322bdc4a08e94a52301242759235203d48a618482dd24525aac17b89192cd23a5412a90349233012448c863d27be4a44b6e8183030e40c4a538f1c9233246481a56ab80923804707863d0efa465491a93df12c2131c0c1819724b6370c38a835d106211942145669809218f49ef9291032e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc0f585fb225a25025dccbf304022f124a0c37f10121b9c45483ab0cce198c423836c8e9b1834878435586aa3a241aa8941201d177e307814d0ee613a437594350e9a10f42ef9615041a08444a7819908b90d56807835509d2010c06d92351b4d0d5680783551d76250612a8d98902708ac11397c089c706645dc435581b634f4021877309d2144c4bb895b090618dc321964b12f2480c4ba95af01b611ac375951d0a7a002c48197f31ac215ec4bc9203029a020c13a863512ee021427182a50e2625040c18199030a363c0aa8d4f06aa58745fb44e3829a1bac4bc920312ee021454986a706121c6440984e3033206146c782bd02aa353c1aa8bd889c75474032814d0106138cb6356ab80e6141415e94c9095a1b1c1aa494da4062532ae1c54b2acf154c9e153e381be476c0d793e32509356631a8d58a9ff00f4bd453a9ae8e25d2953c65d2b8547be33086f90993093410c86a509910aee05e82ba9ab31bac9d442bbb05213bc80782bb1aee5444aa28d5923de440a6acc4ef201e35dca8898290576356432f92ed20353566277900f1aee00f4a8882bb305235649538919220a3edca56c2b72f514a9e01e9105254e423a6acd00f1aee60a415d84730a9e4bb433386530cc652b439c8d58a95b00f4a56956712ee233c9788099033a53faab3c4ef01222bdc5458511212a442c3049001033a14242e692f110422334ab387cea95b3ef49538f9ca873037c0e253a98ee62c5a15dc2bb1fe94a9e15c97a8930f015c15e829506ba261a8f7c49728f53fb623981bb10c2498c2a792ed273213442e94f738cda2b626acc0910376153c97686530cc65aac80094ad2765261e09180332471253601e835d00ae019c87c807d04ea05248f7923892330a5433397ca922b498c9768667097d0aee05e8043305203a41848987078e6064aa289190e0635dc66b982f307e54b415d895b122a592c2418985129a1f8432587bf0a89246648c8d59305e036c7c14d5992323564ad78d7e9233551415e8919287235f466b93a89233010c27789192a225394bb78d7e930f010cc149819130e35dc66b982f2a5a233c04b819d1ee5261eaa2804308f6125c02b89871fda335ca9688cf12b6025cb25819d030e14e47f397ad1e153fb616087391afa0a54330824d0436086435292a6930f010c4c38cd701b654b44678097033a3fb24c3c22101d213bc1848d7f15ee261c4bb897512f2168c30892ab12b6457c9018d6f302e520494c4987aa8a010c3b98af72d0625dc4ba897912b6457c901964b0906451c4c396e6aacf0384c0f4919857a4ea4aa280431232559a9d4c0672a5a256c9d4576f8ee625dcb41895b04ea5f9424155679b6236bc57b82952fd625da48cc0430b4624648d8895b12f254b4c155439852a5fb29d4c35d0086120c24093210c6a14e40c1976f1b3a50027a9c50900ae5bfc1268f5327520864ab39438b07f010c04c88cf2a5960a605e9828af931dcc30888372f92143ac1ec067140660eea70951ca54f1ebc26443558b2a0a549d4824b1ea606d41aa817f254e0bbc1fb86c90685138e1c284e2ac13079405d435586aa4054ae44987a2ee1f8434389872c1154de4bb897512f2240c4ad9536a9a7166c0f294d2b0731ea4961583790c24262a9dd2bf00b6125431a865b0e2a4004a9d5835892e5362c19c8310b7160c6033897712ea25e44ad915f2406120c8a3807f0c6a19f413a86deb05f335c044804f08da019ca6e952d119e256c04c93572c96120c46092030c8e08948af897911665b9c54581318262504ac16c6352dd5590e31a9642a38f16448e3582b95ee36a2c14cd77304f537474752f780ce4bdac12c32f0175608e80086170b9a22b42a388710f9d5f36be685d4b043197c2464a0983a22822c0fc53722be1584b73581d83ca5772c0dc04130296066060900eb02f35bc41b8d78b02b0a148b4496b8d021dc4142863f12d65a22c09c3930515604641b85b8a2ff462c4af88ef0c8a0ad48bf580f8c521c02c06d3c52f4d602e31a92ecb01318fcbe055e7808e579ab55c54f2d554ec633d821f276212b2c03c6290e021f0c33953bfa4c248fcaa34c6da4c23a3a269c4d3277d313e6368c290456313ac02cadb04562bc2c01c04b03320d2c07c5801827615dabffc3f902fd5ff6b2790b4aff73f841598f74846f0d2c11b408783460d2c043809caff34c64be0556781220bccab354d1809e5342ad7d5af23155cae027972aafe734f49be8da29b6f13a42738db69b2b06246ca57ef8312363ab79c19f2de55fa609b93c0a5d710a4a9181c09f034bac7c057df8b861cd284cc049119e256c04b84830902060c84c4cd799ae51a2be9c22b1f755ebe43097ae90bf17bc2b9484d909a217abe7c7c50e0130de61c8c0f0bb630da391c7230b995f362ca81bea6430d74990577391b623748a8895b240625d4241932f0a254c8602b93209e67061c0ce8f32aecb0184a8e54b5a96a05faba7c417024159be2a091049d67065c0ce8eb2ac3b092c9d497d2aa7b0a4c146837ea43f073490f9652a13b06740cf909ca643120c24086350a725d3a975c2b31fd546062418481213318d429c90989f9713942884cf3aace09b41bf41298252587c7044ce790aa5baa094c1291d1d260639b96470f621742472c5810b69149e8c0812286e359bc97584bc8253) (q (ReplayFast.packedGroup 6 0x2ffe039850508ea02445ff4c65978a5ea4b30897512de13a42b085e51a9d2f1657587392f5259844bf890100b201cc28284750ee6024406f80390cf612b45e28d1d1a8e06b48d58c650a96510c0324d47af5259844bb8a93255613a46a38d651b5a364c15a97c89a8f351c6a58d8e9abb0a140414d4baca20ad4c048dae9a8f358cb288d5c9a3b11d403980590122037c01c85050e065e5468e854b0aa61f3c2b9859f028613849ff81809a3b016404880df0ec2506cb33933f253601940c082f32576605c68e4aeb8e725ea4b308977152625d402c854f25da2bac9f186352f82366c6a38d4b1aca0ad46c94d4b8dd65fbcb554d479a960ad46a34d9b8ee61bacbd4966112ee2a4c97686350e2a20c42a78975257e196c80085d30306353cb558da49abf1dcc274873915ee25dc4be895b117601cc28284c119aa12ac02b867d20fe357c6cd95cb050a1af283fc703008648d46b384829a1f061cb55458d8e72163402c80730a0a11d43b984e90122250468796870c3a59844bb88cf25e2061c5e284ad0cf600e406f8f14978b060c02c91ab0a9647142b9814300ca2f140fb8c869a1f1ce402c877309d2153c57593e30a2653fc4bb82b9119e5b7c9784cd580e6141423a809109822ffea64968b2e31195689784ac8b1b1dcc274894101b63fdc06d80730a0a1dcc2c6854909825ff4a6484ab12fa15cc33e89d902864a3a2c6c0db0ee61bac2c686552cc22fce4bb88cf25e2061c78646558c12183cae8907f057253fa2c6c0db2ed61634b278977119e552c7ba458da186511c7d44493a01e018c2c684b124c619542498bf319a92cf60c5877309d21bac5ff9713265207240fe929b00ca0cc459e4cd580e649f428284ab0cfa1dcc27486eb2cc225f44ec943505ba4a6c0e48d4f1b462ffe0c592fc8927018c807858d0caa12c4931976f00e6141425884ab0cfa532493180590ee659844be89d9286a0b7494d81430c3a15cc2a584930d86343a32ac0730a0a12c425586950d1e5324931865517e615bc2b585d70ee613a44a08bff12ee233c978954b030e365c48c8f0097ff1dcc27489412cc21824b7087af08be456c9788877211e235441882b92f8519560398505096212ac33e94c924c601643b996872cc225dc4be88cf13b24bc4a1a818305ba46ac94d854b2c6d163680780630caa2ffc381873919aa2ee46cc927d2cc225dc4ad897501d211ac021858c977359ec0f295dd17724a6c3e4932c99ab3664bd1877309d203a423580430a2625dc4ba895b0b1b592c24186370c8616346a74bff80c6403c32a8af719aa18745ff8d989ea7002c008959697ff5dbc4bf890112fa27644bb895b01d2010cb2595af090614e431a8d611ea6353c048807300ae0a54282877301be1d8499f929b00ca321c19882f30652341c68797d52dfe07f4366837f17fe04ec256533f81be015c0e4901506b2048c09081832845335657b8d9912ee256c074964b2b5e14e46b0805719aa353c7a9c97712b6010c24186430c6e592c23589750b1b02342c695968cab3d4c3b984e91282036c859933f2cf6036c3b9965b12ee233c978954b030e195477d533f81b61dcc274894121665e8cb2d8977119e4bc491cc19d030e3c9a7a9c77309d2250406d8f532ffa25dc46792f12a96061c7fb8f7529f23c327a9c0db0ee65ff44bb88cf25e206747f044618c6a4cfc2e64255857a0952146c8cd2b0509560398505051a48e4b45867b095a0a3491c835d0a0a11d4048856f0ad63d4c97f8599090e583c41084e102b220ac2308254851b01cc282828d0526521ab63c54f25da06ec2c794252766174c314884c95d70164039850508ea02442a792ed037646ac256867b15d55aae8a7957d002a507ab0ec0df07765cca4c3c1a1302119560dd8057052a5f2c15e835d130e195491c85490066213408d842926160cc494d54f9ae12599c8e296aaa90f50dcc12524d86524a6a8adc4651aa3211c43b4bf380e6141425884ab0d1e1a54a64856f08ea024402c80df03ca59c401c9825043e199c7a94bb98a0a11d4048859b03ca577492684e090ef22c4456880910ee0dfa575d19f234200e41bc971f2535095615e971a80c70aec031900f1b3e09547634941a90e543a409c4b115d50d5640993b280cb0ccc94d40639d1e403c3b98355029a09540328155128249f4031819b030a2f140f28d50928309540aa8941029a1dcc27486eb177200fc0a686091b4e587428981e512ee25e46a78a93010a480c0c2808328d60a1429c953b1ac12506039814d0a0a1dcc25894c9095615bc2b586950d1e25045dcc063030a2f140f28d4e92831ebc4a0845f177101968078773029a0d540aa82552f52018c5e2966112f2480c4ba850501220194a8e93b3001600442bd9596978b4a6c1998331178a07e45f9406580e61414381873900ca12b40a188138ae6177e3e594f880cb5ea4b30897924060534041897f12020724108838b12ea547400580112b2e25f44ec867d1b4a0c242ef40638ee659844bf890112f2480c4bb8085152600fc0a6820d04260724218929b06660ca4a8e946b01065b1c5f1806500c60e2c3f1881307ba456abd4c60f1b494ca63b9966112fa25fc48089d9041a4ca4a1a576f8c22183c6d6474d8e9a43cab0ed29b06660cc45dc861717fd2fde316869e97b31fd43e7494188be) (ReplayFast.packedGroup 6 0x36bac4cc4db04b1625e30a989589f614828e5c7ef239506962a081a485f70bec89c58938b3e167495058918a5e14b40bf4a69859e29a2b10d719032a5882c47d5a12b4f230c4ad9406937b26f44ef4955ab4e1e22494c3cf08ba2554494588d8d7208acba051d184ae0c2c8e84cf18732293a41fc83f0f6e21021f7c39906fd0fa6363919e87af0f5c1e883eb07d2315a1ebc3d718920fbc67843d787b20f5c6284cef87d60f64677588b89fe1482bbdc14d2ef5484e3ec921328e556ae1e583e507ba33c27c3c37506fa05626c1d0952b563e1c6c15889951653b49fe564fa7fa53b4b27516b808245aac43c27d30e30a247dd4eaf833e065c7574fcf85523f3a139c28f04e55b5623696d4a1ff1e0487f57278f025c9ab94c7812e514b3604992ccab3b1df4ace533583564cd28f5c4f723d5196632c9870b0db02fcc36546781be519ab7cc439076950962cb9424a4031ea490056bd8fd25be2a19c2c12d792a061c98a80827f04fca1940af89e202ba998c643266150ae049942aa73311cc9cc48d7811a235a040c03f010151ae01f946aaa5b335ca96549780ae525aa36c4db28d962169978482b10714fc9c856cb84fa00f49e8914911a2003cb6558818a964a82bfec4e52ffa48c2b66d15122be5b32c3fc0df0356166c0e4817ab0fb01b4439850727471da43b182dd0cfa4e8ac3dd1532a1d5dd62369774b0f30a9499f54c58092531290fc977243e25d2c3bd24702c561d6020827d00fd124e3288492933b120c4ce85b4b0e70154a1a5871843661be34b976eb07f5854c1f586d817a038aad1c27d2b4561ae308803f029a5422c34c51329c24f82bdcc4b12f71619e06d80e2b0cb26bc00d9434a2b709f48ad550989ca5422c31c7cd0ce561861668730b0bf0aac119585da41e0bf2c2dcb0722d9616602a8abeab271bacac958578f9a1f142ac4b89896a2e22c2ac54f30a70164b19585189662e22c27c4b524c551e627b94788e531ca4a22584d894e612eacf91c2b093486caf64fa18ee21a0437584ef0e9d3e1e7c38fa0b08f113c1824d67a08a41842a08e9c8c7b359c31e86411ad15a86b509166a8c3066ca3058458a9e2ddac21c595035e173ac20c75b04de2fdac18d2b12a1958762cf961cb05f065c8f692608807100c81e582b83660b1c8ff58298c6a586ac10d61b23fe1cb42e940ef807e03ba9ddd61b0e5e14e49dd581f8d2e4ce2c0cc6290ce5604629584a89db3166c04984751db160261678114affb1dec8a889752d3d487e47a9151243d5fcea7b93b2ae5f1854b9757ef8a9614dabf6c01b00ee467c2484ce38dd61dd467157eb8eea272aa47c5970b32136c28388730f1e57143988763109e523abf2c08f268a4c3e9878daea61b18443c0969f12ee4aac549930cafab0b3cbe4c8572b895f168a596b2af8718644b257c18c2a163c43081bb0ba15eb6310870710224dbaa31c1b12d394c26135862f0d4140e60e694848e37026c46a88d324b6463c984871a880706ec06f8403285d332e3f494629367187c4d94c5398a60ab41548f9898a740e41598f8887c7332c1f18c5318920f2c6254c5387ba0f446294fcf85663f3abd5c05706ba0942bb7c6f90c654d2e09e816b02164d2aa5fc06709ca52fc0b152238b1e4d2491189569b5f11ccaa64d419a8236bc0cb8ee49a83066c0cf8d40876b20641da576b8cda5cce02d824cae372154ae25719832a025ab55c193055a0272b4ac061039a503c0029504ac2b1394a8845338a6604fc073553f80a654fa537c06114dd572e37b8ffeaa8355048a354478efa011c15b9447098e530aac5c0730a0a12aa0b2c8f502c9561e27592c8a9f3141c96354c985820a54330824a983b03d460e54b7abea53b499954878dee5532a21d615129d50d632f84b10921508e35b97c4a837215c16853e380b6093a944d2890a2d4cfe02493dd0132060cac3532d808660c2994c65f0e5d49e63c19278a5fb52f418f528f8a1a033a93ec4e52b15471618480cca2b71e04b41512f807e2fc63c182892d052ebe5d781ff03ee31625d7cbf103f62eba83fd4bd13953bf601e877d2985366e04a8d62846f012c11b4705a55613ac04586110316160cb4f84cd0e0a16d26cbc4eb039a4b6c8a8897511b64aac030808b0c22062c2c1940f2d3e16d400a87050999364e4ba96609acb52dc4664d638a1a031a6afc8cf12b6232c9ab4d4b896260826a3c18725e2347646789771515319617b850b0dee1e4c3b34c5d98ba0f546294bf3859e029a5e2c0d3281d2ee608e839b02452cf616282950cc25af420d824a95d74f0c42d8736928301cc28284750122532425592550d2a5a522c6c2bd10c25af2249c65d276d095614a82c10cc25af412586e710b60762031c255201e018c15d8d9f0ee613a44a08493200a00f43b984e90dd6153c97686350a2652b44bb88cf15264bc438a818710625c3448a8efc8927036c7f842559aee1634249900f00c62bac59e85d70ee613a439c8941007a144ca568977119e4bc40c181871b2e529c12a8f00967b1dcc27486eb0a9e4bb42c786350a2625dc4678a930e2a20c42e9818325e12bae3b984e90e061ce44a080db15d62ee479e8513030e5eaa575c0db0ee613a4bd18bf30a2516362498063201e16346af8aeb0c3a36945e28aeb18ca5ea40398505095a19f46d18b3d1a9d))) (q (ReplayFast.packedGroup 6 0x19c03f86b1228d2aee305857d157562668c7897b1bc1560628389593132560256ec53915b92726158915d1392274c8a892b122ea0004b2059478bce0b744328768b28b0aac13e9926b2871304b314a9f80c213ac0218a9eb283037c0d580512a5d64fe29885f50b4164f6a4294ed148510de40a8436b2770e7c131829ab27302dc06251f9816e47e2c9bc6752c3564d6144968482cb57a40ed858901a6059446d558192b246c4ac0993392f218247e5592f81c264bac98c56b095964be02b81bb06ba152409158c789f6165c27053f789b64fdca1d57ad8c2e631ab51c7db2f5956660249598a66f1de414496a2a63b010c98e4b8580c22e1298ed3372b41355e66f8d57196501de03b869b0955143e98e850e8b83142c2e0559984b25662c96c7ef0a5a1562c95c63526fd236603095a111b245d2c94c6913099649e3ba96a2b24b1df455345c18b8e17042e59304b2471bdc3c996ee95f7153457d592180ce2c1c03f591f896a1242c8ec059092a5094a0b591b898257eabf1c6f70c3a4b1e283878f258d5d8604597e2a50f5d845e84d238fbe0f841a747b7873a1fac94383ae8a8b1edc3de8544942f028c0e349938bc210fc6918a1b1326285a0ecc7eb03b164660b680b703dd645e0b6923cb22b1fac1ce836aab830514ae043c188120f02c89d3d70cda4dcca7b85cb1675644629c9828b21f0474090835d038917162e28554b21b1bac27b8972b2170a5412559098c321482c83d15314dd584603985052c2149de01e92768d93141403995fb0d9212b28c9d1932519641601e9798b2074a348a5915cad430b8427b96a0b20312bc2af58ff89ce530ac7ec9af003612c499e86ff091e124429592a0a3a3010c03084eb0e1e144caa898692d0a25d412b839122a2474405698fb921663e621d812b1265505e3349416b1e7018409c581988e611e426c86770cf21e84c79522d830e3c52242c049245a121238fc71f303163de4178b8c9adb35b46bb58f5833e065c74858f388e61ccc33c58f1a3125afac77d1ff14d2056a904c0a7018925164a29208b1db0ac47eb58eb8316066c73158e99fae0aac7be586989d661a2bd2c4dd09ae00e26c5c5950b22039a6b6d7a51ad9356e6c582851ab556ee2a08e689b5b36b40c38f5ea413482469e5237ab76588c3014437886e48dac73c5dd087e286ac72c3db126162de52d8a67150e29fc3eb8a9a808b29dc022803894c329845318038adbf1c34c5b87869b2b1e8439b4c778fae1f7463b4d6f8616365254dc7fd15362bca6a4cd6f031206746a44d6fadbe35ba7b1cf6331c7068484a4f63a12a06247b158e184361f3ac6fc0e30199632e7f081a11fed5cee22281f0ac1b01dc281973aa96b086412651f789ae173a7b0c18b1bb9365612b960c9aa7095cc0983930fae47da691c5e12c4d348689686e69a2f345c6ca8d529a2f061c0ce8f3098e731c4798818b213531c60d081891ec1309e6398c71184e1abc6144c718d7631c2639cc2b18ea1ac46394cbd998607b265dc635197a32ea661d4b502f132f635c86b5159532ee5668b9d0d6e2e3a5acccbb1986348c65e8d208b5f16bc2d68b589a2332cc3568d16996332c4c6586b11a21632e6578cb18d521adc65850b186724a1a38dc2b9106e1c6a821c441077d044e089904f0ee6410a089c7810eea42c2082c1130209099613298cab08f098c05b9846ad2f0e94b4b8152adf324fcb7c58ddaad612b2c6dc1db29dd60c650194d72bd9492ec1889a0934b075c2be84eb0c22236c4bb89a50162492cb4f58d98c324c52bfcd7f915ed1c8ea7b87232c35635e2c781b90a9e185c2e758d5ae3e4fa2c69c0611509245e0eb8916b1a3454c9fe56c5ad8a4f72c67c4f12bda61f42b084db26914e8e03684f127454c1ea87819f260d633637b81b30b2a0b1c3c9926528ee1cca382c4eb039a503c056801511b645444ba870499e313ac4ac91b122a2457c4bc94852bda176c288423f847e33c2c65c261007163263ea86b50ffd631e2c788552c52174429c8183242163163c8852084731e8411c58c384c60c12be8d2ff2bc21f3c3fb8250a30702442859182ad87215499454d58c225354a724ad1ad862b446f154658fb251cca3289f485bf01044908923120a480c16f423984724f14427865d0e6d08e639887330cba1944be84231808201ea003c239000e08c2c38d8c330e23e42c61c28504fa41b2c60cf6903ae37a293dd27b216d5f9e2a9961aa3831f0c8e0462b8c56087a68fc7cd0f921682660c037043e1f343e486312fcd32fe3e687c50aa932f63588cbe997732ec68f8cbd0d56330268fc6b90d66347a4aac9550ffd32ee35d86af0d6a32eac5fc6cf242d62f639f98b8894b495401c84a5028a15dac5dc745317321a43c498b793c22852534c1b714d162d61de83bf01be167ca15549d86f20dcc14d4b8580862e12a0bc473291a505a0f3c59b2a2e50b40f39463293962ce9d382cd0cda4dcc28e95c2b1635234a94568f8c225a3c53a57698bfe457cbb458af8c1262b6a4294ed1f9549fe2cd95dd2ade49fa9a8c03d26a24f92c55c6f70a0e4ecac54c7690ec609bc350552f92b654bac53c0592869565e0c398a69b27565c6c958a7a44e2334aff58a583a2061c8f695feb14713449cc58a180da6222c4fd7f92cc16276a7b961aaa13019ca84589ba5c6) (q (ReplayFast.packedGroup 6 0x5d8e16797628fc71f8ccb758c788ee631ac9cc38b32a9604e35d9812b1b30cc4c9c56d7858a5b5a8fcc33323f1619e286986699df0f94677572f8b1e5cbac62c4fb31b147560248482886f0f6c21b43d987b24752c3ec4fd31895c2e028970ab08f0cbcc23427385f209cab1bc5312c6d01de2818076a9031314a40543d830e50f2057c03d015d5c4e278987cad8f1404b6353318ee65c4a6cdc6eb266109560548d9a810f1e9412a40718566021a037c07100dd5f761bb97dcb0cf1c0cc3357898eee5e228f3c03f23cd52b602394ac8de713cc37952d380824b4aa50c46d29415bee26d96fab17f11e423a98beb3cf11e423a86a715961a845cc438593462b04558822d155d0d3e55b8b0515ce2c4c1c2834e9a9b11cc23b81190b8e3532ccdc47308ee1fa42ae4d8d89b2135c22098f693ab11cc23b89d4965b477459646cb88f211d45a786cb156935363fb855c9467666c58980f1146534ee69d818d1b1a063c6a64d3b9d52398c0c98d3ab3cb2e040fd8aa8b3c71fbc23984770aa92a5e54680f7152d678623c8473044e08a458f8b930cf31fd433c59df88f211cc3f38678b3bb11e423986710cf21b54b0253c788864f1acedc70d15e160163f78122997711cc7fa471397161c4c5cf4b0f99762c3a1afc47908e600dc011815b0ce20d7c1244b1988f211d43aa8cc4934760141138229163119264d186488b8b1fbc2e254bda97a0c92ce3cb990d6a2e1a565d9c715962e7240ec81d1719348e1c18d22b3a7674c5a659d98d662d4acebc5a914e567563f38676b3a71aac5a94acb8d662b2ace8cb530d762ad258dcacb04562c6ace7c4e52dca144ace6c1d727f1298e539851b14c5672e2c19774b3931deca614a2fa2a2457c51759c78d5e1ac456659c584ce1a92ce1c31b062e2d4436b8aca91d31504474552f91b654bc46e4b0f97162b0435d8b8e95c7670c57183d1161d670e1e583c915b50fae1f58adb163e0f6458643ebb3862b7c1f58b2cb3870f441ea8afc8a2b184428a59c18ede18d498059bf85122362cded3330562454c946588f8fae1ff262ec285311d1d36b43874c98af31741e483e118ad579e0d195e6b377024c2ca93d4a957010ca5559b980c24fe26c8c5731db215d269fcd91033a06840cc8d3eb36f66548f28762b297652c5014dc99b924bdc6eb53518d024d42cdac5992ce963461448ccc9a271df4aa0487bb2d21242351c6a10d4618b443d85070ed134466888d12a3331dd415896a105c200048cc557bb1a24982957c03f0a8255ea420c4b126791eee1c592af33590d964fa89a7130627ec4db876f0e1a1ad4458884110720e5c1e387bb0a8a192c074822106c90c161b98375016e65cc18285d70e725892200c2290e261f6c35c833713f627d44db89a70c961eec20059b388860cc495b59b1872a03c43ec972c9d5f0b248ff4d899046218a69bcd37033636226c8ceaf243e3642959d583055a4acac9dc0c10575288e2968554925f1f4c400434f8fbe089c1a7892f14450cb6196993ab1f763ec14559af8b5220facd6c31d08b905b60b683c490bf050c42f49bd8d5226f2852c72d214966ae2e591beb35305b422583c0847f106411f5917880a645acd3c6b5045a27e2cd2c42f08b9668e35d91f088170e5c2058468aabf08ac35c87d507260534aaf49bd8e8213544de878894470c2c51159a18b1e1742b96d72d06a1667ea0184aca83b507405d599d870e29f2ccdc0f701e628aacccca4d14ae08ac53b58eb928a0b3cc3698eb1d7a061479e4d99adb63662ccbcaab2e0566563b1826f0ed1664e3368730a43f066c0d08d389353011c1598098934b4c2435084790071179e2be84eb011618444d295890e7a1cec05889a90bcd1456275921f0a29515637b878d0ec5273e2a489cea5874ccc17084f728a9465e3d092c28f731e84421872e8c9f116c0ce91968c9b19343dc864e985f0f54617599189ba460acc7c19d1e5566360249640b1c32184c70580d859660329fbd3f7231146a68d4933d003646aacc5d2ed325e4bfac78c5931042174ac70d6bf27ee63c2bd5c84b10ba4dcc336854b31c25eaacc4c35d059610a2cc3c78d2a9d66162a39705a0025c128e3d1c72c454b069608db28f471e8c27c84b30a4145be330916eb30759048a99174b3030aa4a61597fa9ee4ca2cbec5910b264a84246854d32f95b2e15496cab2fb134426d90010d1e18cc01484aab2f725dc1529098b2f31e4caa759778d2e542acbad0010a8e4b8c9d94d9590ae3652cb9c37706e607d2cb8c1b3017e07bacb7c0f706a12a6e3eb85d9153565b61b9837702da07c2cb5c86131e15d3eba7811c880701642a7840289bb164426e84d1092565a6a4698aaad3b06dcb4e5223a4461732cb3c397073e093acb1c4d9059e658c39957ab85965eaa909c38924256596421884f1719658e425885d17191c56265871498b3116c3088c58a947010ca514c8ba93a35ea1b3c36707320e5c645596184fa010446c5763837a5d8acafc05103566576ca780ccb2b706c416191feb2b30de41b982a0933b1ccc39888310c6a26729e5c04910c25afc39782a5279558de2fb9636b027095c1899812b2af097c3a59128b2ab095c188828ab2a70f14211595189d602b4a768a74aa734aac26695390b69653e16380a6aec315f4bb0594d8b3605eaca5c0433293) (ReplayFast.packedGroup 6 0x2d343f991b50cee0904399429d88ea11e490b8b4f0e1a13548998b0304420a72121ca31165e2d545a98b5109b214e416c89fb13ea27844958b7f1622090c5a6872f0e1a0fb435a910e87db2d4423c84750d4e1b7469299fb16061ce418a87868487008c01a87f504862894ada974f30310cde19b888916ad0cde19b889516a90cde09684cf09b202acc5f88650ec62d445a7873f10621b545a6872f048b1c3488940ab825a2d443048475156a02ac5a9833716aa228c4448b2f16ae0e2c18e880f0866091434e99ff169e1cfc358825b317a556c8768fcb142628544bb890f13c2256c145918b0f0d09160558b53066e2d544518b2f11122d5c219880f156a04b45a8831d07160914cd6894f246649444348b030e7e5b7c5a74245825a2d4455a833716aa02ac5a988a3165e22245ab880f086620141f68b1110121a9c18e860909b200dc011802b099e00d423a83c707ca0f9c1d78b9715ca298412280a3169a1b8438696df0ed22c0c3a298bb1b7a5e7c87743ed871611cc23b87df07c266b43dd89530b4624b42aa83510a822d1a19bc0ab112a2d4a055cab5025a1fec05586e7169a0fb419b8b5488032c4412797d2866f2d44441833716ae1a744f9925f169d0fb65a6812d16a21aec26c883115021c3439789ff23d20fb44488b2f311a1004cf38b1115ca2c8c1ff926c87db2d445ab869d33fe2d3c39f912681572ad40968b5101560fb459789df113a27dc5408b5487db04b45a88ab50d761fec26b8477006a11d40558b2f113a22445aa8b570fa62a0440789f313ea48cc4d3925116060cc422183ed0a1a18642b88b4908fa2b942e28a95016e0c140f784692e8a5ffa2e2c43f0bc2286a23ec71106321e2a1f6c44306622d540968b51006e008c015803507da20ec381871101c6033c57280a308fa29843f9955d168d11f623c84730ce21b9417e869306010fb65aa812d09b200dc011802b006a0f1c2348397019a033c58880e307da1ccc0518a6081572ad41c9812d16a21aec23c8477063a02ac5aa87ed11062d5c219830d13fe47a422e99650f9e21141e387ed08fa2c4433c8d8915ca0f2c591447d878e1fb41e483dd16462b943968d88861b1ffc3eb85c5168d02ae22a83930ff62d4423c8037004611dc015803510622a0445489f513fe24ac8f499e7164620a48ee8bd90fe62c445a383e10156668c3f1843115ca298454a8405199104b61868ab50d96227c5a988a5113222345978b5516ae0e3c407812d33d611f4581412d8fa604b4509447d8866203c23b847527e221a42eb87390ae2611c5a485e115290c3644f8b5308fa0c34359889916a91ace44f8b53169a1f5423b8475114a223419b8b2f16ae27cc188880f137248cc58193f11632175c5a785710c3e4f4c5a48563117d0c363b7889916aa1f4c452888d165e2d5c1888317101e10cc5818ae516321cac5a786790d662c4418683e128ca5d044f9973f24661bac434447d913e2d4c1c9847d11322d543e988a5111a2cbc5ab8433100227fc8f4845d07ca0f845728b110e5619e223ec89f16a62d3423e86b90b8a2d5235cc393006e008c0158035114a223419b8b2f16ae27fcc46843323d22c4422e8d4d07ce298223ec89f16a62d3435c87d50726147c3b78037004600ac01a8b4708fa200c4f989ff246647a444c8b55114a22345978b570802203c9f8843315ca21a422e833b09e60f9c82d94c314c2028c6c34ac38d4e11e423a87ed171e2b0a56bc7f10f9d2abe1ee8ade824f0f244e3908d212a253c3b981268abb157451388010fae2c4a224c3bf1ada112457c8aaf15e22b9c4ae8ad70d72354a2e5c47908ee211c2e54b31966217645a24ad395122b4a850c023006a4282d01c47908ee172e3e784d7006a208c422817f1179171623984770b89157608887ef08e611dc2e5855c997b0c0c8a04ac388f211dc5618b0f0d3a1fb48f0469d88f211d4cff869c9573111409b8cbc95132ae42ee8a88a1ff5c9c82e90ff21f95c9eb93972920e968067dd8fbf0d023eb255cc5d70bb267cc55c547f8bae17742ec8aa933e62daa92fc9b90e7e497a9e4c47308ee1fdc2aa4679848a19e25ccd9d515052e5e26c872f28fe1cca565c04927910d7e20884d90e660d7a561cacb15862e5c35d8b98b2df65bc5658ac2b3ff136401180310056133c01a847533fb66544d28762971f485c5c759d5806e008c0158035008a1c3453d467988f211cc33c4bd988f211dc5ec596d8be665b2ce3c77b33a92e3e5c78b970d562e2a5c7d9c70d521abc5c759d581c6044c82646d58daa6752cfdc47908ea6712cfcc37706fa0a82cfbc4d708ee133c23a857133eb15d40a18602b3e711dc23a81430af167c626b80352e060602cf7c39510012c763ef87d3163967b62d49100b3d71d2cab2520b806a135c0bf8037004600ac1ea920b14c167a65be8b1514e6482c90959d589b211e423999d50fce09043998670b3b71c4c57e99db15e91c4e38987110e1e2e4a548c741224d0f565a98b2316220f549094a8d95220f545464b6d8bb62db2cf3c38b085a0f3ccd656df8d4e11e423a8cc50d8a1ce45a696df10d1677621683cf08b9675623c847333a965becf38acb0d762e5ac5dc43d31755dee11099e08b1b00fcbbd40878b1a021a038c04b00e136362238d8cb2ab1f9ccee47b98df61ee290fc19f243d)))) (q (q (ReplayFast.packedGroup 6 0xe2c5918b4f33ba096cb698952848708fc08b80f101562cbc5a888b116aa11e401b802308ee11d45a6870d0fb6090c55a838b0d6e419c1228b4f1a4a2c0c2178929164647743f58805080109165a68b51156a1adc26c84cf0cfa187c12d86e1121a08a4572832916061d9c5484243822e2d545a8870d047e03c405588b1317e2d3c3549067065e2c0c26a87411372276c3c3423f822e03c40558b2f16a222c45aa84cf0a42136423c847706120c7418a8ab5160662fc36a8451169e2d34397870d0d52038cc61886f0f9e2014887411781e22cbc055887f16a6133c290847908ee2074cb288470fe22b0c588829d28e627fc8f483c9138e4254846955513f103c6078889b01e202ac2678521022e6594c6f411781e20c241a08331067a2d445818ab504ae5e745918435110a2d5c3a288192aca46b417440f196aa03c4447888b16a22d4c08b8331067a0c0c55a894313ee2a0208bc11701e211dc23a823f10e615c211fcb55015603c4267888f0a42045c11f8b030486222c5a98b5108ea11e46928b4f0d5e111c26c847705fe0df413185790dca21c487f87cf0e5e1ccccb187f506be56e41fc920a848711d4223847708d20ddc1ba857910e60bfa11fc11701e2222c4478b51088e136426782dd047e11a41ba839f048665bc55a86e5169e1d9c18982d8848711e423b847506ee0dd42bc88730d4908fe5aa80f111162d4c3e9888f16a2133c0558521088e2d2c26c83c7047e28c4cf7824313ea1ccc57289a70e220c3c82f8611107d08fe08b813b226d045e5aa80f111162d4c4478b51099e02ac290844708f211d408b8b4f1a4a091411f8ab5150227cc49f8303019e033495b996301c50c0e581833908ca2b941ec829da4da2c8a122c47508f234945818b551116223c5a8844709b228c414e8ab50626091419c873315aa2b92122cb5133a22d545a987d333de27d44d384cf0a422d2c26b847520ca416c12283750c1e5d4c479922320c50a765aa888b16a61f4ccf789f5134e133c4478521088e2d2c19e839f0489045e5aa80f1111602ac5a58b530fa6223c5a884cf0a42111c35787fd13ea269c08b833d073e08fc518824596a22d5426c8469078e090c3998ae50e2220fc30890f684870f1c01b8023005600d42058411162266c4530423f867a136495b80cd019e038c1678732822f03c44458b53111e2d44357867d01562d2c26785210dca045c096c60f21e9045e33e8b5501e2222c44786e516a61f4c0558b4b16a21abc3fe89f5134e27cc1818b49099e148426b910910e617fc9858a31222243d409786110ee6159c3de883881e32d540558b4b09ae008c2678b57101e03c455a99f70bfa2d242ec8117169e04b45a988a733b21f4c1a087fd13e648cccf585c514362bcc5818a9508562c8c1829919016e11a41fc9208825b2d3c5ab8b4b0bb2136426788a116a21d8c39f910c822f2d5c5a599f71692176426b84cf0bfa2d5426c811711422d4434e86c5169a1cbc386910a822f2d5c5a58b490bb22d544078b53114e0e4c58c892f160627cc21e852481e32d545ab80ab169609d40788b5111421b2ccfb8b530fa62d242ec812d142627dc4c7892f0ffa289ccf7836f33a62c4451895b3144a045c5a3412d901e67ac2e2962516062a5439c984681e32d5c5aa80ab09b2133c3b788a7317e1b545a78763169a1cbc39f8244815704b4055833716a603c45ab823f071e0e541c48b2f14622c4444e89d5226e2d545a3813b026e2d244c98a94847f2d4c5a88b57053a00dc011802b006a08fc597833d113a0e7c5aa87d3101e1ffc4f989f5127e48cc4d392511606110c23483c7107a20ec3888ae508160fe42088b2307aa298421c8191076d08fe5a98b5116ae0a7423c847708aa22a418689f313fe26e449f91e9048608fc591882306a22b5c5884351847e2c8c41183c716ae136401b80230056133c01a83df07ba298457285c9143242943b48b03169a67eccab8b4e847f0f241e58b11047e2b92121c43308ba0c5418d8b0315ca28641da8b2281e304b45a880ab066e2d4c14e8037004600ac01a888311222d5459787d3071e1ffc4f989f513fe24fc49591e906a2090c1bb837307320e945888a3107c266740fe80f1152a29842f9996d03e22c8c0ae8815085a0eda1a8c309066a0cbc5728b0307ca669214ec47908ea1a9c3579217169d090e0968b5101560cdc5a98891165e136423c84cf08ea090c14e9217138a2d3c13186af0ece2c0c18a82d98e8241da14ec0ab04860cdc5a9812d16a22244597838f11062d543e9847908ee1a9c3ff89ff23d20a7416c86610cba0a6c8ee826316462c0c18a99dc85b304b45a880ab066e2d4c4418b5511222cbc3e9838f0d4e1ffc4fa892b053a0d444d389fb13c211d416c8ae507ca0c6c41f90590f164cb4a3443518e061c4457282d9848219e4b4b8b1101d20f841a8429d96a61f4c1c786a70ffe27ec4f083ed16a1090e19b8b53025a2d440558891165e0e3c4418b550fa628c41218b47053a1a9c3ff89fb13c20b641f6cb4d0e1a0fb216cc33716a604b44418b550fa62244597838f0d4e1ffc4ff91e913ea269c4f9893f0c1211e423b87f323ba2c8c40a83cf1262677421683b7107607f4ce193470e062b9433c83d4853b2d543e98b5109b211e42398475242e2d3c35787ff13e627ec4dc89b7053a) (q (ReplayFast.packedGroup 6 0xdc01581c71a7e299c5318a7b14fe29ac0228a2114ae1ad4182c12f070e03d44c5860d1db5045e07883a5015608fc3f788530fe21fb428e996509b211e423984cf08ea052425e8305022e0ed47c383c101825fc419a8d9f1a621b7c8bb8b070d490f0642982d6876b0f04011823f0fda1fc401b8251074a65943f7885301e20c1408b87c3006a05547c381232d360e1422483b48783008c11f87ed0fe200dc12883a532ca1fbc4298305022e5fc47f28da91ac2268c15a86452945045e01b8023006a02fc06181551f0e57dc7da81230782028c1e48251212a40ecb4d82fd022d08fe1d280f10156146c28e823f103a22ba11fc0ab09b2135c239803106e20e9407880ab0a362214cfb851d32ca136423c84cf08ea08fc0c1841507be35dcbf893dd0c6a0fb414e98d92e061da41ba839f1e5d0fb6024809711a2480c46a894b0156484429c93dd0c6a0e94cb297f10a36135c44284cf33ee17f422a883108ea442c86b909120c64e1ca6e806705620fd47dc96791db90f7e26b84cf33ee17f426c8475017e030c0518ccf053a442c86b90911c86418c9d182af221a0f563ba8af4860b0e94055851b09ae221426799f70bfa65941d0930b2bee11a414e80c307d908fe1d280f101561a9c28d8885047e0c141d280ab0a36135c44284cf33ee17f41ea829d26160f7c23c802308ee00d4cf1811d240e211c1d443d589ae11e423b80351b4a02fc0618847171a333c848884502f61002182d9f7150e298c53585d9171a208c42299e3316d08fe1d280ab0a36135c44284cf33ee17f428e9965047e0c145438a6314f629ac9ee870f0bb2442a182c0953406135c01a83fd10b205fcb70423f812a1a9c2e583a501e202ac28d95a50a7247dc26b8885099e67dc2fe845510622a1c5318a7f14d629442ec8a9b0672104c831910125664242078c897047e0e9444a84cf1126148421b887f0fca135ccfb85fd07aa55b40788305207642442288b3115a6105c18e8ba088a32dec59a831d1579105e5448b310bb20c745b4430589ae00d420b817f0fca133c290956d33ee17f42008a8714c60c1451a8a6a880306840c48f5481e31f941d28895099e224c290956d32ca10d421b8417006e0ed407887b6876b659401b8023049e0ed420043d5908a0f5221cca331cd206247564437874a659418483d5086e2034061887f082e1f9428684d7099e225444988450a425fc440599f70d4e1b342fe847d08a22dec5938b73087262f223ec4d7099e67dc2fe8b8308a3368c21ec60d1b4910de1d284d909ae11cc01884cf112a224c40483710a410a8619e82a0886b11e423986d30ce1105e41183d488030e141e48f9c87db5fc46d243e794f629341898a5487c329cc51b820316690f7e4228b8c87bb39dc22d8e7887b32c3c52b8a7b14fe2934ccc8a5528e647d4c0943d58fca2e321e5c30931bd0f265718b21155e2c321dbcaed162a2af48f88b7c876b1074b0543a994663ab40d08eda874b02ac1cac47308ea12e21c9cb1b17150e3e26b84cf10e217f21b7cb9f16860c74567435f8cc21ee21a8c4d9099e25149678d3e866f2a0c528871114f50c360d88bf2860b293452f831d14f5049e0938ba28607104401180350246135c2e983f902fe0f1c239921328e60e244f989f5127e24ac4d382d90fc628ccc758b2516c62ae421b8a9685b3296c5338a830a8224c207bcae715f22b6c52880f724250a7614e8b8316da2ab214ec29d153a176454c429d8bba17845b24245836e155a121cacd24262ac211fc47908ee211a0b6cb7103f62a820abc20314ed054e23984772ef9049e5ce871115f1045eaed895c81e3105cb0540ab81562d2c078811702a6049c0ab888116aa2cbc5a9838f006e008c0158035040e08045308a9508a624bc4ff91e933ba2c8c414816c82af2cbc5a5812716a60e3c01b8023005600d44558207040208245308a9514624c9ccd48b110aba2c8c8fd89c6824f2cbc443812716ad054e08b80f10156055c44380ab01e2045c0ab8b2f1696220411f8245006e008c0158035040e08045308a95022204dc0a98ab50622090a122cb5316aa2cbc1c78b4b168e16a4af189f51306269c22d91430a8a03a40aa423f965e08fc5a54243a3f22c0a0abcb2f16962d5c0938b531156116c0ab823f841228c20abcb4b16ae135c23c8477099e11d40ab8b47244217f45a485d9108e42420abc38f006e008c01580352bc6081c4f98a6104022a54cd496f91645049e01b8023005600d44498b55024e0f1c1f283e707c20f3c5728a6116222c8c9278a3103fe645c54a412791262d540938a11134e203c01b8023005600d48a18b47040e08041048a61152a28c41d4813702ad049e9f898e70bae176454a99f31691045e0788b2f01562d2c26c84cf16a2045c4578127063a0c5455a8b03317e1d8cc2382011529049e0558b4b01e22cbc5a88117115a22bc3f28b570866133c290847908ee659442387cf101a208c5918127162200dc011802b006a081c1048a61249e28c208bc0f101562d2c59784d908f200dc0118477005600d408b8b55116208fc12187030e5e1b543f38ab523ba1f3c1c58b23101a0f3ccee8951134e20eccd7883f0fbe2d1c2d185ad1622666c08c8a60848708fc07880ab165e045c4588b5508f211cc23b82430daa1f9c33899df156a477435386c50442) (ReplayFast.packedGroup 6 0x2e6c56799f7174a17f43b186d3163e093ca3f873f172608ac7e440f7815603dc093c51d072903de02287fb053a229c2238b9f006213642398023006a03cc58f87d9071203dc2ab815301d21cbc5c998c90d6a27d4909892b078e0d4c110822b045a2b3c57e833d073e44c495b93c081ef0114018829d170202ac0798b1f072a143423b84750b4603dc5b585710bae289c4d5861281ef00c429c80ab09ae0a7402285d1030648442d18b8101e62c7c1ca850d07121f645cf880113fa26b430985d70bb62aa4cb880f7159e0cf41cf98d91b0e5d14585830f15f903de0228031053a03cc58f83890fb220044fd89e1122202ac1ca850d173e1aecc6c930b1616010c52283133026557c3c58789044e1cf48d940f389ae4de42e893c8806300c444883ed07be1a9c0188045024e0f2407b80f316c62d8453387d30ffa27d44d398e5164a0fdc93640f380620f7c1f083ed070e011426b85cd060a111c11f8127079203dc76d86a708f211dc2a180f3150629fc53d988f13ea0d944d38a770fea47748f983c705b103ce0798a41147e623c52289f5134e290423c84770fba0d9451d98e50fea477451640f7824e00c42238387060a08fc02284d70b9a03dc1e38edb0752299c5198a2101ea295a07bc3df07c20fb41c3804509ae1734182812701ee00c4223823f0d4e3b6c8478a3314ce29fc63b830314ad03de353804509b2008c39980a701ee368cc769104824f011426b85cd2036011426b85cd0062111c1c38305047e0d4401b8319081a0f1c1ef83ed01560f8409386a700460e840f986d704a20cb21d0c04516c62e8c58f854124250c661f68387008a0f8426b85cd0062111c182823f06a211a41cb839f06310d3e88290610f0243c218cd605008a136439984d70b9a0ed418c81f3220a423c8bf8eda86332bf4cf08ace83e7011426c873309ae17340f98b5f15ce1c4418c41f386e220dc0f94305824e0e1c0188447004600d41d092b702aa0564182812306c22e344379470860b0fb405583a107be0e1c02283e109b200c422392b702aa0c143998159078e049c26b85cd0d4e060c0db840d28e221bc5c687f90cca18d436b8d6d27ba0edc57e8ae70b52368a093c3870062111c011802b099e049c95b8155060a4c2c05d9209036e0312182c023006a102c2088122824f11e4018847707be0c1426c83e1008a1cbc32e91dd01561b5c09384d70b9a0e1c2238035047e102c1a8817f00460d3c4a28bf307510d3e2398a6707ce359a182c127008a0f8426b85cd070e02ac1ef8031088e0c1411f840b069e0d462088a16869f011426b85cd069e0ebc5c08a45040a2a0a1a7cedb14662a0c5338a2133aa295c36b80f507ce3a7a19bca3f0e1a28ea182c127070e00c4223823f054a011426b85cd06e244145b195a5075e028c6d44127808a0f8426b85cd070e00c422384d90e6608fc093837120ce2d7c573830f1609049e1ea83870062111c02283e109ae17341f684d907fa08fc39980ab07be1a9c01199db024e1b5c18287d30ffa27d44d3834f081a2f640538351066d0d3e1f6804507c2049c3e983df0156676c36b84d70b9a0e1c3539605069e07ccc74893101ee0fec56f43d5808a0f8426b85cd07da00c41c384d907fa1ccc05583df0d4e111c267903b212a11a4ced8127072e0e7c36383052c0a0d3c0f987672bb60f5484f43fd888e0f1c93692dd07d50e1e1f683df0d4e00c402284d7067a0cc419c838707fa22442e68465074a030cbf898171b510ff61828ba287db222c01843e1911e00c21efc47308ea12f405541f38b5215045be8b15144e0e240f98a7c87930ebc5b18a830b562e021d7c5af33ae299a1c3c4d906820ce4399431996be2b9c55b831920cd08fe0118035024208fc96e4371acde3b82182cacf16c62c2c57e977b0fae35ba018c031053b02ac08bc51b072900c60558031072903c61bb9310806303c4022851d114e135c2e684d908e600c41b88045022e08fc1d1803700461b4c36d880523fa08fc02284d909ae00dc011824f076a0e141fc98f6847f008c01a9280822f136426b8473004600d423a8155097a20145c6882f07ee0fec09140f1808a135c28e88a709b211cc23b802b099e11d407895f92bee66cc98584bd0bfa0a7495b80bb0d4e1b4c19c80c302521cd4ced8db481e3011426b85cd0a3a229c1d180f1022e071c0e180c333e211042344117874600dc011803502421fac5cb83af086a3634234833d216103c602288a70746136401b8023006a04740ec80f1088a11a419e833901864834caa8251070a5fc4ced8d6881e300d4011811d09ae05ec07881d9087103c65248a2103fe298a022c035047e1fc43f7802308ea11dc02295f902420e94055851b33ee15d40a1837b110a2144429851d09ae03c40e197bd030103c601a802302420ea452483e103fe2882022c0f1074a02ac11f87ef10a2214c3f88473004600d423a81170242011425e86a7070e028c1d48a6314fe29ac5108a57060a299a1c3c035047e1fc43f78023022e048442887ed006e09441c383b59cfa51bc7db4387804608fc3f687f1006e09441d28045018600d43f78117024202ac28d885332ca0e141c38c8b076a19141e0c14d1dc10ed65b8820916710e1e5158a29045a28ea022c035047e1fc43f78023022e048407883a50156214442987ed0a3a))) (q (ReplayFast.packedGroup 6 0x1b1c3b284372002220c2e944378b9e549495695bd200103be020897712ea25e44ad92030906120403f822301dd063e0c78164886b022c272846d12ee25d44bc895b22a2457c9019155228e52043a38902870b008c033897512f209641fe920309a21d7403f8275070910b616394fc883312fcbf2441792ea25e48af92033291103625f9344880318d456c43fd80ce45448af95d32db2451a1fdd54104be5a0cc34839131f50fe6354914687ef21cccdb4387870e50ca1f6c0430a1a25dc4ba895b22be120c8a384b92309021e163951f0972021a1f5c4e5260255cc50199cf2a825a0c30f87e112f2096c901890d072245da1f3c053058e1e949aa82952cae47ba1f0c58f2a410f7ea8f854f037252cc97643d9854a5c6a1eac2d12a510f2603384e508da280cb41930112ee09d431a9502876f498c2a781b925da628cc1043b5a60255cc3f09390875f13942368af70dd654da1d4d61b0a7247fc39a818330650e962418a2f12b104be2728a03260255ccaa0897512f21f8430f825b22be480c32593912dce45dc4d8812f19790e86a708de0873306a487d439580461bdc285809133224e3a093c12b024d0e4e3bb8aa6871f210c9c0438b859a4e9ca7e84be870f142c3c686f705ee0b0414a8769070b22141a1436f849a092c10d87f70f9d0d9601180df00b200e21a9d26d115d0d461e383c307c50cde3fb839906d50cb620c8a4e80e318243d488550c1e01c4b1487f31fea195c32f854730461f3c23388711016229a080cb331e7501c631a88550f5242d433686570cd23ee480080470b9a174429c854f29ee060c76e96ef012e4244468834b00e223b4080431990aa260415296f7267e136cc95430fa3fe4de4b0d4305a0c2030c6d143038df24ecc65f41f9975e08040fe81f917690bae3f9901685cf160c672423b8372547c0478595026d07d6258958b0d1e25020a0d31b0b6104de01180df00a250b40bd946703ea65cc09b8141279e08ec08d41038dd61dd496140fd8206001407e42d980da13c4a07800527f502e601181af0b2a037ca3b946723b60144a1585d1017217c414ed9732fd207d2145d16110c25c32138c41305ad09ae011826b04e200e2122c6c523c908b6272822d140508fe0f8941c83e713c4b46948522aa075449b415789f212bc25497ed094d049e21d8936822f1df492e4111b10e41cc14482851f25043ec0d90cc81ef1dfc49240aba28e244c9464045807a48ec04d4037807a648201ac19f339900c60e181c101461082015c06d2c9e075c2f34023997602ac08b80230062011401580ab11621b6c1ef40238062011401184d901ee1cbc81040238046055c1ef812710120562011c157006a11d41ef8045024e11dcafc880501ee04dc5c6802317262d9c5508b5d006e045c444899316ad00de07b8b5d16ce01145c984d716e20e3c2e685db33d900d61ef8045024e201426b847308ee15542ad8111053a1742011c645008a00ac1ef8127100a00c45c68157026e11d423b95f9029203dcced84d708f200dc01180350156045c456838f0b9a47740c08155047e07cc051810f049e3edc6b08fb91dfe1834c52423f8062011411f99e482af00c402283df0056049c402847708ea055c2b88b8d10e222b430c83a482af03dc018804507be00ac09388050d4e055c5a18acf06de29145c98b6b07161914097824505162444473847908ee10cc2168b2d174909160228acf024e0f7c12d82d91735055e07b8031066e055c386803100562cfc05583950a3608245bd415781ee00c4022871333b600ac59c8b8b15822d9c18e812f048a2c2419488b91b0e028c0ab424580560f7c0938805006203dc5c58ac116720c745c684cf08ea0b744f582450e822e1c16cc6cd0155091621782570716437417581fd2951090e2728fcb045b535c24d41278062049a113d0eb1cb24484c5090fc83e700c407b8045173105b6021986882a7013473a40f787be03dc36880aa824f11cc23a80ab0972011401580ab0a3622c207bc04507be02ac01586d3022e22c2079c06d150900ae0158031824e02aa015c04501ee0a740558153114e111c018853909ae11cc01184cf006a11d407981f30f861fcc11385d10aae046c850839524423e1c985850d097a17fc43e822d054a0ce4ad292b707f200accea816d047f1c345bd81fb154900ae1e386a709ae00d40bd80230236052407485d109b21cbc453802b05365c746d88db50c1a67a2015c7390d4e2c7401b80230056133c23a824f0eae090c05d823f07261e144ef89dd13ee269c540883b102a2caa11fcfaf1f863c146fe8e552d2908b626b803502f613643978037004600ac267825133b608b4b4d92090eae02ea116c33d06620b9c7b183d8844f1364022803103e61fcc397829d01e6054c45384470a72060c908822733b608b419e833105ce425493683ea845b089c1168da908e6008c08a8244845b008c01b825108d20e7c1c28fbc844f0ce4208960a83e70114018829d01e603dc0a988a7088e14e426b847908e611dc8ee85550ab650bc2e881bb0372060c9088b8d10e2363c6d28d4f07d6074419c89cd1519054e14e8031008a136426b847308ee1fa44458d8d0aaa156c2e881bb035e4b945c640f7853a00c402284d909ae00dc01184cf170203dc5d187e9074622845cf80ab229a292c445880b01e6) (q (ReplayFast.packedGroup 6 0x75403698890c220104ad093e1050207dca0848bf9d063c14a8c8fc691433b0c7a195192189194632887be913b1c04270489b906e4a62328cf7b0ca2226605e8e08912714e44c348918356223e06f94670cf1223605e8df48fd702f472347bf8fd63edc03684e5220a62242948a0315ee57ac3b78609220e440428388732e26136c9a486030ac20724aba921b2909159e30195590bf914a603698890082022c272897512f245448af920322aa5a34b3291472aea568412f8281127a270c4ca85670f7e14a4bba86889117053448b4869a4620b8483f47eb9f6e1fac4344887a9a6070a440d61b2fce4c8a434c50d10d2480c4bc834f140521a68b5906090bb116cbae4851857640da425c067008654248a3807f2a62120a41ec0bd1bf920a6a5481ff31e50fee0368af70ee625d4aa8915107f652123f5c0bd1c8115fe88f82bb1c9d11ce02195092c9610d6a059626870b11cc80d8d77086a0e143c9850d085a12e43f584e5105251a221ac57f1f7620f427294e5017a391421a91108aff0b1c27287a5109615fc02a865f23fe125439b8803830614e4401457f8f4a02f4163857e90971e9441fc4e50a1a11eca3484b9105325e4901806700864ebc4144385858e4d9431a8fbb107e1e4caa787ed106202f437b808f28d21fac020838512ee47fc32b92ab030620545ca8e52907f51a402792c48fd71e4c163954f106202f437b808f0c221434033946912ee25e495592032a3a20bc02083851b8e29a4caf87ea907b0b1c05e861109ca019ca3480412a1225dc4ba8979029a05440a592ab22a2457c901957500fe09dc41c91ff030620ecb329889282120ee0c182c709ca11b42868dd332be379c04685830f5254e241cc50d1c523b04a79995f1e8115fe30884e508da019ca34897712ea25e48a8915f240655d4a8e882f0082542403f8151029609dc701808b32a26224b3281f7127a54e44ca857f0acd20be2868df31cf653cccaf8efa905325dc4ba895b22be120c8c2849a9043053476d48158a0e1acc4064229809e56848bb822b0452082410283f4901f45448af8a2f22aa5a349f295ed04be54d23f1c04300ce13944bb897512f2256c8af92032c96120caba91772a3a191cb2c44b7945e2302239c473096e406c3f1808f0c22139428688291f7612fc40788150abe4d1441094e50cd214e4296897712f21564955920314d216cc0d0916b207520a63c686f709ca20a402a865f29fa4ca424a82cf106214e47f281a129a920a67d287fd2089208e16e95be896f11cc80d84b720361f8e3f18d608fff1e8499447e38ffa361a3efcf071f923a1459b995e896f1ffc25b86518ffa3f5225bc4e529ca25e49018977255618447df8f8f1f4a019ca8e97fd00aa197c73e8df5092a29a429c8fe52dd2068477f935f166e3ee2239c7e30ca24a3cbea927d08f614342398fbb096e013c83287df1dbd11ce3c6946912ee256c95586f70a1a20842bd86111fca010c0d0847290431c4406646518fc619446d147bb8d1a5dba328d103011e1bdc3dd8a69059e661c9b0885d109618d4328880d2d0e3f2c4bb895b0906013c0268e7e8f771e3437b8fb720c2423c22d82a722da09f41f688c91f9649a4b4387bb063d1f8e3f190270fff1ffc83247d78fae44623f1c7e328d220763d083ed92f2480c23d806700864ebc1f647e39f6e41843f195f5220d20562bd857d31561ff4839480fa0961ff485e480d8a0e45ec270480390625352400c14d2a111ffe7dd87fda8d253848b547eb8fd616d42bd858309c2141c5ca8de48fd706847b047df9f761bdc3ef94690fc725e4901916c8fbf0a7c7dd8a6930e2426c8b69683054e230c3b794a3191a256c31a80a309021cbc610853918e21f6eb858fb50736293a3ebc1c9039a54647b247d380ce54248a3807f02a2187c12d93910ef624323dec08d298104c609888b28f770b74a7c47b990c21cba3dbc2c126e619b42a394f70e6a21241b7478b81c25fba3c4c2cb2f561cd23aec6b30b41008e01193968e83008cc78473f80465c1239ec02319e51c4e01195c083cf008c0f342658046099209ac0230269041601181048e23008c8c144a580461292372c02331691b5e01193f48dab008ca4344938046124a123c023048d1b2e01193b68d73008c3ae41078046041a359c02310411a76011954c8cf3008ca1546718046525a332c02322e5138601184e08073008c01c465d8f02530a2f3c4e50bce0a94a6295a5248a4cfc2f9c76f0a721824c1645e7a13225dc5018fcb0ede18244c044dd92b64752168c2d10e610f56011878d230613741ea45e18efa451223fd57f08fd177640683be8b9709ac35045c593c64e0a2e0d3a915ed149627585248b6306cc072952a8b5f1534331961a8b5b498c21b84be8b57198c1b64579a36264ca2aec4e52316191402795810ede4c022aac6f70f1e5c4a2a1d3432649149691894ed2be51366cb4961a89af14e455d44d58046460c23a85910b265174a4f44d1905a0f0a267c57d0c1616d223ed4f708f31e849bf447780464afc28580910922123c32d85c115f6661223ac0230dee460c3c684dd26fd11ce24185b50c6a4dda21bc4372a3d1196033858f12ae185c9a481c90ac202b490d957488a30b0c08a444992ce357c4b644398f4a31943468394886f1e640dc92ed24c6153c19486630ca6) (ReplayFast.packedGroup 6 0x539482699c712ee25d44bc897f2a824aac8af920312021a1caba951d1d865a7459b8f63212a3d0c970885d2dd2072c0e784348aff019c284809109ca11b428682cd07ce19844ae876f0e621ba44f294e512ee25e43de92032a3a15fc7a2877b1e3d2796860877b208d257633080670a120244272846d0a2e25dc4bc92032a3a3fdc2648f3b0aff079c74444c9a5564f5c0c187bd0b061ba42da883116750a3e14785d704421324308895c8993143488e812f05761dec836428f8a1a257430486110992143423d85d704421394021812f0ede0a3a264c0a90afe038a147c06700a6142416686610e6254a437c84c904ea0a5c147807f286e5da4460495d8bae08844a3cfcb12f2480c4ba915f12ee256c021892d025e592c241853f0fa510e60a68d3c87ab1bdc3c6843907aa1c4249fc30910951fae307804d27c207fc0a59485282661223dcc0910da90f561ea92a70f711b4629c96288a5335dc1c2c3850a521b444fb84368af351440a6819906963d5c2aec1b3175910de2ae86d10af23dec4f58947008225743f58e431c2a183c21b893e92bb019c88489e513f91fae285894713e62a2c4bc92030fd602f44ae49f3817a418a4f5ce23017a27ea2bcc6d10aba15e44f589ff13e50ede04783b693ff01b44ff910b221e5d2c46e920322d6547483384371dc127fe036847522125d2c46e920313fb1434a8e84bf24c63b7a4f9c06d216a42e4ba588dd240645aca8e90451d760b1ca8f49eb9f763e9423a8fbc8fd716bc02a808f0372153c97691ab0e82194c9509001275511d62868475085a03322bcc55d0da227ac4f9850d0af2391426a910e8af327cc2bc95070fd515e62bc910b20ce27948b545798a1a15e24f9d0b91c4611d485b46d193e61b424fdc947208927ce27284648da3226436847bf817a388a368c55d13e63dec047894720ca411470a97e500aa16bcc4d8547092a1b4436388732eb6255a2aec7bf0aba27de0369889203915763df89f30aba3dea4f9c08f0daa4082446c08f0daa3ef23dfc9f3111a3eecaaa87be911b14344469555113227da4fcc5070b1e023c34e86ff0372273ca9249f793ee3852446c88d0a1a27dc6fa49f5939e49aa4f9c9eb13e6168c39c89f51262183c88449f788ea038a4fac7390b4624c43078e4308ea442a4f9c08f0daa61b472349eb9f763ef423a8df493cb480ca4c49e391d64b4a4f0ce9b1e3e23dc82449d58c1e56549779730939b389c47b8dde938b3e0c36a8f7e825f010c0979682907b0b1c41e463b8a1a637c2bcc475019914a61c285790c76408c3b989c50a5227324e2d02313aa18ec3b9850d128e60f44ee89c51b9a0aec74e49dd9c460aec82249d5a04618ec4e6c773307a3e9473e89c5aa3e4bb41528d588c7718ecad78f7a87f71494ad7804307f518ee4e28fbf0c8a20a431d49c58e0661b472449b9a382603c4a849478082456a026c04d00da54740a688c3118204e4b0c895b2d9a56b22bcc229204112de026852500da547425b83ea87db01b4414951d153e2304b66964a84530e141f682290af214341d282c72a3e05544a395073056269e76f94511eb1251e25c806d1d7642dca8e814d0f4a23045178bf48fc702a40664579874a4444a8390ba874b02a42f94229870a0fb403698890152168c2bc85f3058e269c3f183a51f96280c31a876f145e1cdcb7a88c1128e20c41148fe4934f168c7dd892d232e18d441445f38a1a03322bcc5a31f7e44444d3863b0af220a431a85f3058e465a1d2c04f074a1ffa31dc06d3112013cc568fcb0486074c4bb897512b645448af848109064554af6863b1363097c8a089e50d110fb61f690209327021496949538a1a391c889881d8576038a3ffc4e5009e4c021f6c3ed103a264c16782c710aa14347f289b11372257446492691fea268c4a987ff20c926e67fa92632a0212fa4d8d0bb2222254c3d096c2903b264c16782c70be721542d185f303723f94a5d89a7136225f493489a3103a41924d8ca8b2bea418a4d3c9310c1e44324c9c855134e1ea439b86352a3e14344d889930576388ca838e449363019c2868139029a26ae77182bb1b99269ea8f88550be6269cc0480551fe9269e42a951f0be625747f288c924d2264c7ea89a38ef609f4b524993a17644444c5c65f232d17ce020895d1186480c4ad89792c96120c7e585f314052576033916b2a3a3a724a9c725313915e63288579125d0fb67dd87a110aa0fb47d2865f32fe586a1f6c50d07da37d47df95f505763e3a4a8c08f129f163c28484e092871c9c9fb493faa1224de0a68dc29263010403384e52a12090c7e5814d12ee25d44bc87e312b6457c90196dd2c9655d403f86472e9124be43082cf301206f401d9180925b019c27280431f96090ca84897712ea05344ad915f2c96120c24c87e12829194643081bd334114a62948a02870b0e143288d768ed711b427286112b2a25dc2be897512de23d4986818b2e8e07443b596ba914353ccca881c9114124ae0368611219a49f4c56988929e63bcc0e491252a323dba494c06d0c223eac93e98ad311253cc0e488be922304dc8ff4237802608da3dfcfdb017a383a328c7bf12221942492d95b0199244eba594572ca124464798f7a921f39ec77d95191f5123cea34897522a245548af914704be1394aba8979240625dc9558aa303a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb741d282bf0f320a54c85830f06851b66b2b81b108e6088403680a931121394a728979240618444a3951d0db111ce239911b00da62242aa91148a1f166437f84e084bf1bdc9eb866d26e6200c59d41b18362383cb2b8e468363097c30884e50e2a06c488786f70e220b349eb9373332615ec0c185390ede143a0d8c50b0cce586c29c861109ca53944bb92ab2dd225e490192cb2cae019ca8e883b212a3abc0db81b11ce120eeb0d85390c22023c0d085b30af6138437f88811dc11c5612f80bd09ca53944bb92ab0c220e2c38882cd27ae15ec0c185b5106257121c5c50d01c642e212fc25f1c9e595c726425f84be1434239838b223511ceb2b9104860f23ac594425f84be61b485f425f84421c44b2b82cd217a24b4307948f222900ae07190be800714a4001802b1ac6097c183847300da440c30887050e2a1dccb30897725562a4c78c9463075e3faa41cd83d1cdd2076c1e8ea28e2b13947b6946321464c3483b953f035661ac778447389ca11b472d8e4d0ee64cc4308969f1bce25dca3192ab152638741d7c7153222261a183ce0f00da409c38283070c2259844ba9151290a07240458977294215ec4bc920300da1c141d7951707f6547476043af875e3d02183c61100da432c41c8f6d24fa62b4c448ef10392275c891425f89ca143412f86672bbe14e418384730c2253944bb8975255645444c3915505ba033415f829510d63f92239c06d0116441c3b98af72aa225dc4ba82e1294245442bd9039290a0724239983d1d2111cea8a95171e450c1e33395df0a7213942868e410c2253944bb92ab130e5ba41838773103a03347f2995b307a36fa183cdeb124a387a12fc30704be0fec7fa43b5b07a3a2212fc307076a01b4382824380da090c7a29469154662244bc81c9218e480c2cd951d2a2e3b12121c61100da51a412198ad311225dc4ba81d303aa256c8a8915f22aa57b412f8472876b0c1c88383fb1fed0c1e7208e131c061394308966112f2480c4ba915f12ee256c955846d266249f46e1861100ce592caeb853902925dc4b858ddd2902226a015c5290006358c01583b5060e20ec8938e5900da53ccbfe8f6b20ea54fc0d5946930763bba41dc50d0cda527a183c61109ca143433383072c3614e4a72897712f24aac90196e907ce20ec03697fd1fba5454a8e8e9690771434033951d1baa2076a8a80cc87cf1394a728979240639747b780672a3a6544c448ef30392546489243b58056440c2869105060f199c02982cd27ae0334a8a87a52866532414a8b3d240e4814a5a8306805714341f388a10056089c30882210a1a4f5c4439469019a62844bb8e2924fa20ea015c46d076a207449590c5005638aa495c4e508da49f4a34897522a2457c708808b00da53ccca8988922aa4f947b481c91dda1d1ca25951691430f9c45083b51c9a628488a48a1a22e62847274839a196396c93e94f31de206ac7b6481d925639721dac50d07691f4e4ae8e9887cf175c110850d00ce0f9c3089469128e25e4901951d0db20ed441c46d9914238aa1f3c3e7220515fe39b884f27850f9e2869105076b0f9c066411380de5e52001c529022635dc80d83b500061394236806728d225dc4bc92ab2406547481193310afe59447f294631e2515fe05e9063261a424475781b728c639b2001c7030c2211b4286806728d225dc4bc92ab240654742bf87730dd620747fc96512b12000ca849683029209d4744970f1fc115fea348979240625d48af897712b61c0c30882211ffe1326286893f01c50ed61da901b0a1a1a1c033946912f2480ca8e90210cce577c29c93d70db2060c55d8e92876b406c1da861104421394236850d00ce51a44bb8979240654743e9857f110e132431a8ffb13cb010cb6e44c9a7ae132474a81ab1e31221e4a390c28fa720747fe457f89ca51a40338979240654744bb92ab0c22088423682cd27ae19840c184c90fa615fc5ca47d3928e3cfc0d58ebe876b18441108887017a51a44ba915f228e25e4901897725561844110850d13d64f5c0c1935f172a27943ee90cb00860ed43e994aa876b010c272968304b60ed24f2c06728d225e4901951d0cc2279477149eb81c643324f2d46912ee1844272846d27ae13244aec1ab1eb9221e4a390c6886b25dc4ba843512f11b669eb82cd0cce577c94b97e70a961b6221ac95b051f457c901884a822714a46bb828f022602f4b9484e508da1434501983d12ee4aac5498435110e1844a4f86350e2a25747788eb12662518c737495dad3a2cdc4ae4715906e1c5444d495d89ca11b485193311e61221eb94850d223a41b477286eb2d3a2b6484d8635055e2c5a21ac0bd0e0661b444390bc8227044c33395df0a72019c80d861128d225dc4bc92ab24065ba44c3951d1fca518cb4e8e68822702f4286870330da044c21a983d110f1c0cc3684e508da221c7628e9b26624c3473194631d51221e381986d09ca11b4b4e8b37110e4cc4793930d1e3d221e827930d210510d6381986d1fed0a3e14784350a1a3fec343d4d9206510d621a86110c1242cc33395df220a0b349eb82391b2a152c2958886886b019c284809109ca10d433395df0a721a1c88294e512ee25e495592032dd254747ad81e71dc11a1e27282cd27ae060c80d94d50aff20c43d09634886b019c2eb84e50a1a15fc86690bf0576) (q (ReplayFast.packedGroup 6 0x1844a728979240611ce2868497053e12ec239878327d63e6422d8289194e32cc4528cac88e74fac7c443e787ce1ffc3eb877d08e51f5e1f387d72051212e93496a4907f1df43c1906e905f40a4a718f7c8faf1ffc1f383f70b1a0144047850d092e1f5cca781ab105e3dcc7fb482f89ca143424b882f15b220fc42595cd2071212e780981b109520fe3bb883f10973d94780804132d20a146668f5e907f40e446e920327d63df2417cf3d1f4e20a602081cd050a336a3ebc58d0a1a125c4148f7307ce1ffc4178a6900da1394aa198890a2625f44ba926922a2521481c87d7107e41ac36b8f22907f3df47f3827f2d4920be3c1906090530f9c1fb8ff68fff0f9c3b543fd8af613821f3c06d0aaa550c1fe80a907ee1634272850d092e1ffc1d282bf0c225394c4494f312ee25d49558a9322be57b42b0882915b247fcb4e81ab07ce1df43c5c3af1fc90f9e04783e71ed20fec97f85970f1520a6a79953f03563c323ffc55507fa01b41fb858d01d213942868497074a23cc30894e531126544a798977039222fc9558a93121e1df456c83af1fca0b0c0db98ee8fbf25e490193ea8bbb538c82643fd80da02a41fb858d09ca143424b85552a860ff49eb81ab019a5394c4494f312ea105c7b98242882f1bdc3c993ef04b2141c79f43fd80da550c054805101d2023c286849707fa653c0d5988929e623cc41787df1e0665a456c43fd87fa3e3c1fe808f00da550c28684971fa23f7c56c8aa7008265a420b85dc87fb01b4aa180510a1a125c18487832b3625d48a883fd014e0a943ff8f7515b22056144872b101f12fc6ab47ff8f062a9a1fec06d01d206acc44903907f91f4e0369543223e3f0ca0386410ffe33c43b79581222d1dae2c690268aab025424b800287fb1f4c2aa8f1687ef0254272849700065d9c3268095092e000c1fb84e52dca5514545911f222e21cc1fe986d1c9d0ff627296e51f96673c3b7804300ce20a41fe88c1265d1a96bc58d1487ef163404a84e5092e1a94001864d0e0a0b1c05e99cf2dca55143b78a8b1ca2392c37b93650a0e0fda382c095092e000ca5f8fd68c9b025424b864d00051a962868497012a1394054806d0006657cc4495430c9a033416386a51eca010cbb990388d4b4d9431a85551ebe0734a54468580a26572326c4e52dca53922eecde11fb1163604a84970d4e000a24dd3292fce126a287c60b1c85126e28388150d1a51f21fdc5070a1d03562cc84e0809b014cb57804d0cce4bb406a82bf052a642c12694b503b2086c35286df0ede0fea1a6cdd7207239ca06ac04d0cce4bb40aa96af2bbe14e4110850d32260334976847b01aa0d343b983fbb07a3a3a1a6cee3307a1e0483443078a12582206ad095060e06cc06a81991dc1035684a9113060e165403384e51dc20534a8e8bb711862304326808522be26dc2c680fd0936034406a834d0d0a47240bf893503c61772183cf5b1d2e04be033803f029a0c1ca8e404d80a6143438282bf017a547cb568087025e1dac0268fff0ee60ed2026c3fb009a3a623b5c0bd057e547c6e1983d0ee63922097c76b025e3b0ca288f42825f01b4c44830904421394097880f11821faebb28ee08ed7254c71547058a1a1324376c0cd0a1a038c7fa46d99d863d0c47b90c489930b3421ac661232d0e1e3ce913e851f0cc445741b185965252001c529000606c4147850d0152031a147c529000606c46be828f28d214a400181b11a6214a400181b1051e0e1c26489772556184421a82f7052a1e643338e3f2bbe224c7f244c992f2480c4ba915f12ee256c3088739044213942648d2f00ce547442591771a4e4c3437681491a5a5c2469444c992f2480c4ba915f12ee0884381895b0c221ce42648d70870f14a400181b11a6214a400181b1086a0e1c6d444358a52000c0d8928e861f24b4021964b10521f843f5428f8a52000c6d181b1a03606c421a806d0e0a0a3c78c9469154662244bc81c9205a480c2cd951d2a2e3a52147c6d9057e10d480d8053011e13943cc8295051e199ca8a961b321619d4187836f29ca0d0c29689750d720ff2147c6d90f320c2480d81b1086a01b438282212a7e20fc3b5891310d606ac147986b1d110a3e308873924fa51a4749897512f25604147486b80da1c14789483fa8c65a74786927d1cc11dae3cc883f1fc110d680d81b10db210d405e8e0f057e47fc0c180bd0c22139433395152c3614e4a72926729aa25dc46580672a3a20dc9558dc52dd2656c6df4435817a088439c83090c22380c21a94688db3406c0d886d909ca53944bc92030ed613947ed80672a3a4c3474a969d1fd51dae27294e512f2480c4bb92ab0c22199cb0d85392dd2261c3b587811e12518c81d476b8ed620eca318e8700ce547241dd83d1cc11daeb4e8fe48ddb1394a72897522be25dc4ad88f525561844236818b0b061ef4b74876b0b6a1bb437787070906000400284992ca6072c8b146d98db206c2401c50d31bd1c560718dc28db31c0c28698df1fe911ce036988909ca144c4ba9151204a40e4a42987f1e29089e0219684836313940d884730db2089c12f910e844f1b640d884730c2202a42868715219249f411398ad29e63bbc0e495191ed51c5636c81b108e64f5c03694f331123c6436b81ab1dd649f486146d9836211cc27286d90cce53944ba915122aa) (ReplayFast.packedGroup 6 0x143406682cd27ae1c44b2e87dc830b125c18485c505da0254272850d070a1a9c3c194bf05121f6425d829f196606141f3945b0f1e3d120c2c50d0612125c04a838505121a9c14f84bb297e0bb43fe8801301206f401d8c212f320614762480185120c24353829f1002420ca2d8ea890030c2422d8189194e308450680a3179232340a682a71cf51ff624b8095070a1e0c3c78cb28fbf023c36a96571bce62847b343e787ce398a3eec6f72fbe1c42292c2ed1d2e1494b2b8e948fb352fc85c45258a4a3a623ebd2e309c11c16a718e7e8b8b406c1a6c2ed012a125c1a680030b8a1c143be87bf85da20ea382c72b1ce1171617685c5017a53cc3958dc28d13538c73a43f985da3b821a6c5c507f20bb404a84e5092e1a2405e800329ca25d48a880670e5655146df8705069a622420b47059cbe23cc6df46898b8a0254272846d092e1a2405e800329ca53cc4bb89790e0a480c36046898b8a0fe417680bd29e61cac6e345c58b8a3f5210bc21713861a22382c58325561ef437487048f171df43bb90788e5700fc30888008b8b155489785c48e3b1fd4b0d4705a7ae4dcc33681830a724d9c59d467f85da3a222f8c2ed1d390fe604a8497000619342f8813905da39ac33f903911ba4544901896912ea652a09cd9cf00ce54740a688c10272457c1fc467f817a373a2f8c64d0e0917161768e8e8b1b01b42e243e79cbe61dc73742ed85da06e402883e70be21144a9f80b887cf0bb40dc8095092e0f9c2c6953f0a52538c7bd458d8b1a0bb41f3867f0dea143424b89151fa11bd624b80950a52538c7b843e787ce0bb40dc809509ca125c38e80bd2a7e14a478d8e11289e237490186f48e3b0f9c2c68fdc8cff019c1f382ed2a3e06e404a850d092e11ecc6f80432a7e0cd429486a7339e12ec0ad8cb10cfa451c4b3896d12b6232cc4245f19faa1636176951f054a06e404a850d092e16343c0955312fa25e493492030be224541f3850d06121bb22f8c4970612143429486a705120a7c0418327040612fc610458d8b1a0f9c176850d092e17c448a8ffc8be3125c2c683e705da025428685290d4e51ec85c4007a2d6230c464890524d222ec003458d87ce0bb4c3681b9011e1634b4e867f0b2a08ec06f91db03ce51dc2f885d08cff0f9cc368e0905da0f9c047806d0a4a622433f8781140625dc4ba8a9322a240e478e8f170d3a141c1fd858f0dd227d233fc2ed1e3640dc81781cd315e27e22c6cf7b0442125c04a84e530ee0e121f3c2ed0b1a0f9c0dc8051329e0edc7e843e78b1a0f9c17681b900a24f5cc04951f054a025424b8529310e19fc9f581b927ae0edc7ba467f8f06232493496551fc9163617681b927ae0144ca7808f012a139424b85292dca52fcaa28a8b0b1a3e4c36a8f968b1b501c320804f23625b744bc8fcb0c122154cd0906287ef4f5c7bd43e785da06e49eb8497012a1a9c1c242ed85da02f4176858d07ee0f9c2aa8e0b0f7e02f433f46f5a7d63e0a33fc76b0e3a1394a728979240625dc54992ab0e5654fc0c181ab1fca1394a72897712ea457c54992ab0c2211b43428de92a8a55d48a385830f7a5ba433f85b510221f7429186f48e571cac3428fe48ed70b0c0db91fe8e574fac6fe471d89ca125ca728979240614347b980bd0d834fac6f645dd817a0e2671594e31be50bb61768fd705da1774b4e8fe70b1a0e24286849705da1dac2ee8f73107e40a452182af05121af64be92692ca91776176876b105e163417698710ed629a47eb8fe70f063df4b528067118a461a1c4c3f71fee0bb61f383f70b1a139428684970aaa0bb42ee969d1ee60e2481d94e512ee4aac5498fdd0d0b184435e43898b1a0bb41fb83e70aaa177424b850d1ee65a741c4959b12ee2a4c3c192ab0c221e2a1c4d69d212a566c4bf89010c22068422d8389042517767e885dd2b3625e490189772556139430885f307164c347f082892ee2020c29c81492dd25c2478645dd94d24f5c7f0842f8c22060cacd897f1202116c109959b12fe24043088389ad0204ac4ba915f12fa49a43c182892a8a451c0a8842e85db15541f383f70b1a1a142ee84e50a1a125c56c863505da0e24a7246bd8efa0eba1c4c7df1ee10bb6272846d2b3625dc955861105da0a948ff8183035606dc1c486bd261a3be42c194830f791af6acd897f120225e4901897d117649a43c18289212a020cbc486bd02a2052c217c6830e490e2615582a721290bb6acd8979240625f445d926912ee2414549878301d2001c7de8a470e3a20d41448d1301061b0419383210d0667bc217954905d9001e3c1827f2caa001c36087d907125cb22eec72b0bba3e22395c50d092e12ec14f815b0f0618443fe8fab0512344c6598cad0cfa227c68c46858aaa0f9c1fb858d0fae29a4047850d092e2b64342818303561cac7b887ff89ca1f7ca72472b89ca53944bf890112f2480c4ba915f12fa49a44bb88f50f061ff4144954517e2451c04180050d0605440a587251f463be4cb4941f21211c96308845b2d020c9421d92a88d0b139424b94e512f2480c4ba915f0a1a2b6432b8051014e1a14392872b0ffe019c8c39545228e3e5c33e850b0e221d9ccdb8827225602d4a2e85352f491ffe286849715b20144053872b054a1394a728979240625f4934829f0f060a240418c2904060c9a3ebca6909ca))) (q (ReplayFast.packedGroup 6 0x125c001800705da01540f9828305d240a4187995b329e060c1a4804b00da516cbb2814d050a427c461834b010a241404080fd002614e4c1482348693606c774430f892e025400181f305d201b4176830f2a8644bc838430f9d3e3d3477442e983e6021c00398a120521b5c812428383e6021c04a84970006001c1768fc31cfe0a0c7e086d728b63f12141c2ed1cfe01b4ba588dd2406547212ec06d3112550c7e086d71f8907ce0438095092e000c0368007311223cc0f9422d923a0ba20f9c06d2a863e147c186d71efd06167428e830dae3a02043c095092e000c5218979240625dc54992ab0152001c17684e50a1a538cbb397650e0a39ec34289251cf1001e043800704ba0fb20a7d2bf2596199ccba8494800f061404382ed000e1df441d4007892e001c2e28185010e0bb40a7804d1eda1dcc41c414f80da1714054808705da023c2728e61007e0534a8e95052c3223040e4860922be57b42b08ad124ae1a7207fc6fd0c65001e0368185010e001c1768095092e053c1c2988914861df4aa1993d12ee25d4aa89831045a39cc783843b03a60214482868301fd053e0368185010e001c1768095092e1ce41c2988914861df4c9e897712ea5544c18822d0876074c04289050d06398477f80ffa2a2012c31f82e903e6246c0a783490506263c11a8013228203fa0c2c18507da021c12ec0bd1bb506161f680870b8a0bb42868497030a0c3c12e83f90c7239c4a2d8f6e87f3019c1fc813928b63d121fcd5431ce5097618786a7092e021c2e282ed0a1a0fe4738803f029a04e448b825c87f30c3c0c2849707da019c04385c505da023c28686d50c724d8c31a83f9007e54740a681391182245c20b43f99cda2794731430f830a088424b83ed010e1714286830f07f201347b58f6d29b212dc78643f98b8a021c0c280a90fbe3d6a187c2ed1ce2644c2644185892e0fb403380870b8a0bb404a850d070a1a9c0c2830f007e54740a6813928b6230c7a28f07010a241402a949f050a114431a8f350696600c1e4c01304690c3e72f981b1ce5061624b8095070a1a9c04385c505da14340c28f051ce2012c1428139199a09767a184191ed106161f688110b89021e043830f079208841fc825d017a06121fcc5c5010e019c17684e520725144c44915112ea2bdc74c84651d250f261768095092e0e14521877d29c625d4c1e9151207202f46e0430f810e001c37a82210be20976033808d08da034cc1e951d007e1df43b988c3118200648af914704ba085e3128216825f013440e408787f20f24187808728a204bca2d80bd1cb904be2e2808707920fe435382ed09ca143424b80672a3a04bc09c88c10a72457caba8561081a0f8436c47bf8ac20f821fcc3f907930c3c04385c50a1a125c1e487bf00aa18e405e845128a220bc033951d28b6230c6ff89931c3d20be2e2830f10230b1cb8d47bf87920c3c04394510f7e02f4a2881391003516c71647bf8b8a023c05e86d5027227321e4c30f010e17141e484970a1a0b1c35387a910aa12fc39994f726890f2618780870b8a0bb41e487bf0ffb02f43eed5451bad1efe163808f017a1b549b28dc71ba218d44f243c9810e0c3c16385c505da40e446e9151240625a44ba96932e36652c762430f800e419c1e48007061e01542e298092076644c04384970be61efc033951d28b6230c4c98f968f7f143426a47158c825b72292ce9b1cee013ca6886411d4e5b7438a430f810e001c176830f0a4a3a92187c5c5010e001c176808f061e0f2238ac6d51d41149609c904c861f04e4a2d89e10daa413a043c5c5012a143424b852900a6021c29280bd0c720fe4a28830f1cb118e6a8394d88a4b021c24b80950a52014c00385c505da644c7529075061f199c24a8539025d021e2e283ed017a0c3c723830f092e025429480bd0a1a021c722430fa072236c46e895b24061494a288497012a14a411085a305da3bbc761804d0e720c3a292d4510993143424b80950a52021c1768ede87db001c7ea43c9800e17c20e5c04318b9001e00381cb068f1e04c1e41cb85da39a41a384e5000e1e04289897d24d217140e583c92d5e0bb41f38e8687930bb434441cb892e0bb404a85292d5e3a1c27289d5092e0254294805505da023c74a8e93009a199c0e5434789ca001c3c0851312ea4544c1e834707910f9e14495568793001c3c087be868f1c0c18482ed0a1a40e438a8e88830b0bb46e140078b8a0bb40c280072d5e644c84a845b068e44bcc898e96868f1714b57909500ce0fe40a6951d0332231c47f82130c1e443c02a808f092e0134333910b03974c3c24a4007830a015424b85c505da025428683850d4e527c31a83470396425408a82a5225e001c74141cba25e072c74143478a1a125c2e28185012a0e14353949f0c6a0c2402a82ed3012033426a912f068e39e4c0d8eb4868f39f40e5c2a7000d06160c294bf05da44bc74441858b8a0614b5782210b460bb40e5909507920d1c7388f431bd212dc1f6892c879306140e5830907150d1e1a38a0f1c210d1e17685251ba9072e2e296af00a60c2417693d7059a060c1f384c91e3202340e58eb12102428c069803f0ef60f220e5c08d00ce1394236845b1d2a034c01f814d025e547446188c1118e021400c915f11fe03e4aba914710ba082c1a3825d039e072ca04863887cf) (q (ReplayFast.packedGroup 6 0x1c05e812f319a3842087c04d0006125c04a814f0a5204bc015806d3112043c1618451030a00ec62e8132821f125c04a814f0a5201340369889000e00ac001812f319a072c099404d805602f40a982ed000600ac026814f025e125c04a8529000e043c40087dc82a70bb4001802b009a053c0978497012a14a4003810f017a0e24c6682c70309043e2ca815303e62374a4281c902f6007cca7810f1ee907ce90189692d265d94762415380da054c1618451003e00ec8e481c9290a2374901818527b63b0a0c2c86132f1054ec6690b8829f000c0d98006825f025427284970a525d9c24b80950a521c0c02686a702b604bc2ee802a825f290c4ba915f0006001c2ca850d0056013424b86a709761df4c9e93e5039219f40bd801f014e0cec19a8d10809b00ac0018055009a020615f96ad000d0136001802b092e02542948007305602f481082ed148625e490186c12eca1a22015c0810056000c00381b305da023c04a8497025e01349eb85290a4a04e4a2d904e825f02040158003000e06cc17680950a1a125c02a804d0e064f5cc04822920761a9c0aa84bf025e06640a68bb0825f3a9cc0d8e76809b125c001800703660204015850d025e053cb57903b03320134353878b0f6a12fc62f404d892e0204015800305da0134b93881c829f04bc040802b012a125c294814f20f23e5401f9814829f00ac37a412f892e0204015800305da3a9475387730dea5514097408180560e9400180070b2a053c040802b0a1a637c822408180560e9400180070b2a02040a7c7111c290206001850d019a020404780550a1a125c071c50b029e11da015c0e30006001c0d9850d00564f5c376402b81c6000c00381b30b2a0bb404a8497005614a435388550ba2174c30485392cbe25e4901815308e60c3401d8ed482a71e0c272973502a655ca0b8c1b30b2a5ebc2e8872724ca51da015c0e30056025428684970a521a9c3c1829f097649c2071c02b0006001c0d9850d092e47fc07193d702e21a9c3c1949f0f6a090425f926e82e3000c00381b301c64f5c24b91ff054a00ac272850d009a5c9ca4f86352066144c4bb8a932f8d038e0018007036647fc04a850d092e14a43c181710056125c04a80030a521a9c2868007293e1e0c0d991ff054a1ed4144880e8057000c00381b300564f5c0f9850d0be6038c33f8003000e17cc0d9802b27ae143407181f3068e42e2015c1f3074a000c003859505da139424b802b0e2210dc3c187d91486538cc1e8184805707cc1d2802b297e388a121c4970a5107ce1d28003000e07cc2ca87111c1107ce0018007036647fc15280550b2a023c272850d019a5c5c28584e101025abc95f825f050607cc3c18242829f053c25f428389c21bf430499750b9d097e95f8595011e142c27086fd0dd201543c0851312ee2a4ccba902a8487053c88741f3a12a116c285851712fa49a419182dd2272078c33c80e525c5020600180070b2a023c28681b3019a142c27086fd23fe0e9424b843705a61a9ca4f9339010105c615286a7102a527a099c003111a3f1a040d445207900ae24b80950a51000e001901a802705c401c40038056025424b80130102000c1a6864d05da07cc395813283e71394308851112ea457c8a8815d05da5d2cb4982430e563b0c36b8ebe810300ac04a84970102000a099c0bd1b8d020617684e502665cf404041338efa0bb41da40138056004c04a84e5092e04cc00186110a220d341d285f32dca014c1c5830d0e564f5c1768e9b085e3aa2099c02b0e561c0c17688031d110066075801881035d9c744402b8056004c04a84970102000c1a6872b09ca125c308851112ea457c05e82ed026637549f78dc882670bb427284970c2214444ba915f22a21a9c286974b00da02b4af6969303921584a6c9463011e3bcc776859b07f6141c303949f24da4bfc0728180810300ac0098555069a518c39584e505da14343f195450102425412f8eb481031394a72897f120225d48af897d24d20bb4aa296452aea1a0c0408ea504be3a9a040c1a10c221e0c970845b051204cc10981510e4900ae24b80950006290c4bb92ab15261a14009834d28c61cac1768e86802700ac2aa81f30102004c00380bd05da373ca7193eb30360a1472788c31ca20b1c042890512b64d9431a8283280e3892141c04b32b647fc70d818306960f248f3402b85d2004c04081f30aaa382c35382ed0a1a0a7cc3894e300560a0c82381391d3d0a0e28686a7092e12ec3c1973519663af4c0d878f05050ba602a8007010207cc2aa94e30d4e61c49f588c924d244141868fd70f065a9484741f39f6e020604085550ffe07ca12ecdf326fa37020f9c2ed09ca53943958185adca39ea040c0810ffe1552040c01301020bb405e872b1b810206009855501020bb40c295450e563a120c2c73909ca0bb400394e512fe24044bc920312ea457c4be926912ee4aac308872b2aea451c6e08e831cee061414486830e221bdc3c18565010616742cf815128ba1c941d482cf1cf102060408554810f656c7f240818efa0bb4c1e86888027001c1768095092e000c0438013010207cc174825d0692516c141c139218108d60a6803f122d07ce3e990be810301b4003815d2a86090c036954311e61394a72897712b601b4c44800705da24a436b818526fa3ea2009c087012a) (ReplayFast.packedGroup 6 0x6c60718465009a00f408794c704bd043e075801908ca013415c90271fce51343be81830891038e07581850006143424b891501c503ae747806727120132071c04d0032043c2329060803313940268019015e4bc401e822d2fae144200cc1850006143424b8019122a03ac07140ed8e825782075c01908ca061400193ed01d603b4001818527da11940d8877b220d06c6001818527da19b4232804d007a13949a794c304ea06c41da40eb892e143400181851ee64dcc965835f2a35006602694dd0031038e2329104803303ac00c80e31de63a94c9d8dd481d7000c0c280eb0cce0064071937308fa1194076d10720c264ec72040eb81c6013407594dd08c1006607181850006085c33380ed1d2e5ce400c40ed80060614333846526e603b400c877b08fa441a076c465009a00f40c2800309ca03b4ce48ee281db0ab474882571d0d03ae0c280eb0005038e2328185009a000c286849701c603b414894dd09910066026803d00ce000c0c2805b01121394236934f140e144ca61827512ee25e4152824d2406085400c429180064b2c232818527de1e3483083951c2903b62328185009a000c07594dd00b6143424b84b681d71434c1a40e38612085c1a780eb01c61dbc00181850cce1194026803d00ce016c04484e508da1bdca7e872f054a0ba4418928d273e235446688d104ea0c744a5915f2406591403e867d0dbe0764127821511660a440d180ed07e90a461488eda81d7085c39c8465009a00f40c2800309ca143424b8a07298603ac15294fd09910d3e0018217030a0c2421d876f08e6038e001818508ca016c2868497069e038c72344c980b612de77380e31ba910ee0c28739009a00f42728a07298603ac21d4217809a00f45f881850006143424b868681d7013401e8bf100ce0224001822109ca11b49a785132a8209e44ba8979240601f40758217116511ce37b82cb33251196b0a804c88c33bccaa28eee8893013401e800309ca144ca618979054a2532174c003030a199c1748fe488770a94a7e8e9687db546c9d542e985964d8215ec09301be016c15e835d07da5e5432d956284af4afc174980c8033006403e40af809a019c001822109ca233446888cf22a2457c901897722aa5914941851306261ac4057422d809a4a3401e806700060884272897512f245449019155290a4a0c03e830b04ae04ac21d95790722239caa2822c886f572cb5f41859fea0134001822109ca06148e7810f086e01340c280db30ce043c70a44379fd202bc8e884dc882f0b2c20b442f859658aa20cc1f91829105e3308d94881b067c0cb8ee687f30b04b8d40ff843603fa1f6d61d2a36599a1f5d3730aa6152c9e2866d0f110f263c19110830b40840c28ff5009a335c80d43b5855a3f9a0c2c18500990ea62a8943a82fb165402d82bd036a57248e4817d0cb600cc07283bb2fa10e962a7840322c10e2e2a79001299a4eca1c4c54f0e82662a1c2c5070b1e185c42c9304869b1c44b2e834686931bdc3c78762868f1e3c14840e38122038a187c87927450bb630597da85d3151c9b942d1803e57ba06ac6fb01a9094612899f907dd0aee13589a484ab14c42b8400380060132015c2a52a71000e7bd961500564fac46094c70a1a5514a238003019e13948af96450cfa0954810902307b2319472042258f2611ec038829083e718d48ea4131808e1e0ccc0402b809a00ac18484e50a1a07cc06d8049025204c403383eb044a5004aea9583057654b4496895b040a59248ea87872bae277c460898522be44ecb22422589ca2334468915f240646c4b2290f922ee59248ea825b0722187c3f0890c826300ac0f9812900920224272850d08da335c15d8067307e1124a96893129ba1264467895b0c1e59248ea93570c8e089409888c085072a2c7dc41f383e63dea12fc099119e25dc466915f09ca143472685132c8a0aec545876f0cfa447488a82f7227d07ce0f996152035090e17b876510e65a1a120d803212907ce80f825503e60adc15280030482090ca7e90208487090c85c4241805607cc15b800304821434428825e84870f5470141f38056000c0f98255048309041ea8e232a0253746e6424186121434120950129ba26aa120c9dd217507ce0f98255008e0264466915f09ca090c3cc82412c8a55d433e856105060bdc3b2887320390a0e1f08e428483011c1204243808e0264467897711aa496c272850d1516537492186090486163c12f8091057614248898ee32766153c97686e908c1097e72394ad1c91090e88594ad221907ce02384e5013223348af824103e642d43df95748483347404c40fd8696068c07e4229856638020f9d0b9295a42ea015c02b1fa9061642a85e682a7182418c414f8dee0b4209cc8cf2a1a4182015c04d1ef600ac15484e5008e6722015c02b204504ce3fb855880573f541218133005504b6096910882674e940018fbb02660f540878fbc82671394a888fb6805700ac704412f909e1cba087c4e5000f00f400340818dee4b1a026c0031aed00ae286800301520322003c2b10cb9000e001802b000e014c0404007821e001c0268497012a14a401582ed02721ff2087c007009a125c04a852905da01b4aa18139008631747424007809a125c04a814f0a5204bc015800305da02f408780070586061409c8dd4800f043c001802b029e)))) (q (q (ReplayFast.packedGroup 6 0xf543c686a700821bdc0948646809b08a40ee8461009a139c178855502621c443c383d90ffd04c634d87ff02620a94326904110c2471a34dc5910b2642b4303d45d068d1556c9186070ffe4362178c0410d36155417890568aab139cc9186070c1e490a026c22903ba1c94026855501911e1e82b88071c69155623080910e22155436a857b0b2616447a4905521ca42aca2e93d124f24e8456c88cd05ba017c765914f268244e2026c725045201040ee84613246181c94688d1240601343e982852b423812026c0910daa013485547258452077423087870e4a03223c3d9230c0e4a3446891b1280e43943dc81288453077411487870191201e03093a090031bdc27092a7068d191e9e58fcf251a23448d886468f0f0774114878709ce1c44406880102621ffc1528fcf10c2471c7e847ff850a1ffa400c7110b22164c1ea86f7100e0a941548fcf1002412a403c7110b22164c1ea80410dee530c3b78807101f1cbc430814e900f18d4a2e880704fa412a406c4e700821bdc40682a51f9e5afcce097a6901b139cb7892450ede054a3c3c1dd0e2216442c980910daa0f5411486f70e4a1e1c15282a91f9e4124400d45d2f4d1e1e0ee822907aa024436a81110ffd1c9604886d50e4a4f347ec4725a0e60bc615484e5117108a6c9185f90e4a0bc411492df30ca0b74bfd928d119a4544ac38e028453648c39c8787050a08a403083d9273d08a614282290fff1394403478789ce0c2402087031f024a34a6188cd11a24544901878713b63914ac395a127c229bc140827731f10bc62fc87930ffe1b54012802f05e2200c31a87ff0daa009401782f13246200414283d9100f4e749cf45ed90061b54012802d0b1e140c37b94af0ece21e434b853710b619a43f984c10b9a17b496a48038daa00bc012802d0dee1cbc42d884930de14de2c787cf0ad64b5429b854709810bc6281879325be1a4417a94552fba12b443c912d05e215ac90a86df0f76201a400cf81251a23348a88e450cfe561a3ffc725324642444d488d1240601043ff82852b4238323ffc9a9119a45443fe958705ba4b7c81647fd9c4e61947294725b24604a439282850c8208a4a5145f98a061bdc3c999bb0122319417b94270bf21c4434b929b295e1644365938f08a619a43f1c1f10286646a0eec1dd1ef51f76030803d1172508c9cf45f98f26140c2fc4715a84e04a234dc0470e2907760ee901a8bf30bdc388929b0bf252ba2fdc5fb323507766bb81dd09d654420eece0903ba139ca888d7683bb18e40ee80cf284e5b8c88441dd8c2207720cac195067b160c46b41dd9aee18e40ee87dd1fa907761428091008e140c37b879305ee52bc94d81dd276615ec2fc96d7212206a4159935d273e20c400794490e5d077628182f70f2652bc94d845318ca1a6c14286a709825f8cafd8cad0bf6556419e8335074e22c466e885705664242077c1dd01dd1f7e23090d68fbb4f4491f965e8fb30b7404090d687430e84ad1422380c200d20efc0610fb107760ed860b29dd03be235804100c2022c3058de129de25dc4bc80ef03ba077c4ad92032c96120cad0853b050209dc11194de8fb30e848c347d388c243623c5c18b039a13d430687bf2e611c16382804f1bf237646f884e70c1e1e2a027c783009e19049ac827f2dba258442590908f1707443c547059bde1c1470b47bf91fa23ec47a91512b1d1e2eb0397208f1313949804735a9e629d49238ef68e4f112439a86b30d091c9627586412e362154c3c4705809e1c5237ac02f19811bb684886d9a9364d62360d2892ca91a9623090508d133ddc7f182a71fa5181e7bb86071ae51a1e3c786f7256a140c224872f10861a161da85a10a625832341c7e7101519fe16e80808cbb378485a464d9f9e3e2c1568f9a8c8f120c31a8b6e8c7311848014625832a3c3a303c2b31fc517ce23090ce8be311846b9458d8dee4ecccb4858c8bcf139c2758e328bbb0d1cb8d8635054a2b2a176c97725560bb22e2c6f70a0e523c270458d8b2e1254b17872e8acb1cdca9494ce8aab165438845298b2e14a2026c04d068d00162c69227000a4dd229ad5bf016e5c02294c3fb242a4d82292c2cf2d7d139631a834689bb1c4c2bb44c993da01ba25bd3170d66546a24bc3fb101908fe32f961b0a5a197c994962f2c3501363c9850b05ee1bdc632809132d2095c02691e506fa0dd411f447d8dee1e3c39844658c1a5a02230c003201d1126ac283948877404c8088ff31e9e3a321dac5a1198214d401c43959a3e16843e3867686bf038406f85a0869f347c27042e98126037c01c4291b0ba1d9a00cc2cd0031097e6f9946f1b81095e049945f09c1090e1428f948213621c81d41058436015c048806f2f2a093c0828109021a1a92116c057024250e435241b1ac3664b439741859852309435a8c2a821f009c0bc40eb90e6186430140e3b10e41741428f8c815f621c6ad40ab80862994241404d86f2479490740198cda45e2001c4970a1a000c0c2804d003203ac05580af122a4a3423280e331da246410b40e3892e14340018185009a03ac05580af122a043c94640ab81d60614001850d092e245407180eb003211940c2804d000602ac0d88919042e53fc88340ab81c603ac0c2804d0032119401e800309ca06c43cc8919042e02ac9218e410cfa090a10bc2b91fcd) (q (ReplayFast.packedGroup 6 0x1e34a7e93290a6e20c408741318dee4a2c3c190e504ae04c20d8c01d0e2215ec28584610dee421c848861104ae586c29c8de1157625dc0cd92ab1d564eec3c68ad8829f414c81d905504ae0684098c4d72c35013e23080a1200a1bdc230801d0142142c38880bd0d1204c4027878d1fa609f40a7857b1fe218440d0827d294618d439788310b6a463c4bd8a8b200d053e2bd808f210e41ec8488f292946182c6f086352f2225dc3978eab255620c402885b50306143a027c041053e12ec0a7827d191a028c61098cb009e31ca0a7d05320ae410436c90548263028400e87110b3a167c23080bd0d1215ec28586f7008204c43c68537242a4d8439788310362053c13e845b021e437c545897d24d2213c18f88232729043e22d81a10c2216d44cf89a124d2240418f92e105ba072489c80a3021d053e82990550342053a0d8c831210e41ec30888f12c763aac29c87da82630104050801d0e22167c23080bd0d121bdc14f84bb026206c413e845b191a329c3c789ed0146102c8218c21193e0f4c65141b1a0ae410432081928263421c83d86ed21110286098801d014206c41eac78f088506c600e808f27aa02841fd86f707aa65a425b88810f1e06c225bc08f27aa01cc28184b687ab0074050808f27aa1b5c039847f079b1e3c1ea432d992e32940518c2907a60f341ed8ca11956331c1cb832c89cb023c9ea85030dee4b7c3c684e48453023c9ea859d0b3e1bdc3c692150451028605085268a6f49b41d883be814300740398131011e4f54281853701420154251c4a3104e1acc30e86f70f1e27b498140a1803a023c9ea807308fe140c22484c100ee57ecac58cc10a6258dc25285a125361f0c0508755278514de00e8131011e4f5437b82250a6e07763c781dc844b023c9ea859d0b3e1bdc3c692152a5208943974537ad0e18742ce808f053e0874260855700ee598cafd958b195a343410f8d91094a61c40848d6701e2027c0d08c58844b023c9ea80a30f1e1bdc112421d83560872221c5030dee023c9ea859707f602044398763332a1a5c17e87cf0886213c45487e70e5d149e09880cc8a1f1acc2d0835f109e14b429344e58d2211fc1368290896f1a5c9c585f50691128e281868488ff140c3489455095a209cc9f4437850a3f6a1eac01d011e4f5428186f710e60d2434b8497109e1cbc3f388a70bd2646a1dac073011e1a1a1cac0510356029a10ec0730a0608742ce859f0b360d7c02893cf2f4a459432a42f186fa15ccb06421db2864e520eec5030dee023c9ea859d00aa095c24a872f0fde00b42ac821d03560772114c72f043a213c9ca421d8a061a5c319821d05210896396884f03bb140c9ca89ed0d2e18cc95d8767006602dc0bc41938082528cb6e8110826300740a981830261054e04785030dee1e4c16393d52c8e1acc39885c5017a653c8ff92650036054c2d083950a625d620a9c7ed0a064e54313938b241e4aec661814302f104c600e808f0a061bdc3c982c727aa591c35987310fda171441880bd0af604c40a985a10a62077496f98650d220b74256805f0326574c8a890b312ea19720c9c1931c49077600e808f27aa140c37b8793058e591c35987310fda171405e88310262054c2d085312c1a14b42bd844900aa4d141da805f09461d9c16e81dd2ba623745689203230e2a8c88141dd9c16064e28785b51336463c901897b230e37843fe41538dee095c2ce9395242a189c3b382dd02a613ac030916711b623749559203230e430c26790bc82a73894713814fb132133a098c041011e140c37b8793058e4f54b2386b30e62171431a80bd08f6120c4ac915102620e542d092df0d2214c416e84ad00be574c70441318dee1e4c16387310c6a0104241895922a2023c28193d52c8e1acc3f685c5017a15ec2ce9395242a189c3b382dd0262561c70541318082120c4af918f106211fc26785390a821f6c7758c5d1ba104be9ca93d4805f12dc397401d803a403a016c257025e4e5200ec461003a3eb400e8d6103ba00b41ea801d0192619435387151ee900b600e81dd005a00bc0648fbb007a1e3c38885910b26024436a8739029e517409882a5086e314a0a7c6f7101d04c67c48fa90f0663fa017c1dd003a00b43c786f72796053c31a91d512c64ac41ec95d4805b0f642fc928d119a233c8a88977005e00b409882252bd504c6cdd8dd91a8e37e2017c02f0bf21e4ccdd8df31df6561caf482dd0bda3ea2017c5f932461e4ccdd85030dee11ec01782a532f24d9442d86350cee47549ee862712b21d9c8a882dd2b0e37640c98df0805f17e4c918fbb33761f746ec8df103261772016d9230f261bdc36a858f100617b401680250cd2195c50f853710925d5a00ec01d0be200740ee802f30ca0f546b892df05ba010469880612ba645444ac84e5090500be06381dd0e22164c2c8860703ba007401785f9015e369c14f8d850f061e3c094c4c1196500be00e8129005e369a094c01d03ba17e405783d909ca528a026c783326900be1428641263a34aa00ec1dd045201341ea801d08c21bdc353878d0252010401796c31c42201c820402f89ce648c307802f248504a6273804102524f2c7e781532485007623081dd04520134098801c805f0a9415994fd20f500763c686f721ae1b5400e802f1fe24ca432f885b109212543dd94f48263) (ReplayFast.packedGroup 6 0x306c18e8c42832749b41d883bc830b315c6248c51079e312a0b2c1e305f5058e06f813082bf665417e876882a722c44379380829f114c2278768819f22c43f791e0805b00b40674131a72a05ea094c3d7187e30bc61840e38f260bd4063c875295d02960c280a50d765e4a052cc750d6e31ba050c4c10951013e0278cd119de33d41e88cf8809f1154ad58cd0805b031c00e93ef0f26140c17b929b295e114c01687e3003a1e4c28182f7295e4a6c9f785fa805b00743c982f7253648a416090150526119c1a1401d805a17cc00e808f0a06013c400801d009e023c9ea85930dee4b340508a69059e06f443097a7014a0f1405283730882477c21440a5884e10941cb91de8143028400e804f011e04a49ea40a1805a007402788110dee4b3404786d527aa02942688f790142038c14f84c100823c44651815f1c0e404c27a8cda8143038c14f80a11e22381c7468165202502860dc80a0814b013cb8d814f003a023c9ea86f7009e4b34268802d211a2044071829f0262007402786f7259a00b440880e3053e1304039808f00ee598cafd8c21043e14cc0528038829f013c00e81b9011e4f5437b92cd09a200b4846881101c60a7c05081318982140c04786f72cc6328c6a283db196d02862608c20809f0074bea801d009e04c4016801d011e4f54027878d0dee61942bd82c70142054c0c18fb300823fcc808874d1339013e00e97d5029e013c066414f82c6013c0c9801d00aa053c00e8073011e4f5428184a28327064c016814f0875064e0a78163003a01441da4163809e058c0ee801c82c7058c00e808f27aa166c016801d32be10ea0b1c01d011e4f54016804f03ba166c10e843a809f00b47bc8041003a02f4016804f1c7643cc27a81d719b60a1487a404d8cbe0d1a016c461009a00b400e8163032600b400e847502c5064e7f888110c75058e230804d1eee00740168163102203320b1c461003a00b4026881102c6139c0c981a730ee13547f841a7809a1a920c9c461009a40220b1c01d005a013404786d50fbd013600e808f005a140c9ea8591009a124c1a3404d809a3eec00e808f27aa00b438185910b26058c0c986071ee9064e27388111ee21e0c021878882c7023c4e241298b22164c303404d803a023c9ea802d0b22164c303801d005a204414f878f068e5c6c31a82a5009a0a14a518fd10f0604a2026cffb2e360a941a386351022023c36a8192805b0074bea8461005a01347bb40ef905a0efa026c01d009a1b5c027816301de13920b1c163003a013402783d482c701340a7c01d011e4f542cb83fb0a061bdc3c78873079a1d8c02a945d0d2e22042c6404d803a023c9ea857b0a0600b402692df0d220b740778131058e054ccbc8239030620c4298859d095a017c0a78df72d0e3c04c6d8fc0829f18442da8997231e45444bd95d32f4104c6077822909c903be04793d500e6089423f404d805a3df402680ef0262033400e91ff0306023c9ea857b005a65e441886110b6a463c4bd8a75151637e2098c01d009a03bc047850300aa11f49ea86f700e602f412b84a2821f116c307928a81df0074163829f005a3eecb43861d01de621c3c1878f197103be00e82c7005a3dc2026c02d1efa007401680ef019a013400e802d01de3eec04793d50af6043c0988f750086053c3058fb8829f1e0cb1885411ce904c67c48f930c16053a087c073003a023c9ea85030dee014410e8726809b007401680ef1f760a940268f9f1f2261c47e0878309ce1af40b1404d821e007401680ef1f76023c9ea857b0262069c02181b10c1637840a78977009a256c12e41b19f2601346fc41a79cf63e246f9803f0099053e81d81a71ced04c6087801d054a00b40778fbb0c22657c0a787050086013439a410f803a0a9401680ef0262043a0d3c1a7255d043e7dd8611029e23c473b83dd310e043a0a7cfbb1f123e64c4387830d8104c600e808f27aa014410e83b481df023c9ea857b017a0b1c0a9936532f2060c31a844910620e540778fa713ca3f02077d68f04bd00b600e97d50059028637b808f0a0e14a4270402f829a0184a30402d803a00b401780cd009f023c16385c4805f00b40508461009e00bc802878d003a118437b80ef0cbe4ca4b0d88310a72401c1768de081df11847029007074203bc820402f805e4012027c461014200b400e82c726ca18d402790df1c6204c4870842d13ca42a2098c041050a3332027c01d058e65e44188461014200b4842804f0bce068430881311c6653c47a4404f803a0b1ccbc883108c202840169085072a00bc21685e703421844027813195662e52027cecb11e242aa017ce052012077c803402d803a00bc02a802d0e22028404786f732d221ec25f878d093608fa017c46101424014017827d08c2007405080bd0d1200b47f187110b2e023c1fd857b0dee013c3c692150e5e20c413e85d70342116c30885b5133e49a43ec831e809f0a7c25d8c8d01460684610402f88c2007405080bd20a100b6027801d0142118401690050e22347c0178fe3017a3f4c13e8130805f1c44285808f0dee1e3411f865f005d04c6344861108b64024087c783251500b602784610142007405e86890e22142c37b859f029e09f40d8845b021e437c307928b0ede1e0c29b90e1005a14d411f410f88b61c442cf857b0a161bdc0d086110262))) (q (ReplayFast.packedGroup 6 0x233c4bb8117203d193e15e98f48c17143400e80bd1b520bdc305929b2a1e193c33586610c22143400e85a32de60bdc05e950f11a2480c466914f256200f494d81c90cba499c2c18ce52aee14e4068800d00fa052411c8ee08cd74a6c0e491a50cd6143400e865d032a443c1428fbc8cd74a6c330c50d003a0794885464f919e25dc6f0460b8006143434243f989ce182c92c4087810e3fd2109d7b9203d064628680d3803a4082043cd63010e034ca79864e81f34dcc33695c281a7021c6cb8e4901a6000c71781451c8a11c46e6876b1c31034e069872b1c5d034e0a28e45029a18440698191007e160c08b897712f225fc955808511ea480c48085b501f24bec6ae82131a46478c4e34087810e0fe47ae865d8a1a00747ad43f98cc2656c286800307f219ac030865d21de657c768465d803a425476781a1266a14e42a9854b28b2199487343f987f20154286865d0d0e444ca1a995f1de11a1e030850d14ea62244bc9203230e1a1ccaf8ee28d0f44947798fcd0a02057a32ec50d003a1974286801d00c229d4551988912f207249019187117e54fc0d58ee087f314341fc8e5d32be375a342c01d21b519ae71c801d1c6d1986327803f0c220534b0c465d828a443a327ce4907f3143400e8e46810f3c4c04382c8828b12c42af8653268a023c42083f907f60baa043c08708e2408c80f84b1108226bc9a281450a5663f46c844718c221df408b897725562a4c1d7446f8b3622420b4c6eb0b0613a4b308d9312ee25d4238846f255605a42da91d3106a193a32ad54729c23572327c8330f81193641684e08c931dd467182e113a6249c4e544cb8eea21a21ccd27509960e62323c8e327bd18ee273910c8b63139c2d84639855a27420d1c34b034603e2242c2b1090918ce8a99478823b4f3c511811c80d3235403488cc8c0f1504747402b8056236a2fdc46b2ae2160c95881dc836312a4b4581b08bf30de48cf45f3893e1d8a2f8c00321a917b600190dc8bcf000c7bb45dd800640222e2c047147916c62758e568b2f359404d44b7811e12da2c9c15517e9001e0038fd48b1b053474e45898ee249ca2b6c14d1d7515560518ce08a6b621c6594069a4d227648a88068888f06d42ca8446800f637c00344618c8a37d2223d1db28ce4ae4b84418989ea16240c487bf2e410d4e8218352800f001c7fa40b191b602c2212c8b1088e229a111c4f5044503b62a780ec800f001c8104223807a088a003d00f000e0b260019002842305347454007800e015410884b10abe194c23042118592084400380550aaa0844807829f0f0210941699887192d10960038211059206f4c43901d201e001c10882c900aa183c273959512fa49a4066829f0f020c8416e8535253610945e845358a6a155615281152bb514d60a48529992e0c9c051928685930b24066449b8556649a164c0070422403c1eb8781053e5a1c30e988719710846066800705924074807860f09ce56544bf890112fa49a4b5788130f023f9422d89cb05ba4a6c0e4820f042206640a483df07ce3a52164d00f000e5a1c80e861d20361e045bc8b7509ce56544bb8a93255656241d78fe505923abc67081830935149e13f863f30bd143e0018d9e89cb000c74544d78c7e2bfc8c34007a01e40740038d7689ab57ecbc7929a800f139c00344b783564e544884123a4aa5e0c0914399835259dc1cc44a38f8e618a076d2bf2c36196c8008055011e06e48d593ab01d9126e3858b9488ff18fcae7447583ae2662233c57d033e1834ac64461819a204c2588940889f0664b01444982924ee2221c6dd338a1b9a220c37d0c5510ee0a696ca885b4b8ccbb442582aa57dcc6a440b8aa2152439f43f989621a44281984b10810f76258855f268a57ec329867505d50f6ea38941c87af1414258807309561a3c4098055128101a615887750dd60b8427b89c9233245d48f5923128f25ac43a7825b27a601a421f936a87ab218c8df866f09290f4eb1f96ea87a3077c6a585052fe50f3e334872e879b1f5430f86ab0c910ed633695b4876313dca2743a180864c021b2c01d1b010d3631a98608687000c7f8432f803a408a17dd90725190bb6160866d26e6151c57542d181de0ef404984e083275d440c942a18b061e2a14bc2bf1079097e2c885b084bb1404bee42538f3a5eda124c09306c908fe02d97d08473015cc87422983766382112c2ad0c9d087626d872283cf0de435141df896265f20eec08b3219057e04981e682a75f6493d413384c61d92097d09115764232065c39f054100a6168810d0265007631c801d0052032c3c685030dee1a4490794550cc24b7c32c888310fe22143ab8153052e094c2b6999e819700a43c686f7003a19843974029825e00a400e834d2e360b34065412f803a0fe401440e3a78e057a063cd0719c20c5c65c40a18b2e66d2014c01d00520b2cbe44075b3f215ca016c373101500a60ee802d005203343c7801d0cda023c9ea82cd0a061bdc39986b32cea14c4c8d4029803a0774335802d27ae023c32c850314a61acc09787cf038603840148359048e038ca014029803a023c335850314a61acc32c87cf27aa14c433680a10a061e4c02982cd005201d4124953d065e031a0eec02d003a0b3423e412f812604ba0d8c5330071069e0d38c5b18520c4462341a7834e0c541898c1e834f) (q (ReplayFast.packedGroup 6 0xb2405680e50a0a024481085a3058a647418185390af65234c5896230ede20c40a0965a81cb14340568063059202b427487390276055481085a30d0a03944a281c1030a4a6c198811881cb168c34282c52d0e1414039809109d21ce409881c9016e0ccc4bb8975119e25bc12484d507f21584256867b04ba00e4072817702d605d409781cf27665bec24a83410e421fdc975425d89164802124d50f1b4904c6162850500e60244032929b05de073c3e6956b2b1612b43e687c724aa14ac09897bf26e6102410f8737091600e20e7c12f299504ee28685a30c3a5a1c28280730122016414c81cf0276072412495fb095a12c4288867b12ee00e446788f501a2543cb298d548493050c92a81f10ae600e41bc95f70f9a14ac11c821e8277168cb43850d0c3a0a640e780590a0a01cc048929b05de0bcc1988329027657ec25684b12ad6144433d87c912ee00e41e288cf255603741bf8357083e10840c1883125e2133c6da413ba5360bbc2d1829900b21414039809124aa00e4124813b276215cc10d87cb0a622272124c4b110264594ac5413b82760244039805924aa00e494d82ef0a0a60942d18bff0dea08e424397ca839f01cc15e81ad0492097450581cf00ca4a6c1dc837722ca0cc4a44958b0f8a12c4405937085330164282807301221a141f58bff05320b9c12381f106f21bd401c925505270a4c25642e78a0a01cc048806525360bbc37a803901c24954a6583e909590a6616281ad04ba4bd4032945f2a5109760d681e1039d00ce0ac8032839f141403994a70492073cafd84ad096219ea0acc50d00c504be33486608067168c019812f02b207241a7833304ba36a477082e71eb5097625895fb0286562c34a8d4b0f4a09742958299286e15ca1a7c5a31a7e25dc46792f11aed0cceaa38edf1b4e1844168c14d305d0616282807301221ce428696870c3a02dc622824703e20de42298c6b0e960614631424786fa050c25681858d3e2fdc1a74159825e05542d181c71a7e1414039809100ca4a6cc1282f306620ca41de8185096257ec299825d212a05641f1856f03b2348412385aa84bb12c46a5865f19961b9a0c2c1550b46071c69f8119030a078ec5893b3308212b42b594170afd056628696870c3a0f045da412f8b4634fc0e381550a1a05640f281e32d0e18745da80b7188a09741e085050122168c10c817f2766007c07286fb278a517424a85390fee58bc634812e84bb29c453681e303ca13a439c857b0b3e21f463587450e9253aa10cc3bf10560b420acc5a31a7e071c0aa850501224a6c17983310232166cab483bf10564eca08cc5a30a1a5a1c30e8418806701640199435204100ce2d18119117a071439c833304ba48f40198159030b13a4a888d7e82b302440398059007203842d188bd038a1414c8e8303021a17ac7f2815906721844626415981aa0ebc1a08350806748f402c850500e602442d180330cf65a2c2569637060642549f3848709c218c4a8d86b3030a00cc0f4943702b208649e0418586ea087c1ac96ff06720612181c0d5323a0c0ca8d425d80b21414039809100ca4a6cc1282ef05e60cc419483bd04ba00e407083af212a0f8c06c9033184e468405243afb23a505cab3425d80b200cc33d968b095a09742b5837f1772154c24393c32dfe087c3e4863109c217a42fa8f2c8667168c45e81c500b2141403980910e720ebc01c9255095a0cccb8f837905271a7c5fb8292866714140488739253655acc2082939a3e4eca0e7c0592356152c2b9411980b21ce408c818302c650d4c714163a94e037c039824900b2141433d84ad2356152c2b9837b03c21b940bc41198e7201cc1248163039e12c4ac595fb0d2a459491286670a960464c8596710ae60ddc1949796839f073c32e981d10563b620e7c073049213a406f85a32d0e14444bb88cf25e20ed403982490e72141427485a32d0e14444bb88cf25e2037c10c81cf2f2e40541798329066636a43368564839f092433d84ad01be0ddc1b98359052615cca0c87cb0b3a544c0e743b58e72141427485a32d0e14444bb92ab00e602441e68d7f024214e42a9854b0b664f141fe412180b24c5c31583b51f0e04821e6c37706ea4ec20b1c07304920164a5383af0962562cafd869522ca18bc8d5812306b2154c80a8162875f14342d1861d2d0e0164282807317fe19ec2568c632356048c243858b01b231845da8c6702a20f320e7c67b095a14442b0897712ea233c4b792f124b236d20b4c1cf02d102b6704850d0592358c28a80ad124a1dac3b984e91b2e1a8cb4f40ad8592358c28a877309d202b4308969f12ee25e49558a9324060ebcbb28e86815b1dcc03084e90c22365cb4f964f12ee25d49558a9322a20ebc056909130fe3c2a351c97924061a1ebb28e608a2b1454c3990208a2b13a428a86872a7e53cca7289791e36480c0d587ea8a2b0154ca781830a2a1a8c9b985390c22499c46597651d1d1a8e80f83931ef5145602a994f058e1434caf851526e60464a0c833f01f1145680f87770726145477a469b8a965092344ce7507263a52343d03307263e0a342c7a50962352ca1a865f058a006c9b69811299519aeaa390d88cc34f1412b4087810e408a32ec1e5303a59eca1f929a8c17016498b848f0cbe12fa043cff5010e182c164865d017a35da32ed1a52a1e) (ReplayFast.packedGroup 6 0x39f20c8c3c103224f84461808509d654140e48451212a06640d991c901a23a5cc018f82833313acb0b95048323010401f8e8282fb0154228950709624a5c2d7909507820db47708fbd28a206641a5855d1eb5058e030805503724ba4ca798d7222640bcb278777206504b602a81630b6205f40c8821703be084c15f96ad0259077e02a81df057e5ab412382499b9a390c47b8de2848f1dcc030964f15ee25d44bc91512406513cbb28e6c83bf1bac228824715ee25dc54981de848f1dcc030964f22120e4c7dc421783724bb4a8f953f0c6a0a94bfc82128323015422884b1252e16bc974836d02aa064402a84511fca04b47df8ee30366053422741918abe18d42d7805508a24a5c1b686eb0ee606447f28df51c860ad4b2641918ee60184b2790911dba15e47dc417d82c6441c72096872cc225d48a8817682c70154047850102fa058cc6b858f2766064415f96ad025a0154280858f057e5ab4a9f8183011e4ecc37498d70ee6085c57b897712f22a4c04292031b9a0534a3585390c2e54ea10bcaf712ea25e48a8920307621a1a0c8c1910427392488899251f7d0786020803f1d090646374805508a22bdc4bb89791526480c0c881df9c8a3f946fa82b50bc10646bb2868882c7058c0c891071c822bdc4bc9203039f5d9474841918a02057c8838e4115ee25d48a883b11e29058e8838af712f2480c0b18e412eca09720b1d10715ee25d48a884e90ed6058c0c88df707624b6cc3f8f0083232bdc4bb8a930dd60ad42f0910282fb140402a808f09624a5c2af93450c6a406c22898d70b1e151c9d992a1103e20940938fe5025a05f415a8f7a82fb1404c4f860918aa4a7c2b781ed06f20cca096cf5d1dc651447244127836652ea031cff50592018c0c88063024e00cc6bb81df039e04b4273901c825b0bdc94d81c9234a07840be812d0efa144c4bb88cf18d904b6286812d05a23b7a0f0d1a50a1602440f0877d288e3bf428982b912ee233c9788183030e3bd4b6d83891e1507867ac8d472211073e8d2968703c21df428b8977119e4bc494682131b5a139c0e74213842e193c14941e1a34a409a0efc2f72536072404881e52036163c6d7930f0dd2077c3be944703c23c4c0c3922b25e2233c4bb85170c1254ec7bd41e18efa144c4bb88cf15264bc40c182472db5077e8d2901e839f440c3be851312ee233c91692f0824f049c7fa4185839a6302093c0631aee0b240c882131c121df401e873909d65674ad898692d0a25d41c8827b22a2049c96d417d8a9e16540d7840327e5021e28280730122124c2b58071aef257ea031cff50066358c04385f10a1e018c286800300e212fc93190dd0006139493088cf12ee19aa038c00321ba00f42748071039e262a031c5ed0006143403190da82b31ddc17641219b4a5d346a740879ac600cc80d815903be0bbc0438121030a18ec0be418589d205f6038803d039e1ea40c24175a5360df48684121807a04842828073012205d4288924312ee25e415288cf24064bc40c1824907820c34759808300b609d45ff96db0b2a05f49d981e105e612b433d862d049a1c042438740861b04840ba851112ee233c978818304920f0493083411de50926282807300b2153c97691ab049212b48d0929a849301642a791ab27d20c34256412189d25e32043cda90492077c048850505de0cc404381211b550cc630488550f5203841e941219b4e34f46b08777029a0bb2070c54d0a8e53dc365865726fd021e2828073012201642a792ed1fda19a432b86cb01c200e4043812085df077c28280910b1e4ecc19f8331222613a4177910f277e3b821a0d10f0caa3ef2177c5050122163c9d997a30d36153c97696c7300e3ccc17792f10c12490219fc5050122163c9d98da9066353dcb1441df8a0a0244258881325d2077c1e8958b2bf64ecc347833f0e021f2c3e186b3105615cc1bb814306d64a6c19883290842013c84a433f8a0a02440ef93b30962562c34786952bf60f442b787010d660cce3d7861708be21da186d2ed0bf25c7a179d63706a90bbeaf086b30b990bb6b4c8d5c82b3056481142e7aed60dbc33d99308533233c4bb8af68527552c7be425d9dca0e4c73f424980b61edc19f82ec848f153c97696430ba5078e72e87771cb1073e1529242830b215403887332c8e53dc2e9818324824bc2038c6090f5201c49bf94f719cd05de669902482eb183c885416b8a9e610a0b1ce1b213e3e7c1c9909a8283578497f8553085a546a08cc7ed262d02b60b18119015a51c49d983790282347cc6e41638a0a01cc048929b048e07c41bc8293028349542b980390a964dcc37a40ada8e21414039809105fe0dd413780ac8277015418681ab02c504c6cac92f88233016437d86f93082546c256937324aa522401c40ad895a495439e403380663f52043d8a70a0a01cc1e682c10cda03e41ac96c880cb140c02a81ab266a2244053855309b6166c19d83290ece1a5c25b40339fea021c05680bd1fea021c05682c900ca00ca072c82b0c99019628680ad00c6184416480ad01ca04640aa85a3027625140e08065039204c419984b10d0a57ec1e085ef176904c64bb897f119e2404a8791571a79019628280730122019494d8329026104ee16480ad01ca1414039809103ca59c4032929b0263408434281e28233143405680630c22))))) (q (q (q (ReplayFast.packedGroup 6 0x215402191890baa4dfc30486352bb10616021817d0c6a120c8d889790a2218242e680a32c8d05f6051873682db04f43d08cd4827b06e442a808f008611ec2868505024e13849bf8635254e120c8d889790a2218242ea840b0c4e5842093c1b91286547a090c7e112de13a4046957d0de618840c240bd90e61e543b140859faa021405e8085027a00cc093816d0242143400e89b500061ea40be8d9e824305b409087a902fa13a4286801d0c75061647b893b0bc904860b681210f52143400e8db7008611ec26097a92b1657ec5ff851112ee256c241863530724dfc160924d17ee01740a18379271a07c2090c7a50a1a00746db804308d62154bd4851112ee25d44bf895b1202120424185390c6a11e4c1c86e92312060c92681c9041a053469e938d024105f642a83190c121444cbd924482db5eb46bb41639ed619047824127824e4082042c13d0066358c0b68163010a0b1c721818513c902160b1816d1ac604f4019847b03be0a9416182bf1c1a27945458dfb12ee25e4042920302fa370c0a6951d001a07620bece0d0006381411d817d1c26066470841df806604f46b1816d02c6547c0ef80532d5a09220efce0d13ca118472341d99bea1914120419988d61bac57b972b12ea55f46ec416382da358c09e803300c2058c163951f31123b74163814d31e6061631a983882c701840b68d63027a00ccc44902f03be0afc0ec80613112000c275816303325d9c7bb81851f91077e03098892a3e076402996ad03be51447ab41df80c2084a0ecc0613112010c0ec814d2eca5144b0c88c30c12256c24085392a4e3da40cc8f0283b30184c448eed03323a020c2c17d1f7505b67048033027a358c0b682c72a3e06140d99265329a0724a7796010c1205340b88ed909c9061678994511d1d05b6019813d1ac6085c0b682c3057e13ac2c7804303b2141c113824707825864a8286090392279c10c9707030a077a123c00309d6010c91a819903c63eec7d692490d220b741c342278c2e27e20ecd11303323efa0b6c0331ac6085c09e951f09d600cc021822702da0f04123950482db04f4a8f815509d600cc021847b0a1a48d40b680532d5e5ab44d38799052a076431a848331e625640a69151289e39a20ecc24b03b21b7c3738691097105b6a8f84eb0086066473e81e328a205b4b0c98f31dfe5f5c38781b31755091e0e48956844f010c11384810a723b8c0a694512c325e047ae422789d625644b191b122a2232c4bc92db0e124f8210bd02102c71dcc2748af712ea454402192352b5e0184113816d2aa24b6c095839105ca0b8c8ac413d827a02f47048033203604f40b191b68427622476e416382c60184b4395eb29de25dc4bc994115a1058e0b184eb008654640e4960125b6052446d94b12e1506662758645231663cc4ac91b122a225e44c44191a556160c5a087bc82c753cc789413d8a1a00cc09e8d77003a5fc209ecd77027a406a0acd035280e3e1209ed02309d25442093c03301b635da06ec1bd00aa153c976984523561d04251960d27162134315838b2eaa5e943fa80dd2bca57dc89b995281cf1ed400340e1850a3e3a032c95100aa01cc04884b125d2157c9a2958b2bf6194c2a3916505d615bc01c881f024e039a031cd8b06ee0dec09e83da80673f54019806301c201941a18159000602f47174159832217c402a8451000605540ac81b32a7e058c272814d1f5a113c84241918a1a16b42f8406580c6038401980651fe905f634887990a06023c0dc951f06524b9c3b284db0dfe273c8c488832a490196281850d003a023cbdc817d032201941098595259a06cc37e953f0331084e286801d017a391c286801d1eb6514477041df9bfa3a0ca288f048333066433999752c3506662a696130ba5061602083c103310196286801d00aa1144bdc80bd00ca06e4c6b953f1f7a391c02084eb221e0a140c28cda8323143400e910482fb5ee402a901b08a205f40c8815503be06ccb56953f06760ce47dd8fe502c61df45f681e3829a39f20efc89903225ee42758061134e1df4289897512f2454490194e70d0d0646bdc80bd0372635ca9f8fbb0efa37b4275851312ea45446698f7e82fb015422897b9017a08840be816302aa064449b81df03665ab419d833503c61df41428bd083c7374c2278e1c83bf383c6ae8dc31c02278c6ed4191b24a407a0bec05508a25ee405e8503011e01942a781b92a3e635c3a082a506760cd41e1817d1c1e08843be8285065a38020bec061324a622488441418d360502070c063017a03820b1c36d0a9a1c72070c063006603847fa85f102c6000c717800302fa60ac86d417d82b2000c02a81b9329e402a0b1c0031c5e000c86e805508a21dcc096815502b206ccb56833b09ca05342718fe482b3139400194511e8d04b6976951f0c6a0a94bfc40e180c600cc7fa812d2036058c0c880e13226391a070c17d00aa11440478e47058e60ac49b81df02b2183c72187a92c52134c07041df9cb6375c70f8dff1bd6278c6ae41599bda05647074191aa0e391a0bec05508a206e497692e92a3e6114ca7953f23823964152833b066a0a5c0f1909507860a14196416380aa058c0aa817d057e5ab4c8983c1033200fc770417d82c605f402a819109d660ac0ef82131cfa514477f421389d60104b67950483bf05347348edf1052) (q (ReplayFast.packedGroup 6 0x5a1c0568155013e2f2a056d87300aa01cc2828091027602b206bc67b226a1a7c127824d06ea1fdc165836880ff1254a45803880630484286801d00e61414048800b00660c2406a821700aa61cc03f991326e64f5c16680d733f26564098929b060e4d2c1e297950ec2546c89a80cb07de12b4018856b2c5d035e9b9866d0a0a024406a807305cd01fe10b812100fe406c4a88617043901fe090821730e6002c0198309053e621c02a85d70a1a00742d180d7020e49744bb897d12f223d493488bb2406020c0a48127064e0c8422a82dd25360724888813d03c201fc00696530b4d04f60f481eb0a0a024406a807306066474a8d85f7095a19f48b286990d7e00e41bf87fb021a0eaa093d873310e041c92e89792406020c4bb92ab054a47fc0c1809f0b4614140488303323a1a6c2a9857b291a14e49b395c6820f143400e98730791035e090821730e6002c0198309053e621c06b929b020e57d44bc9203013e020a083c1e903d61dec2d1987300aa141404880d500e629a4181991d2a3617dc256867d22ca1a64afa8039020e0dfc4be810b021a49a445d91ff054a0c9c22a83ab0ff61afc7dd96a51fd5035e3bd84e930e6621c282809101aa143400e807305ba049c09e95f512ee25f4955926913b20c8419280d728ba4684c9840d7a3fe060c05b82dd0b4661cc02a8505012203542eb801d00e6586c29c98572ad612b42b587cf2c5e1f449a986e90ea2219421992370c1216cc2dc881714360f9406b413d8ef613a41529736824f1dec27485a30a0a0244181991d0af6523429c95f52e6e25dc15292ab23fe588c0c193668243002c7fa406580ca01540fa40bd8d22140c99e959f0ae5021628380bc8017002c28683cb010902e60a68ed0813f05347474087abfe0734319407183664f5c05c400b8592084c0058191010a143400e847b010e027c0908a692d5e24bc4b191b1119625e4038876f0a26139cb3f962d1f9101c6b5781bd059e2184292873732d61be43f980710ced027e0c880870016086428683650c2e1942043c1910016048409e808727ae027c286801d0c760644090808727ae06e416680532d5a04f423d83a10c6a465c0f8409f8372060c286801d0da2010cb25957312be258cb3f88ef11960534a3540878016143400e8fef013e143423d808503220484043813d0016007409384e72cfe3f2413e82a706960b7cb5241278a1a00741d085130c6a25dc0be895b0f42056204fc50d08f6064409080870016007431d819102420144286801d08f605b2043c85500e61414048801d12a252ec043812703661e84260809f036104f6090819108f604f40c28053059a5ab421a81f180e61414048850d003a13040d841858322002c090876f0a1a11ec0c284e7003a021c8184185810a064400581210ede1e0c286801d02fa061481a807180e6141404884930a5601c20bec85526fe136c0c285392c9646c44bc85110c1205f42e8408790aa2544a5d96290df2028c39b80870fe619da09ec12103220244282812709c216444a880850f061dbc005850d003a04f49bf84e70926448a090c50d003a002c10c8daa8017084c042877b09d20e8431a8191008655cc29c800b2ec64a92005c0850322085c005812127ae0884381877b09d20e84afa8979240625f44ec8977008655cc3f0846b048206e4747400b82424f5c0dc818304421c0c3bd84e9074257d44bf890112f2480c4be89d924d225dc02195730fc211ac747853d029a54746d9800b044e020c18881f0844f5c941054121abea0484152951f12f2480c7bd827d054e020c0a68e8682431dec27495f512f2480c4be926912ee2414021957302423dec13e98750106003c11780f52d4a3a1a090c46b2bea13a43bd83a1008655cc4bb89792406241429c89750b462ddc0dc812712a2089c77a8f7f0c1e0482113c27d30ea11240414213810a14348e241918a1a0074109910704260644286801d044e29a44788ee2844f0924109c191044e0214021870309d21decafa83a12ae625dc4be897913b2480c109821714d2091c110825c848f3a44b168f7c8427064410b8a69048e02120c8c191042509763f0846b1d220906a8e814d0a7a002c6d98083061607c20c8d01b042e097411093d70322070c042804309d21dec12095728323085c12e93d7030602143bd84e9074218d411395f512ee0a941ca82a508d60644789425d810a089c3bd804309d255cc2a0825d1fca0a9c73e425d810a089cafa821709d21dec1d0863512ee0a940288395014e060c7f282a508d60a9c77a81918c220642113c2270425092610c8248844f0214a5b8e09044e084a124c50d06c9089e80d8085044e085c5348247808613a43bd86072ae5089e1138fe4848315047bd93d703563a3a113c50d010a1dec113929308f65a1c30e82411ef64f5c166855519ba1e8426042278086021410c82412bea25f493484e90ef655cc0398247044e116c19182dd060e070c1fb42478086021412095f512f2480c274877b2ae614e41d0863500e614140489425254a03547bd93d7059a19c410d87cf06c636ea120d5f512fa49a44d142279a7a15046d14219812a085e95280848427143419741f18de213343a8874f102e187c9b741dfa43a4c820ecc595035e223a0ccc61707c2255c3ce88730ade15ac0f69405088a22b20c2c855030a) (ReplayFast.packedGroup 6 0x12bcb1987f32d16151c38985730c2a0374c4b871f0c525abc97f946d10e221140d996a71556665c40588aa80675a84190800f0066248206ec5010b1e138206bc003201d02e600190f0815b000c82d406580063682005c595001500ce482852680630bd40f38252801706cc2e84009812214140ac8bfe8007002c01992a500060b22003c03f1d1d000e005803306121434066800b006602b40838289000604ec4be4003801600cc01880070006002403281070f021434b2f8a8b0c123fe4047869d2c2227e43a984c10ada164a056c065001600cc18480092d5e0a7c0038107051200c428680ac8013041c0038009001600cc01880b912fa49a41f38fe0801300240038107001600cc14480d712f2480c2b6808281af041c00380b88013001c083969d001600cc01880b900123dd205cc00b0062045c7fb40ad8e06056c2608153195d0236c6b80ec800f001c083800b00660a24001808f00621e0404696af024e3f94490892324d20abc22d8a93240625f4087928b0106144c3048149029a131ca9d83df261e3b72046c107001600cc003828900621e0404681271fca24844919269055e2a4c901897d0106144c0a684c70bc21c5cc058e7c811b041c0058033000e000c047806500621c0c04680ad00122a2c1c2901c815b002c01982890006023c0f18083240625e41c28282811b01cc281808f2d8e0372003c007011a041c00580330512000c04780310f023f9409382af08e2248c08792032202020c1fd814d02823b6a003c107011a5a7480d800b00660a240188781013e001a046d01b0062041c0058033022e3dec004c979240625dc48282890556010426b4007abfa4972001c0070a1a00c43818065001600cc18487b500061e0404690ad097642bc1449547021a25dc4be897512f249a490183e7010641ec0a4814d2d5e3adc854970900123cda046c00700ca002c019800300621434046949f0c6a02b4b5780d7025a02e414495472ff225e415792032dfa3aaa06bc50d0062002c01987810e06001c6418065000643b48458289294a555a056c50d00ca001c046949f0c6a002c019800300aa00c405697f9054a0aac15781151f3502e603285dc815b000c003900c811b001c05680b9001600cc0018031011a0a24aa3897d12f249a490183e701060534842954712f2480c4ba897700065a74a318ec900123992046c00b0066000c274806500621e048708611261a5a7c844897f1d5e5a74a31890103063b347a59157011a05a205cc0ad000e01940058033310e02e4aa389792406020c0a6806500061434745840101ad02e603280070bb902b60038065001600cc001803121da438c14480ad0006045c23889792116480c75781b70172020a056c0070006019487680311f6218fc06b4007842604840568065001600cc01883090e06143400396af01ce635c09e95f512fa49a40838289024d0566ac581b123420c1a09ed6af00ca002c019809f22220a2404188c9027749a40934007815a14340188703001600cc18480650a0a1ed40478781053e621c5648ac5000e04b4b88857b276600c400580330f020194286870306121ed414f81552bea25f4934813b310e2f44c03847f03c504eec438fbb055614a2003c0310e06019400580330a1a0c243da8781053e02b48888fbf08fe26e400340ad815a084a098d8871f76126c722410d86120a7c29a40ad815a002c019810d0262441cafa897d12f249a490180830062002c0199557029a3f94b4e8eda82630194056810d001600cc1449026821b0434098400989d200c4375800b0066160c3de8f5300124b42098c00b006600c43c0925d12fa25e493492030106027cb4e8127801600cc01895571fc9043600580330512041e032901e815b1434018870300ca002c01983090f6a1e0414f9887015a1874b438cb8815b406c018870300ca002c019850d06121ed43c09887053e02b41558c97014630a408384c709d2444492e93190bc1041e018800b00660aac3c0851312fa25e49349203064e080c04140ad801600cc7df95f5001600cc0328031310e1e04286870306121ed414f8ac91f7e170477f8b3712f2480c0f1808280cb02b46bb8213024201941eb82c880cb01940568d7680cb048416481070426204c0324107820e084a085c6750ab21c0429684e0820f04841648073011e1404005803300620c24381805507ba0514258848f1026124434d84a90956194c95086950d8a1b0c2cc86b3043e138401c882b104a043408591ff05a6108cbbf929b10be229a06bc00301ae184480240d7801600cc00180310bce0aacc4f900c815b0254164800b00660c2428680c902424694018800b0066408c14c92d8806300c4164407f8b361382018c50d0062002c8e2803280eb21cca7c876509b6127c9a44063861235b416a9887053e325a018d02100e61414090800b00660c24286801d0062085c02a987300c6644c3369373059a02b4c9b985701ae12b4295807506dd018e00580330612143400e805530e62ffc03985050122041c03184ad24aa01fca7b8547276615ccb1b9471017501fe02a8073012200e4282961b00fe4e64093862a80c70edc02a80730a0a02448b280390262586ca7b8063276504c602a987317fe141404893992342467c093c1b302e9041e80d9873001600cc184829f310e143400e85a30c3a))) (q (ReplayFast.packedGroup 6 0x138203bc5f50be500b600e84fd0dee023c2708171076e347cc2c80c300a200b4c54886f06be546c440934504d209ac68d402d8dee007427e8171076e04c4c2c808f09c2030c257985300ee152c2d0886f1086076417e802d01c50a46047801d09fa2002136c01d09fa1bdc04784e1018605c40dc859105e20a4434b8d4508161752071c0e3115109a63b18767052221bc136826906be00e2177c61b00390bb60b886f708fa107439742c78f4e215430d85d1058e53ea174c6f7003a13f404784e102e2163c26c82e78a5a0b0a172c01d068e215430d97b1090e175216fc6f7003a13f404784e102e2170c051954e85a712f40d142d1803a13f40b886f7096a53f432f80c5158e4ca419a9290820707e45d3810318250a3e00e84fd02e21bdc04093bd0c3221cc3b182d10d9a0a3c06242d1803a4ef430c8873059e213c27e86f702e21d8c04080c5097a0ca434b849f08fa19dc0509348859f007427e86f702e21d8c39788ad114e1b1c1d1868285931d7427042c78ba21754adc852d0ab504be02c84f9095e614c248854b025d0a2e2ca809309c20ea414542c3ac5e0f3c2ac414f8dee007404984fd09c2167c36b817101be06ac29b814e857f18d423e429d8c6a4d8a0a7d701029e0a72009c09327fe004a0eac19f03a9042ec2b810a8207052410482a6811b13f404640ef820606ac0779208856b14e4c2942a7978632041018c14837b1fb4047869d0dfa163c0de82a712ad0abe69991cb02f90a9e3cd99971556202cba1425f8c2a27e212ec4fd0a362bec9a241ed8b2a138437e816904be4b8a0dec1bd2d5e51142e9419989660a9c8d4414389fa16540d780df285e519c33c83bb0c360972018c50707c2255c0a181ed029e00c426f8198854f13f42599928853364bc42642458c2a1e7c0b5984f12ae0f840a1803103d9051625a93450a960154c8f86530cc605143cb84fd05064b8c423886f01c61d8ccca824511510a5e35981f0852b1bfc37e951b09290a4eb8998cf09b625b432386028507016425a991f3102123a13fc6ff061d09ee283846e84bb165404989cf3085094e25797c28493034411c41f58dfa4b8c2b083ec83ab47b404d413780b212bcc2984910aa6152c332981f036104762d1819f1a6d01c61ca807114d203bc27d824681df037c0d58051026e0474afb92b901dd01ae3ba86eb05c213dc22d82af0996272cb5a8921123e075c0ea8a9322a225c438c915d22ea07d48f5863700d6286c951868a848f29a4237424180b22afa11dc4fb02bd01fe27d807e82f70c045f540ef8356037c0bd80ef2e0108dec3d9332843b1eccc8442198136452c5234217832e28e2109c59d0b3e59d4a944079812601e417440f9858203e20c8c7bd11b6539a09dcaef027606420fac6eb252907c602d83d4826f06ac09b41eb860a02e20d8c4af036101c653480708033006400e41e982e211ca0f0c1270691076609394ae8367030400e41a3b0fa00720b8c791003905a62a69974826f024c09b415980b611da014c52f0051055e3e387c30aa6578203cc13500f104ee577805b095e055cb198d750ad619bc2ac41318cd2154c98b40fd807a5412023c2b32bce2354468890911da03f456e8237008e068a096c2b90139049e27e801c81cf039c6bb411788b60a9c18f40e781ae039c7bd4115b28a4082073d96101bb030c7ea40cd8082018413e93ac80030004704901f019a030c06e96af00a6045408b81b32d5a4f5c15280e6822f5abc0618115022e547c15282cd01cf4cdc0734117822a045c090c043337d045e74e94511e410456822907d26660a24170877908b652f2081c23b09f60762073d0670dd61dc48e640cd81ba033427b953f036606e40738115022e05a4021815881cf04eca28812081bb5abc39c80dd0206030c073812705c24ccc4709269025a424cc8984cb221d04b6b57908932265fac875412781864192081c1032a7e0332081c1b30372049a06ed6af0e72037418480cd01ce1de417093330512238446e926912d20c9497b845b2109037639c80dd0186039c081905128b63a72081c0c3257e5abc0dc83df24c6153cafb91a30a3a146c69992b726e10376056953f036606e409640019c12078480f8001019a04c4cb0810309ee023c822804330360a146668cdb20a2418c0e6861501ba05c479041319f4a3e3cc43804311b1040e081996103964112081cfbd1f4a2e147c740018e7201540009809019a039c0818fbb20ca424c170827d2666116c15392fc820760240818131266e606c15390848263606c82841039f1e3d347d640018e720334073800120ca04c48874001820607a4000827f21b601048b441e9a0ce25ac82841038e723e3c7de9a01020504b60968115a8a204520f0c0c301ad05660e69504824f0564a288126836313e4255984d003658ca0c8c4f9095e35d402d81572c66196c295857306fa1a7cacf418599d6326c18e8ce880670b8491894531f41000613f8779055600cc00096a0806709fc1708779055600ca0bec6153341000e00189bc82eb000cc5c416d800625520b4c0032eed05660018ed682a7000c3c241418006184a09ec00321ed04ee0018eb8825b000c769412780063d42090c0031e71045e0018e66822b000c788410f8006404a086c0032031041e00190ce81db000c71d40e789f2023cc80805502ae) (q (ReplayFast.packedGroup 6 0x336a055ce9d046a418a053c6fd0e51028603882c508f901c637b825680db070c606402580063fd200ed1091eb25884881400581264f542ce859f01be05c437b80570cb259d49ca872f0fe26012001c0a9000a0254001828f00e1000e00e8005004a00ac0248003014202a4030806d15a25b84195940109ea23344688f57220245448a792032b6e0b7496f910927363ee403e8149049101b600181710dee0074069809327aa0a44036910922024e6c0cf8fb914f2063c144906280db334c8a882688057442c1119104804b001404a80a91292000c00e80d3000a02840a1802505fa087c46691510056565c884939b1f72061c14e90628057334c7ab4025a216565c7ad40058006140c0508025005601b40028071048e407c02182892b4223048a88f13039a19fcadb4071803a4082036c01d004a00ac0698d77011e030c1fd906720ca1bdc0b898c703960b1c7c7402b804a007406980a1015200ac053806d0dee05c40388a6904da018402180bd01b60a240e580ab199a0d347dc40dba2123d641509092817b010c88198d1220101b6885806d221d029e6d28da700db010cc68402b803a034c00180a1015200ac6c3906720c6023c0388a6904da075c0308cd309ea4f547908fe503d6236c46f857b0316150c30692ab11fe5a442da402b803a009406980c31b5236946d3804319a6236c666895b050a074c6b04025803a034c00184b32f86000c06984b3267a15842b480250036028405e852b0a6246ac9ea8da9221606e4c699104803b02a400e809512923f5406d801d8616035c00e802b00da000c25997c30152000cc2886090142066456881b71e2640740c48fe480570284001802b00db2e1480f402b835612ccc288199267a17bca8c401d8616001618483028007000c05390032d9e05fa001c0050dae408480180a701ae00147fa80a10286166c06f8049003a000c158998d02be23540e4894b2bba65341d6818320360bc47f240038142166c024801d00da13c436b8fe5033a0ae409693f911aa23340e4894b22a2457caee9167075a0bdc41b83f104021c6c1cc800327c9007603684f12ade0724bfb93f8800b03cc05380a9003a2b440c6948511b6233c00296e1280200aa002c0a915a2521446d88cf0142087c85c90b51e76061c1ec8004843f57fca0095d51eb60674152817104523caa00ec0f3014e035c27e80a10286007485390db21ae43540b8828c803b00ac024821f02e20072015d0b9216a42cc12c802a843f01b4278910b006a4412079c0a901e62b44053817f031b0c14853417fa90a236c4678ff52bfe3c4a079c0a101ae050c05380f3056205fc0af81d7203905fe06b84fd214e435c86a879b0519057e2cb9485033e236c96b90b281e7028406b8143014e13f480d80f3214e435c828879f051903ce278806d1fea40740248034814f03cc06b80798526400a028c051011e13f40d580df0b36057c03f827b014e05fc37e83ff02363e1c10f807881e735dc16082f506160c1c06b80a1015203cc85c90b5216601c453481d70c1a3cec0c4907c81e70c1c06b80a101520c3407780f3210a435c86a82a11e8d03ce80e80a915a2521446f88ff0142035c186808f09fa408437b817109c215ec0798465203503cea4288dd2406236c95588e309e2022c8478f2b0c1a03cc0c6818b0086616ca548ed50b6a158cb5140ef80a203ba186ca6920410c2e17a8fd4860f0284054826d20410b068018ff505ea35dc80e81d7060e028402881ab01be0b02183d48511ba25a4901806d09e211ac7ea8f1328ea010caf696452b4252a42b182791b350bd606b82f3818635da146c46b0519092604a819f242214e412497f484b305c485c402b8c1a00aa00ec01d09fa1bdc12c402b833e01b4278846d0116075c2be93fd0056165a146c28d12de4544bb086e905e50b4e278806d27b10b1eb3a986085830184a97948483a74ed49b1418d88d64caa0a7ca6900a20e54166814e81433fd4050809503a60c1c0c640a18582074c0c686f702e2007427e8d3d011e13841498ec705223b7c0e580a11cf909a6466895904d24a32050c0a130c10b06030938903a6063436b82c128a251bc7aa42c18dae1bdc16994511a9d06360c68e8e84275a8c5ca418d831a0b1a0c7c2c1042506360c7806103a6007427e86f701c60634a0088cd22a2453c0548ad127fa48bc7ab418f831e0b1e17a946f2201063e0e9801d031e0c0c16f82c6831f007427e86f701c605c4b778fe5018636940c78d4e84b3566412c82a512b207cc23e430781520a3a182d0d72b2e3d1a0e9cff520423a3c0e9901f232a258c465976485ef5fc483041d381ae0bdc35381d3200612ccbe141d38bae1ce42788043029a5d94a8288c31182074c4ad915122be120c24091552bda591431b89b0860702a406242f785ee3a3a17ec4b32f610bde80e82f58086222a179c4f503ae18342be994729710bc622d883707e10bbeba884d109c10b4e047869c83631a440d842bfaa36614a02ac6f709fa023c9d9805502e212bcc80963310f6095c01682e685271e6c149428389fa0164141991f0dfe21bc3b6429389fa21cc30c829283eb457c12c95ed09b607d2148c79709fa1a4425984a70ec6567c9bd426d84da0bbc14882d284db0bbc136429d853a4f72134d1d5054a0afa0ecd8970f3e0312071c0930b2a) (ReplayFast.packedGroup 6 0x3f54be0828b1fca5aac78940698026007430a804d11b6163c90c87ab0062587c7478ff5048203e4c2a80a0809b007427d80130062587c747828b0099004e034807f20ce004cbf890b8802701fc0308013003a04f430a961f1dc200c4c2a816b309e436c7ad910f2d6e0ec203fc0d72cd200c43758013003a01fc976854f0c6a50a4699972f1062060c7f282b902c101fe034807f1fa901a601884f705c240841589192806f026c8a595928027035c01880132cd2024c01b9105337a418201bc031006e08dc8334037806200dc82280692a1d00de01886eb033e13dc00e808b08d60124ac188d5119a23444a591511206480c8d8968d0af601841959333259259948ca81c9026e0b8caee956f075a3f948eb8087106e00da049c01300ff5fc47fa403787e20fcc22c81fd126601ec485822b3271004eb0f8e8f012a02a4062801d09f6004c02c84af092200dcb70803d0062025c028c8cd22a201361d88f12806f007401e803109ee1ce406f859b1db218a438080371056223c0c08183039266e2009c013318a007201bd61d0e01004e00996e1007a018401884f7012e4fe4466915f039a03cc80f401380b2007427d803109ee1ce404980df0b3601fc01b8fe5009a0ae494688cd22a2457c96d81c9033a5774ca680130c3208742ff84a10ac25b9c98b90d90c6a0862026c03d00624414887909d01c100de01882bd014100c600e961f0152050c8118007004a01443cf8031005e018401e8037220a094c0cf950f21b6233427893fb22a24fe49648f5b03920b74049859b2bba55bc14183fb24da0efc0f38764806f61541224031a04600740a1802500a21e7c05486d7006e01340184037a036408c0128143006e12bc0d18609003a1b5cb0f803d2a1a234c8c78e8f1e260ad4b744037a006408c00e86d701520094028809505a2028c9f78f1305b23edc1428036814743647ac82d9220500de811801d0dae050c01b90d52046050c53c80370c49021e15c97c502ad01e643798a8806b009485d402f9dc6001c770401d803a036c946401da03a0074017803501ae59a403c8ff5309e6154043910f21b61a0409640878a9e13dc15c82b71fca100c7bd9723029203f40ed8f1280f300bc7fa801d006a59a401e806100f2021c810998305723f9415e8fd4810f5f848104035803a00bcb348095015200d47fa81310482629ca80810f0c16041c05c854b278a021c152934d0191021e27b808b251a464c466915f15c21d1cb444035806a00bc7fa4035803a00d406b901d0e72028c257808734023eb4096c1d705a5021e00e80d7203a028c257808681470074b349263006a01e406b812f01433dec043d01f3036400a01ac01d2cd200f403084f727da021c08780350171021e9d3801d2cd2021c80f803d014266fc06e40a1b20a3f52043c7ab01f101e601e8078805f00bc80e4079a0365884789402f805e007480d803d00c213dc01a402fa03a587c747801d005e13dc170919305520c240438f13143a02a42238f7a805f075c00e84f7065606747f282fb054a1ce409688db306e5fc47ea401d803a408a015ced527d641849f78fb6803b001c01e801d221600ac0518079221e6344833401d812a02a406286f701a6009427e801d012613842bd80a9012a0624168817100c2587c9f780a1005e3f94038872f106226a446688d111a64544901918f02ee06a42db8539262e461c76f401d8152009404a818905a21bdc01e801d15a207bc02893ef005e0a14b6b96e1012a3f940e282b3181a0cd46074189815206220c5cd9d2a19062603c80c482ff0094811415fa21e516c86d41578dd60ae48b84145800e40820a1c10d01a7001c0694137804a419c790904520c217ec834412da5b629bc27b910c81e74bdc7a340e3800e408a070c58926a2436a06ec4af20a100de0b884fd0dee00da05ec28901c1029e1569440811b09f40209203120e2bfcc3a402f805e3eda03cc08d00f2029cc918fe5033a02f404d80db919a4544669901c817b0acc7bd40a7800e442c7de806127fa237490180a3230e443a051c00700c2034c0128b89309e18241e082171dc1023600382f301a501e6003802527de4082017c2231f71002e21b8f8e800f001c0288007005e3decaa588d124060184005901b004a035c111901d318a461c80f402f805e001c028c095060500be01280d709fa001c3cf800b2036088ca878061203a23348c6825302ae400c13f81f48017001c06b8025012a02a4030803d001640740ec84af27120914747400b804a13d40eb957b27f23a3c0c383a51e25001e0038703004a02a406b8d771ef6002c80d80c31faa0aac13e8041005e0a7c80f877f0f36325c0518c290336062c7478f13026e0144666901c805f3f5480d80250152631480e8475005e3f940a28e8e80173dec047802509fa02a40618fd504ba09f45c4829f203e1dfc31f800b04be0e949318ad103de147463e400b82aa3a3ca28814d1e262f445e680e3014e002a003c00701ae35dc012808d2f8612bc03c408d81ba407423a802f1fca5a747474007804a1c0c054800701ae02346bb901b0186023c577850700b6163cb5792bf261e4c140f681bd0929023606b80070c2a406a003c02501ae001c6bb808d2035001e06b82f31aee406c012808f01562bbc27e96af257e40740f680a915a213d480f8289000e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c92940778022055c3bc8dab00ee01520abc0110342168c22d83c709fe4c7c3d38c5b1a0e071c0e2860d0026369203bc1a10512116c23e80c302e201dc21e872d109e055c0af851b263e225435a8cfe82bf1a9c6838ca90d6a469c68441579a0a146c67d414f80220ac4a0088d311fe2354934925b119a11ac04484f322ba1dd400386f3120618dc32182270b0a116c5024145818600f47ea8f13320a35ac5749023118640840f488cf2d563f9207ec18701f9050e1bb9420827b00f4013413b8022142c43786ff0ed104de033849c826302840e3412f826204bc5e786b7180104c66038bd10d5a300a097c6a90d622f32096c6a90d6a3022093cb59203d0486336865f053d046686d90d90efe414208bcbc117f208045f7406b802201ac06b411590b205f2087d3852eda45da048c0910021041e15899028207040c0fc82a7040a081c5df40fd9a1e4d6a07ccc010d5e3012079c7e5101503be3e687c50ab503b61888cb281d700f4a8688d12406235448482b701d601f4007c00f01da0a041c1822e81db510c22e40eb871a052c8de40e78c12038e029953281c31d2439d919c81b700f4a86819f2d89035625a8059091d034e30d95d0818b46fc6bd88b080f3347c03c903e81031f0cbe7406d8f4e01b203bc6d7024e1bdc0b886192f8621cc04080c5059e02dc0488711003a215c30098c7038a01dc2ba95f901e2040a036c61b10aa01b2066c09109fe1382064c0d7018f004405f8d768183004406b80c11fa9030e06b80c1002102e614282891f1502c6439879b13d227c43b284df0dfa04fc2e540ab88d623448d888cd007a022427797bb090102a6c4382428147010cb73849d21f23b54240848304b6620a050d1bf0232218a04bc251049900fe13e814d007e0aa40cb85c511aa2344484920311da01ec006800f0a7208cc31a9590812750046ce8db2811f0154a0d847c8117022c24a809102e21bdc397847d0e22167c0d980352a36037cbca941a811705c437b872f08fa06cc01a805b2835021ec45801080db260415295d52dee234426d91b103e61cba035c4ff0b3607940754069ad6646445ca40619b3a560a02ad5a90e21014e06b805189fe0042025c57d2ee9000628484fb00010026257807300b600246ba40418a12035201bc86d078a112c05d403581ae00ce05f80108063621c0638c93063632a2006c04b04fa0534a48800c805f4b048ca402da35e5af417586e6805715c42bb87c706ee202a013d24b2dd900963468084803b02444a74019987a30643ca829e800300040764015804e006c08d401383ca49fa006c03f001900460008e08800f0ac401b40038f5a202437340018006004400080b9005e00440018001002a001c8838013211e4cccca288dd1f6e480cb4e81ce8027000400a80070006441c170877509ee272c48f91512591000606b8013004a004400e801901ce5abc00a80010d4e3fd40358fe4804b038c00a401d8026039c5778000802b007400a82210026039c811401d8022007481082df05ca009200ed0210022007400a800301520104016802509fa1bdc0b8985900aa440c86a8b07005500b60168011003a00540019961005f030c830402d8006441a00ec01501a60434110801301cd005606b80150022408400e8003203500769eb82cd00a6030cb57951f2d5a0b7c00e84350001007684b8ee31eba283c83440018152000200ac0131ac23ef400e802d002a0b7c172402d80063eda00ec025002b004c0738fbe801b053407d4003801a408c06b80030526004406b81450b46009405480552005000e0a2801100060094054814f0059000e00e80072042004400e802501ae13f4001808f0b4602a437b82e902e2030cc2c84e1053e0b9cb0d945f01565f5456881ef310e0054036401da046003600680199faa035c0618010801b003400181151ef5003600682e100224ccc066827d11c2053493481171d1e29a47f2400d9ef6000e00c8f130022035c0618fd50022035c06180032d3a0034012801d0022035c01782e109ee00341668ff5024200c480f86e922dd00be006817e800700342d18557004a006400880d7018602a40aa802f00063cec7348f212b760534170817a8007018401784f7001a2f140018eba805f00340128019006a3b8c4748f5c801b006400880d70b460144034800d0e72001c01794511eb500362d180d700220064028806915de030c09d804d010e00347ac8f4700663c82043cee328a23d7203fc7cb0b3201fccfa85fc80ff166441284e080d30b349eb93a70cda070c28e962a80a3035c00898b30022035cb4e80c300a10136770815f22250066034804d00223fd403f80070032408203fc0d715de407c74785a3204604eca2d900280d3035c0089463018606ac9eb8051a042001c00e404d81ae0044054847b009a000a00ed02120463f943248fd4800711ec2d185570006004406b80c30152408c1808e8f1faa0554170801c809b518c061823b01dd00560d0819b1d5900460098d76801b003400884f7002a00362c186eb09ee06440ee800d11f25fd2018c0310022005600a940e806307343de80b0803b05342a08bea8027035cb0f8e8f009a3c4c009801d007a018427d803109ee067c9fc81c90c3249fa026c01302ba00f401880512e31004e80d801d09f6004cb0f803d009a236c46780691d1e) (q (ReplayFast.packedGroup 6 0x4401c802b00322594257879b1712016caef804f0052407c5ac82bb04d61a8437e84c930ad00e60618031005600644b284af0f3600cc5c480b5053e67e4cac86052bbe00ec07f805500721bfca8d40558186004414f80ff0f3613fc06687670ec614b417c80cb019d00ee00880c30f3613fc90b807b0f921bf445880cd0b7e01e4062970930ad007e00880c3006200ac00c8965095e1e6c0198b8909fe0a9400f829f32b2016c01d930904ce025a01dc0c301220a7c02d95df33f21814cac803b012e098c132813b0ece14bc37e823e8077098410d80cb2ac221bca8d8039807603e480f401f80322e243cd802b12ca12bc0198031003d002e018802b00322594257879b00662e2413a800b003f007c9848126803f030c15297331ad9002e0618275005600644b284af0f362e2400f8039009e002a01cd01f01860244033805f04ea2d6405c930900b6577c0148038803f00440618275006200ac00c8965095e1e6c0198b89016a13fc00f80af00b6577c027802900aa01bc212806280df024435981f1082653a202ac0c3012209d405795df00b622c445786b310ea015429684e10eb2049a02ac01101221fbc014962f02261f3a027c0110122577c015879b003213fc95f8547009e22c42df87d6809f030c976805b006200cc0278859240e130a027c0910022030caef854700b600c4015879b0066006427f88a702d221bc10d836f1272093a00fc03d009e22c4212805504ea007c02d95df0052018e80f8b592612659c048801104d64da415d404f818609d4031804f04e201bc207824b001501be04880c30d6601bc14b80a1262661c401d921f175501be20a8130809f024403186b3007a22bc43a806f009e060c04d88d1240601f401d8059262e152c05081ad052a0b22037c2750ebe049a031c03d00ab4bb401d9392809f20c404880c3002209d4027987100b6577c014901f16b20294144826b032e3a7c08286a0809f030c0cf80a5034e01a483940318066023c048801109fe0154359879b0dee27b4388847d054a215c1a3802b003225942578033171202d402d95df05ce14b403c8353071e0d7c045950b04d6017c059806f02f209d40658183008a030c80f8d871b4601dc6c7402b802200644b284af00662e2406c802b00aa213c43f91a703c2023c98493e28057004406180b5003225942578b89005603643cd803309fe018c9768059262e154c8dd96b923720dd41b983a3052a033403c80df272a167c08d810502de06b40b982db3356013c81d90910212360c0188c910bb631e2031c0c3016a00644b284af171200ac06c803302aa00ec03187e510fe469c08882d52bbe030c3f280f3112e0b5c20e8859080e1564c48814302050446061824b1ada2f7c5e38bdd17d21764088406380322e240198965095e00ec06c879b025a46ec097824b00c504be00c879b171204b48dd8965091200cc257803b02aa03640b0824f261204bc80f412d818600645c4803312ca12bc01d80d90f36577c16a806381860a7c0aa8d6d00c62f545e397d317c102a600884af2b22470cafd407b84ce032a023c289203d00ee1e084390186163480f8ae90421006600880bf0031007e061800bb10e002a00cc1770022030c00c801f0b8e16f42e495df091a1c4416a84b50a320a7c054401f818600440aa8019030602d40e381c10f360f1c17680470d4e12d4577991f0362123416a801f003600ec52e816500f61b9c370800311462254c8a86932a46051a03dc0c30a72055413a83370266030c6b682d51aee026c46880f511da480c5ea8be500f650c490940f5904205342338edc808f030c02380f5053d011e00c81c705da1e6c02380d9112a04b4202824b0153407c031c0c31ada05540318be701522f1a031c0c30b1a0f043bf8062825b030c0e388a301b2225421082d501eb146c6ba40478f3603d409f84890259006607a80470032016414a40198186011c37b861b0f3605ac25a8aef05aa35b400c86e7186a228cc8a8895085234fa00cc0c3003204ce0ab83a7111204cc14d4019818609d437b8d6d05aa1a9c0aa87390dba1d6c349829b07020e7c00c858d17ca2f840b68be28033055400c8bd717c60c545e94019803230b4410819f087100660618019040633620b5c0470dee1e6c28d816a82db1f540b6416b8186186c6ba82d51ada0a7c61a8d3f1a8232d44519915112a10a2023c011018614e430d879b016a0334296851b1aea124402c8155058658bc2ac87f70fd205ec1e0817f053e32d47dd8d4102d63bbc6dc8c4f008e2eb45dd99a7176d05fe061849100b205ec1e081551aea1e6c36e86e705aa35b4349829b073e10a469f8baa82f7030c24880591aea1e6c0bd86dd0dce0b546b6869305360e7c2148d3f187505ee061829f025b32d480f408f8022030c04740f981f2301c60586ab180503e609680f8816b186405a417780b204fe28d849081eb146c24640b5818601ac5c497c3016a577cb0d9317053e055407a81c1128a407c74780bd02ee2ea46119915183903d604880c300d634cca1486d5037e107420d8d6d203e3a3c05e8bc7191203d464740b5af8612bc5c484890163004404884ff0f3621cc05880b5016e180c30084db027e67f20bbc0c3203e0a7c28e80a482e3527497c416ba23636e4233912082c3030c16a415fa8e2470a0abc0c304ce) (ReplayFast.packedGroup 6 0x536c42a97cc8047007c00d803d0782008c31c8eb3212a027422d88d511a2234c934920311fe0c7c6b5820b05ba436c0e480ac8047007c00d8019001618d4011805b0cde196c24780292002146c2e7402980b658cc0da814521b5008e7de843b1dc1007e00f80190a9e00f400580510046052404188c3119e029cb20802901a64252014c54f0051008e00f80190a9e002c02880230053195c3349001275602ba011c01900b2153c942800f30aa034c0118187331d008e31c804500ce03341129084803f00642a7985500b2002c014801f0222600411e960e803f0064005805130aa008c03b8629003e0164007861500fe02c4380402980160144c2a802300ee18a400f854f001e128ca2294290ae1008e2c78254803f153c931800b00a2008c28d85cc8033002c02880190cda023425780bf016a007c02c98530a96037c2b98441019d007e00c801f001619b431a8028803f035400f819f011a002c00c80c30cda0254028804103c605545d481c10f4e2f4403887791f7d0106005866d0cae614c15f8539008204f47dc40d5811a12bc05a80bf0032002c31a8051055210ec8a482151d1e0164c2980cf0a96037a046c00f203e00f40468ed51186233ca86901a811b435400580190cda00f431a950d11a23eb4154808c80334084158801f15d20064801401f801e407a00dc01b05622ba400c8ec680374b6446892032df9005e00f85c4801f031c01e801b2a1a2334044800f0016197c57784b50c6a005c26380d51f7a041c07240d58016197c810800b0c6a031c007801b2d960534154803d2a1a235400b84c524b6067c25a80512c7a1dbc29086092b1a14e406a8e8e802f031c007800b0cbe198c31a805102325b2c0a690211d1e041c00b80d50a96408c2bd92e300ed04665778f7a81cb3efcc6280a91f722b847d640178036031c00782a9001618d413e9149002e5b2c0a6803d2a1a234c8c788d524d223340cf808912063a3c06a85390b6616dc104933a8187030c09040cd81860462048c09101c900460668010806f00dc008401d803a0042004c0090021010604880410021004e009801080ff024403f412781220bba08ec2270021046e061977e8227030c2c6411181221372085c09108150426b8a8010820b024424b40ff82b20042078c0c301e103e606192b68047024401140f381221d02075c091139d037e048941681bb024409a40d98e220042067c0910949032ea698010818b030c6b340bfab16004205ec941002102ee13980108173169c00840b7a86e004205ad5fb002102ce0619744815f024436540ada5360042054d67d002102960618a1c81430244359409781760042045c50b002101f6061906680f7030c83140798186411203bc09109c101ce06182fe80df0be40084063818611a202ac0c305ad013e06180ac807f030c14f403b83ca004201cc0b7002100c603980108037006c0198da3002212d427f92f28037002c32f801b0062613c88240318036002c32f8aef1f7a002c32f83c1007a003c31a827d05524a3400fc8d51602234200dc00f15de12d400586350036007cbd8802990425b2c7db401fb09e406a00dc00b0c6a003c083801b309e441a00dc00f001618d40838aef013e5b2c7df400f81860044019800b15de12d427f92f30f5a4c54c628609005200e483080c3002205542c6811d003e00f4a86930711a623fc10681c90862003c0188539091e006c05d80c320c6030c048803d2a1a234c8c788cd011204742c6865f0d4e2e54419803f00760b546b68bab17c607040ba98930d722fa201fc0c30afa5dd4828403b818641a2007c01101864c1c01e950d11a623fc10684310392463c466896f08aa18d438d86630ca64694ac595fb0d8a158492a800f0afa2e540e888311152219422685e32f7e13cc792400f818600f4a8688d1240623544848f93056e003c0758277046100e600880c3318a13fc25a92f30066035429c802b1b0e00c6061813d20c500ae06190608053030c005865f20cd006600884af2bf600f400586350efe026446a919b24b60b748be929b0dd258dc066400b818e00c4005849100b23a3a005c00b0032407c014802b095e400a018c0310016006480f8029005600f4074814d007212bc041818b21a900e60618155003235d414f8bc880630044061800b0032407c014802b09fe4bb4018803b00721dbc3bc80dd23b100ee9768e8e8073030c00892ed02aa00a400c901f0016053401c829f1aea577c004851d14960a8c07c4039a5da05545e8851d179100c606180110016006480f8029005641a486e8ee3001200fc7df402b807a45a481140298022030c00c901f017e002c05e82891aea361c83480dd007a516c97b8e9d12ce4bb409c4019802202fc00584ff096a647c246801b00b200a405d98c5262a4bcc3d696390c12615cafd8443100a22540e4853900321cdc1528d7701ea075480d4029802212d427f92f30022030cc8f8059096a1234577800b30ae6314014851f0056331413795fb0152332c1bb829b0dcd00ae06186e10dba098c404829a80530044c62991f00b212d42468aef001613fca99988b00521fa400c40298022030cc2b80290d9233140b886e28053030c0af401f8186361a00cc0910215002e019801917121e6c01580310016007c01c80290186407c16a8c9519321ad464b40298122))) (q (ReplayFast.packedGroup 6 0x3c019804108b600aa020c01100123b6c84794dd082e435402e84b3003202f2007c00f019d00be41988e4801f407c01980c108b6010421c802f0f4e0304021805b1186256c028946f001e120c69c8d350c6a10ba028c0111af100be0088439005e36c4a378d428083004406080330012014405180410119014600880c108b663d43d380c1279a02349ee8635029a078c2178eac809b214c3fc403f8f5a18642b78876806f018487c4029aa1e23448d8813d007a14ec9c380250905008e008901a803f00d402a401b8dd6053a008c0d3006a00440c1806528022344901801b01ae023480f9177257a400a00dc0c101a600d4008818300ca500446891b100da006c80f91952041006e01a806501a601b4008809f037618e4ad28539035e060ca0088d1240623348af88d5129605340a480d70b464af49ee863500363d6c86d9095015e019c9c3845b04ea008c7de95f122160d14b3594288037035c95e9003006a0194008818301a6035c9ee863700da027c0dd86392b4a1f8431a87ad0d4e06bca0088d311fe23348af8089029a052c0a8861b08d6168c033938504ea09e400d94132dce127433e91290dbe26ec4e089c3137e20244c189ad127a28542a281410856115c433820f00c6342cb36913d19ed006e3f0915f0b4613b400f801b2ae9007615880f680371bbc49d40198d1e02fa00ac18702cd004606980110b2a01b403c80c9009a372c2e7401180da01e406b80330012004400c80550036007400a8064803b004406b800900da00742c786151a6602049a480288037055469d856d1755006606b803300ca035c0198011001200646cc806d00f200f404d88d111da006c06b8011001201b403c80210062282475d403181ae002479d402181ae002485a401b81ae0024699853902023a3a00cc0d70192045400ac011203a01b403c95d511a246c402180d70032465480f8015304e3b1c5048f46802b005c00a40199dc228247ad4015802a1bac07e8f12802b3d745048ee28023035c019806501ae00cc036801502c2015c02a835d00f2034caea88cd0022006480f84b3022a048c05a4019abaa2344901805b0292569429c9722802311ac06b803300da00540b080550012006400884bd2f61006606b806d0032408481186eb1e2655f480e4011a596015cc97835d01ae014414c801b002203ccb9180212f66033412740118aa216ec008401b80a2042c2ea401580da01e400d801500e6407c0238c19006200fa00ac0d7006601940609003003601b403c809b11a2480c0339875003601b403c801501ae00247fa809b119a00f403388d12362457c07480d70b46120456580770a723bfc69980231f71006e00a806d00f2006c0218037018203240c38f47270e3bfc03bc1df2ba900de01b80c080e74af406b403781ae006c03680790066002401892bd00e500c606b8051006200dc00a835d10b2109a039c06d02b6621c01f8c9500fe061c31e401b81ae002479d80d700665b4200ac01501ae00cc6a44015802a035c0368079018e026c46a894b0036186c06b8d331872173c2ea8591106201dc619807301e25cec8488573186d01de1048201175643a4607407398660fd404e8124803714e400d404d8c36035a00dc0d700da01e406380092b4a3fd200ac0d700a201b403c8033001200542c7817d00ca34cc41880a10a72022cad2923900363ffc0038ffc802b0dd41bb80d700a2049c03680790012050c0488073072e0e8c30d8015023e025c2a885492386042c08d92e3009a5ec403b84bd0b7e1a9c0618bab025202c461c40c381862ef40fd8bde818707dc1028c7e80e702441b9837506ee01b403c807307de0d641ad80c3008e30645e3820306cd030e039835b073a0d641ba837706e60fbc048814300da01e406b80330012040c28f851b2f6a030a039c09102860dcc1ba80d700a2005408f80970aa2152403992e300ee16ec081409186e6035c028812701f20e6c04840d58012035a036c0c900da034e06b80cf80123fd2036c06d01ad033606e86048187345c61a409187c63f92008d2e3002101f613a81492ebd01e601a80788093012487c9673090501e603280790562030203cc09100f9006600e8615001201e43808859003203bca144091ad82019201bc091006d02c60ff814d1822484c60b40afa1f2436a054c0c105624a34468920321f24372053c185014e03b467e40a786260c5465340a39722103204ec0f1226d00060848873010a136c0004065818e0192049d387014500960cf8024805b32fc016408b811603aa000c0010acd01a60cf8068811b024c060408180120aba03fd7d902c500be01780c080f3000403f40718116064a02dcdb30181006600c80d680b335ac060404f8002180a026c0312715011e14480c0808b043400490ba80830f0421c82b1140215b2014c0810bbe156a012d50f11a6463c466808901b6084c5704023a29e1f8427696d52d761264310881b1275007e3f0806709da591424c89030c3e161c49d401b80f2002402740198376045200bc4b30151003ead38db280171bf40124009818e003c004804701810026060800f203e00640058051003e006c00b84870fe6151c011800f001618d4770843b1f7a03fc004804c8047195c0574017803e006404a800b0c6a008c3368029253a027cb6d8f7b007a0aa400b40298c36) (q (ReplayFast.packedGroup 6 0x2600080c1000a4b6446891b1240623544a582b10046435c8488fb9009220dc1a28032800f034c0028703000e00d40328023033e030496c88d123620ac400985d700d621cc0048037003e01c46208c3115e620645089649117214fc29d8e3c8013004c0038873001e003400580d30182001401a806525b223448d882b10046002405b803f009e136cb2488b9010a041429c86070c6a1b341b0804c801f1a4c03787648013004c4048462800f001c01a80650002030400292d9119a02240118009008a009c02580208013030400292d911a246c4158802308d6462cad288b90a76002400080c1000a4b64466808900464374bc290d68013008c004802522190026060800525b2235492d80230dd602acac940078002030400280230bae00d4006800f0196019404492d90562067c466801104f20a1c00b80092b4a22e431b90030112030400292d9119a005c469918f11a2480c8a7802322ee052cbc39163132a20cc2c0802f127a001c0ff8f5d0766005200bc001000a008c01880453396009a007c561001e1584004c0010182008c0028a8f28de019474792d90562067cad2800911aa234445c85390a7e14ec4a592030c6a004400b85a9000e43747df810f068a0d740199096802f030400292d911a6463c466915f0c3e008c0cf802f126a26cc4df96e727a5004600080c1000a4b6446a9269056202a43ba801880130004060800525b223348af80092d12400a007c0650002030400292d9008a2d6c0134009800204dc86e40018182001400088fd119e4b6406440018002001438180788003007400780bf0d2a02d400b80090046001401a80c925b2067c46a92690072006400d804304ea0b740a480ad013e004c0008c5f19be00a40088fbf082202cc22283970081007600180c8801300240028775002e408a004c0090009000e002801d203d000600286eb0eea003c05f8695016a004c96c810724ee235431a883124d2006400d827505ba000c056955908a6111400088ac800b0014064400181ae000498f401d80020072008c0d5002200b2001c00301ad005e00b80d68087000408e4041802208b201fd89501ad00e600096a8806f00440e2403380020fd2014c00119f9009e06a90a680370004191401980020c9a009c7ad01ad003e25980d6801b186406b40058046035c0699021001a0304ac188d12362003c0028047203e0a1c13e827904ea234c47f92b108d600f424196490a76004c25990028027035c0008635033e40843d3808901c6039c3739307041e228c44a888902564c7c6818d01087e1694b51893312e6276c3a18152801f035c01c80d2800b000402980c12b06234400288d524d20c7c16e88d311fe480c00781c9012e017c941400f8002014c0cf820f04161824306821121ae06540098f46800b035c00080c12b062354934831f05ba234c47f80ad0392001480f84b301ce5e6a002c0010182560c46a9269063e0b7405681c9064e23448d888d311fe4f349be8779032a000406b80ad03921e9c0cf820f0c1218340438e8f017201d406c8f571f7205bc002400d80220304033846d007a025404490210046543c46688d122be480c8d8805901a64e1ca6e91770126120c24081490296148c31a87e10a7200a47479141132226344db864b0c46187c45b968901a222d40ae8239011e3efa000c00101ad00263bf901e800303040048ff5001a011c80f800108b63f92006c45b1fca00cc032800d003600e4aea88d1240600dc7bd8001203e020c5c881fd0406004488292110a72599c19e8f5a8003004480d803300ca006c00780371ef600e4aea88d311fe23348a7846b0112115400090212006408c00c9785203900063d6800d06ba00cc032803d08aa02ec00b802721ae186443997c3115e1b4c40486db0d9a5034000402786ba015c30680270a72599ca1e8f46806f00cc032801b1ef6215c0068455059666243d880368073004401c86352036067c9ee4039814a0a9403c80378f4e58aa007c0110066019400780372035003e019806508aa09d4023831d062e407caea87ad11a2480c8bb820903fa003c28d80a70072321200dc01b019d00ee034870715c1006e0198065270e400c01980650552575446891b1280e407c00b90230066019415495d511aa496c00d90d32041006625980bf0d2a02d400c856b108e00fa00dc011203600cc03282a92baa23448d89407203e1e8c30484b3277a02d42b0801704fa408c15495d5119a11ac00d901c805700f401b848322ee01f4240401b92de15f40448a5909e603842f1400f801e006c18e8039190d006e01c8c7a801f003c18e83151939003e6768311197100360088033001211542ab8155001a1864747809f00ca065c0078117176600ec0e0400f8022033c019800d00ca3a3ca6e8619001e1eb40048455018a150422d908f21aa12cc00c80b5017e15ac2b786951aa1003600880090aae033c021800f0f5a00cc032800d005603141b882b101322344901809f22ee181c0088edb220243540cb80170036441a015c0110056044c1e082b101e900ae0aa8bfb008200448828edb00560ac4242870d032e116c5ed8bfd1766107484740418086560c0cf802711a23a3c03d920311da03ec18e9490801b033c00780410182116c74780c12b0623444769203033e15040d2800d2122105c7dc40418022) (ReplayFast.packedGroup 2 0x10192000c0604001806a019406980070182001496c88d12362480c01e802300120004a4991770906027c0058fb906ba00aa005c0c1000a4b6446682b1011200ec01140018002400a004c0050e06007c011819f0002030400292d911a6463c46682b1011227bc45c800900d259443838ae12109)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41862 : (runProg 6 (evenMask 217) (s41862,get4 s41862 0) p41862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have good : Claims4 f s41862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7597 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R u16 Z787 16),Z3866,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1532,Z5042,Z1532,Z1532⟩,⟨Z2431,(R (R Z7096 u21 21) u85 85),Z2431,Z2431⟩⟩,⟨⟨(R (R u4 Z165 4) u36 36),(R u128 Z3292 128),Z7693,(R (R u4 Z165 4) u36 36)⟩,⟨(R u4 Z1003 4),Z4182,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5261,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2600,Z7210,Z2600,Z2600⟩⟩,⟨⟨Z484,Z3475,(R (R Z7818 u44 44) u108 108),Z484⟩,⟨(R Z1197 u85 85),Z4374,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1995 101),(R Z5715 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2748 u85 85),Z7314,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z670,Z3707,Z670,Z670⟩,⟨Z1394,Z4668,Z1394,Z1394⟩,⟨(R u37 Z2284 37),(R (R Z6969 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2875,(R (R Z7497 u21 21) u85 85),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z3137 121),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u65 Z22 65)⟩,⟨Z883,Z4052,Z883,Z883⟩,⟨Z1548,(R Z5078 u36 36),Z1548,Z1548⟩,⟨(R u57 Z2493 57),Z7128,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u72 Z285 72),(R u128 Z3308 128),Z7724,(R u72 Z285 72)⟩,⟨(R Z1040 u68 68),Z4232,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1800,Z5348,Z1800,Z1800⟩,⟨(R Z2644 u123 123),Z7233,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z509,Z3546,Z7843,Z509⟩,⟨(R Z1224 u8 8),Z4472,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2058 u102 102),Z5854,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2781,(R (R Z7336 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z687 16),Z3749,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1426 91),Z4720,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,(R (R Z7009 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u128 Z2896 128),Z7519,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3184 u64 64),Z7643,(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,Z4112,Z922,Z922⟩,⟨(R u91 Z1580 91),Z5101,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2557,(R (R Z7152 u44 44) u108 108),Z2557,Z2557⟩⟩,⟨⟨(R u72 Z389 72),Z3351,Z7757,(R u72 Z389 72)⟩,⟨Z1134,Z4292,Z1134,Z1134⟩,⟨(R (R Z1870 u68 68) u108 108),Z5408,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2673 u36 36),Z7253,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3591,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1247 72),Z4546,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2135,Z6913,Z2135,Z2135⟩,⟨Z2813,Z7358,Z2813,Z2813⟩⟩,⟨⟨(R Z719 u80 80),Z3791,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1496 u89 89),Z4928,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2362,Z7039,Z2362,Z2362⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7552,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3204,(R (R Z7667 u44 44) u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z964 91),(R Z4150 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z5172,Z1643,Z1643⟩,⟨Z2580,(R (R Z7175 u21 21) u85 85),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z441 65),Z3388,Z7783,(R u65 Z441 65)⟩,⟨Z1158,Z4326,Z1158,Z1158⟩,⟨(R (R u101 Z1904 101) u102 102),Z5490,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2696,(R (R Z7275 u44 44) u108 108),Z2696,Z2696⟩⟩,⟨⟨Z630,Z3639,Z630,Z630⟩,⟨Z1352,Z4612,Z1352,Z1352⟩,⟨Z2170,(R (R Z6952 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2852,Z7384,Z2852,Z2852⟩⟩,⟨⟨Z761,Z3829,Z761,Z761⟩,⟨Z1513,Z4960,Z1513,Z1513⟩,⟨Z2401,Z7060,Z2401,Z2401⟩,⟨(R u57 Z2954 57),(R (R Z7578 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3096 128),(R (R Z7601 u21 21) u85 85),(R u1 Z7 1)⟩,⟨(R u16 Z796 16),Z3875,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1536,Z5048,Z1536,Z1536⟩,⟨Z2435,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u128 Z3296 128),Z7701,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u4 Z1008 4),Z4192,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1753,Z5314,Z1753,Z1753⟩,⟨(R Z2616 u59 59),(R (R Z7217 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z491,Z3495,(R (R Z7823 u44 44) u108 108),Z491⟩,⟨Z1201,Z4400,Z1201,Z1201⟩,⟨(R u101 Z1999 101),Z5735,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2760,(R (R Z7320 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R u16 Z674 16),Z3713,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1398 27),Z4678,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6976,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2884 u64 64),Z7502,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3144 121),(R (R Z7620 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z896,Z4064,Z896,Z896⟩,⟨Z1552,Z5084,Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z7133,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z300,(R u128 Z3312 128),Z7735,Z300⟩,⟨Z1107,Z4248,Z1107,Z1107⟩,⟨Z1813,Z5366,Z1813,Z1813⟩,⟨Z2648,Z7238,Z2648,Z2648⟩⟩,⟨⟨(R u27 Z515 27),Z3563,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u72 Z1230 72),Z4490,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u57 Z2076 57),Z6885,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2790,Z7344,Z2790,Z2790⟩⟩,⟨⟨Z691,Z3757,Z691,Z691⟩,⟨(R u91 Z1430 91),Z4905,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R (R Z7019 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u128 Z2900 128),Z7526,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3192,Z7647,(R u1 Z42 1)⟩,⟨Z930,Z4124,Z930,Z930⟩,⟨(R u91 Z1590 91),Z5115,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2562,(R (R Z7156 u44 44) u108 108),Z2562,Z2562⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3357,Z7763,(R u72 (R Z402 u68 68) 72)⟩,⟨Z1138,Z4299,Z1138,Z1138⟩,⟨(R u37 Z1881 37),Z5427,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2679,Z7259,Z2679,Z2679⟩⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,⟨Z1321,(R Z4560 u36 36),Z1321,Z1321⟩,⟨Z2150,(R (R Z6919 u21 21) u85 85),Z2150,Z2150⟩,⟨Z2821,Z7365,Z2821,Z2821⟩⟩,⟨⟨Z724,Z3810,Z724,Z724⟩,⟨Z1501,(R Z4942 u36 36),Z1501,Z1501⟩,⟨Z2371,Z7044,Z2371,Z2371⟩,⟨(R u121 Z2939 121),Z7559,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3233 u59 59) u64 64),(R (R Z7671 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),Z4158,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1653 u80 80),Z5176,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2584,(R (R Z7181 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨Z459,Z3412,Z7789,Z459⟩,⟨(R Z1170 u21 21),Z4338,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),(R Z5532 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2700,Z7281,Z2700,Z2700⟩⟩,⟨⟨Z643,Z3645,Z643,Z643⟩,⟨(R Z1356 u89 89),Z4636,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2196 u59 59),Z6956,(R Z2196 u59 59),(R Z2196 u59 59)⟩,⟨Z2856,Z7389,Z2856,Z2856⟩⟩,⟨⟨Z768,Z3837,Z768,Z768⟩,⟨Z1517,Z4965,Z1517,Z1517⟩,⟨Z2409,Z7065,Z2409,Z2409⟩,⟨(R u121 Z2975 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3110 57),(R (R Z7606 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z3882,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1540,Z5060,Z1540,Z1540⟩,⟨(R u16 Z2450 16),(R (R Z7104 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u128 Z3300 128),(R (R Z7713 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1022,Z4208,Z1022,Z1022⟩,⟨(R Z1761 u102 102),Z5319,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2626,(R (R Z7221 u21 21) u85 85),Z2626,Z2626⟩⟩,⟨⟨Z498,Z3512,(R (R Z7828 u44 44) u108 108),Z498⟩,⟨Z1206,(R Z4432 u36 36),Z1206,Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5774 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2768,(R (R Z7324 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z678,Z3721,Z678,Z678⟩,⟨(R u27 Z1402 27),Z4686,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z6986,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2888,Z7506,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3158,(R (R Z7625 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z905,(R Z4084 u36 36),Z905,Z905⟩,⟨(R u27 Z1559 27),Z5090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z7139,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z324 u8 8),(R u128 Z3316 128),Z7746,(R Z324 u8 8)⟩,⟨Z1111,Z4264,Z1111,Z1111⟩,⟨Z1847,(R Z5377 u36 36),Z1847,Z1847⟩,⟨Z2654,Z7244,Z2654,Z2654⟩⟩,⟨⟨(R u27 Z528 27),Z3570,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u72 Z1235 72),Z4524,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2102 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2802 u102 102),Z7349,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z705,Z3775,Z705,Z705⟩,⟨Z1457,(R Z4911 u36 36),Z1457,Z1457⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2904,Z7537,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3196 128),(R (R Z7653 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z934,Z4132,Z934,Z934⟩,⟨(R u91 Z1597 91),Z5125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2568,Z7161,Z2568,Z2568⟩⟩,⟨⟨Z406,Z3375,Z7771,Z406⟩,⟨(R Z1142 u85 85),Z4310,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2685,Z7263,Z2685,Z2685⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z3615,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R Z1330 u25 25),(R Z4576 u36 36),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,Z6926,Z2162,Z2162⟩,⟨Z2830,Z7373,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z728 16),Z3816,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1505,Z4948,Z1505,Z1505⟩,⟨(R Z2379 u102 102),Z7048,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2946,(R (R Z7568 u21 21) u85 85),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3240 128),Z7676,(R u65 Z126 65)⟩,⟨(R u91 Z982 91),Z4163,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5183,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2588,Z7185,Z2588,Z2588⟩⟩,⟨⟨Z471,Z3420,(R (R Z7797 u44 44) u108 108),Z471⟩,⟨Z1181,Z4348,Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z5596,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2712 37),Z7288,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z650,Z3663,Z650,Z650⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4652,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6961 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2860,(R (R Z7489 u21 21) u85 85),Z2860,Z2860⟩⟩,⟨⟨(R Z773 u80 80),Z3854,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1524,Z5005,Z1524,Z1524⟩,⟨Z2417,Z7084,Z2417,Z2417⟩,⟨(R u121 Z2979 121),(R (R Z7588 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3118 57),(R (R Z7610 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),Z3886,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,Z5073,Z1544,Z1544⟩,⟨(R u128 Z2469 128),(R (R Z7121 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u128 Z3304 128),Z7718,(R (R Z270 u8 8) u38 38)⟩,⟨Z1033,Z4224,Z1033,Z1033⟩,⟨(R Z1787 u36 36),Z5324,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2636,(R (R Z7225 u21 21) u85 85),Z2636,Z2636⟩⟩,⟨⟨Z504,Z3538,Z7835,Z504⟩,⟨Z1214,Z4448,Z1214,Z1214⟩,⟨Z2054,(R Z5780 u36 36),Z2054,Z2054⟩,⟨(R Z2777 u38 38),(R (R Z7328 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u16 Z683 16),Z3743,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1422 91),Z4700,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R (R Z6994 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2892,Z7512,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3179 u64 64),Z7633,(R u65 Z34 65)⟩,⟨Z909,Z4098,Z909,Z909⟩,⟨(R u27 Z1566 27),Z5095,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z7143,Z2548,Z2548⟩⟩,⟨⟨(R u72 Z335 72),Z3322,(R (R Z7751 u44 44) u108 108),(R u72 Z335 72)⟩,⟨Z1115,Z4284,Z1115,Z1115⟩,⟨(R (R Z1866 u68 68) u108 108),Z5399,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2662,Z7249,Z2662,Z2662⟩⟩,⟨⟨(R u91 Z546 91),Z3577,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1241 72),Z4532,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2117,Z6906,Z2117,Z2117⟩,⟨Z2806,Z7354,Z2806,Z2806⟩⟩,⟨⟨Z715,Z3784,Z715,Z715⟩,⟨Z1476,Z4917,Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z7031,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2916 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3200 128),Z7657,(R u65 Z70 65)⟩,⟨(R u27 Z944 27),Z4142,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u16 Z1618 16),Z5141,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2574,Z7167,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z424 1),Z3382,(R (R Z7778 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R Z1146 u85 85),Z4318,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1899 101),Z5460,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2692,Z7270,Z2692,Z2692⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3632,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1347,Z4596,Z1347,Z1347⟩,⟨(R Z2166 u108 108),(R (R Z6946 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2843,(R (R Z7379 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,⟨Z1509,(R Z4956 u36 36),Z1509,Z1509⟩,⟨Z2388,Z7054,Z2388,Z2388⟩,⟨(R u57 Z2950 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3251,Z7685,(R Z139 u68 68)⟩,⟨(R u4 Z995 4),Z4174,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5193,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z7204,Z2592,Z2592⟩⟩,⟨⟨Z480,Z3449,(R (R Z7801 u44 44) u108 108),Z480⟩,⟨Z1193,Z4360,Z1193,Z1193⟩,⟨(R u101 Z1985 101),Z5661,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2732 101),Z7309,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z665,Z3691,Z665,Z665⟩,⟨(R u91 Z1387 91),Z4659,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R (R Z6965 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2866,(R (R Z7493 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z780 16),Z3861,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1528,Z5022,Z1528,Z1528⟩,⟨Z2424,Z7090,Z2424,Z2424⟩,⟨Z2998,(R (R Z7592 u21 21) u85 85),Z2998,Z2998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3076 u44 44) u59 59),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u1 Z4 1)⟩,⟨(R u16 Z789 16),Z3868,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1533,Z5043,Z1533,Z1533⟩,⟨Z2432,(R (R Z7097 u21 21) u85 85),Z2432,Z2432⟩⟩,⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),(R u128 Z3293 128),Z7695,(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1004,Z4184,Z1004,Z1004⟩,⟨(R (R Z1735 u36 36) u38 38),Z5264,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2604,Z7212,Z2604,Z2604⟩⟩,⟨⟨Z485,Z3486,(R (R Z7819 u44 44) u108 108),Z485⟩,⟨(R Z1198 u85 85),(R Z4384 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1996 101),(R Z5716 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2753,Z7315,Z2753,Z2753⟩⟩,⟨⟨Z671,Z3708,Z671,Z671⟩,⟨(R u27 Z1395 27),Z4672,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6971,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2878,(R (R Z7498 u21 21) u85 85),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z3138 121),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u65 Z23 65)⟩,⟨Z887,Z4054,Z887,Z887⟩,⟨Z1549,Z5079,Z1549,Z1549⟩,⟨(R u57 Z2497 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u72 Z287 72),(R u128 Z3309 128),Z7728,(R u72 Z287 72)⟩,⟨(R Z1041 u68 68),Z4238,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1801,(R Z5353 u36 36),Z1801,Z1801⟩,⟨(R Z2645 u123 123),Z7234,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z510,Z3547,Z7844,Z510⟩,⟨(R Z1225 u8 8),(R Z4476 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u57 Z2067 57),Z5857,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,Z7337,Z2784,Z2784⟩⟩,⟨⟨Z688,Z3750,Z688,Z688⟩,⟨(R u91 Z1427 91),Z4724,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,(R (R Z7016 u44 44) u108 108),Z2329,Z2329⟩,⟨Z2897,Z7520,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 Z3186 128),Z7644,(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,Z4114,Z924,Z924⟩,⟨(R u91 Z1584 91),Z5104,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,(R (R Z7153 u44 44) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z395 72),Z3352,Z7759,(R u72 Z395 72)⟩,⟨Z1135,Z4296,Z1135,Z1135⟩,⟨(R u37 Z1878 37),Z5409,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2674,Z7254,Z2674,Z2674⟩⟩,⟨⟨(R u91 Z557 91),Z3593,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,Z4548,Z1249,Z1249⟩,⟨Z2137,Z6914,Z2137,Z2137⟩,⟨Z2814,Z7359,Z2814,Z2814⟩⟩,⟨⟨(R Z720 u80 80),Z3792,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1498 u85 85) u89 89),Z4930,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2365,(R (R Z7040 u21 21) u85 85),Z2365,Z2365⟩,⟨(R u121 Z2931 121),Z7554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3209,(R (R Z7668 u44 44) u108 108),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z967 91),(R Z4152 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1645 128),Z5173,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2581,Z7178,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z443 65),Z3390,Z7785,(R u65 Z443 65)⟩,⟨Z1167,Z4328,Z1167,Z1167⟩,⟨Z1958,Z5503,Z1958,Z1958⟩,⟨Z2697,(R (R Z7276 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z634,Z3641,Z634,Z634⟩,⟨Z1353,Z4616,Z1353,Z1353⟩,⟨Z2181,Z6953,Z2181,Z2181⟩,⟨Z2853,Z7385,Z2853,Z2853⟩⟩,⟨⟨Z764,Z3830,Z764,Z764⟩,⟨Z1514,Z4962,Z1514,Z1514⟩,⟨Z2403,(R (R Z7061 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u57 Z2956 57),(R (R Z7579 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3102 u108 108) u123 123),(R (R Z7602 u21 21) u85 85),(R u1 Z8 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z3879,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1537,Z5051,Z1537,Z1537⟩,⟨Z2437,(R (R Z7101 u21 21) u85 85),Z2437,Z2437⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u128 Z3297 128),Z7703,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1011,Z4194,Z1011,Z1011⟩,⟨Z1754,Z5316,Z1754,Z1754⟩,⟨(R Z2618 u59 59),(R (R Z7218 u21 21) u85 85),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z492,Z3508,(R (R Z7824 u44 44) u108 108),Z492⟩,⟨Z1202,Z4416,Z1202,Z1202⟩,⟨(R u101 Z2000 101),Z5737,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2762,(R (R Z7321 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z675 16),Z3716,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1399 27),Z4680,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),Z6978,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z2885 u64 64),Z7503,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3149 121),(R (R Z7621 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z898,Z4072,Z898,Z898⟩,⟨Z1553,Z5085,Z1553,Z1553⟩,⟨(R u121 Z2523 121),Z7134,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z321 u8 8),(R u128 Z3313 128),Z7736,(R Z321 u8 8)⟩,⟨Z1108,Z4250,Z1108,Z1108⟩,⟨Z1814,Z5369,Z1814,Z1814⟩,⟨Z2649,Z7239,Z2649,Z2649⟩⟩,⟨⟨(R u27 Z518 27),Z3564,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1231,Z4504,Z1231,Z1231⟩,⟨(R u121 Z2093 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,(R (R Z7346 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z702,Z3760,Z702,Z702⟩,⟨Z1446,Z4906,Z1446,Z1446⟩,⟨Z2342,(R (R Z7020 u44 44) u108 108),Z2342,Z2342⟩,⟨Z2901,Z7528,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3193,Z7648,(R u1 Z43 1)⟩,⟨Z931,Z4126,Z931,Z931⟩,⟨(R u91 Z1591 91),Z5116,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,Z7158,Z2563,Z2563⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3359,Z7764,(R (R u72 Z403 72) u80 80)⟩,⟨Z1139,Z4300,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5431,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2680,Z7260,Z2680,Z2680⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z3603,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1324,(R Z4564 u36 36),Z1324,Z1324⟩,⟨Z2152,Z6921,Z2152,Z2152⟩,⟨Z2824,Z7366,Z2824,Z2824⟩⟩,⟨⟨(R u16 Z725 16),Z3811,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1502,Z4945,Z1502,Z1502⟩,⟨Z2374,Z7045,Z2374,Z2374⟩,⟨(R u121 Z2940 121),Z7562,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3234 u59 59) u64 64),Z7673,(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z4160,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5177,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z7182,Z2585,Z2585⟩⟩,⟨⟨Z460,Z3413,Z7791,Z460⟩,⟨Z1173,Z4342,Z1173,Z1173⟩,⟨(R u37 Z1962 37),(R Z5547 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2703 37),Z7283,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z645,Z3649,Z645,Z645⟩,⟨(R Z1357 u89 89),Z4644,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2207,Z6957,Z2207,Z2207⟩,⟨Z2857,Z7392,Z2857,Z2857⟩⟩,⟨⟨Z770,Z3839,Z770,Z770⟩,⟨Z1518,Z4970,Z1518,Z1518⟩,⟨Z2412,Z7066,Z2412,Z2412⟩,⟨(R u121 Z2976 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3111 57),(R (R Z7607 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z3883,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1541,Z5062,Z1541,Z1541⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7105 u21 21) u85 85),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u128 Z3301 128),(R (R Z7714 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1026,Z4210,Z1026,Z1026⟩,⟨Z1762,Z5320,Z1762,Z1762⟩,⟨Z2627,(R (R Z7222 u21 21) u85 85),Z2627,Z2627⟩⟩,⟨⟨Z499,Z3514,(R (R Z7830 u44 44) u108 108),Z499⟩,⟨Z1208,Z4436,Z1208,Z1208⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5775 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2771,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z679,Z3722,Z679,Z679⟩,⟨(R u27 Z1403 27),Z4688,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z6987,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2889,Z7507,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3166,(R (R Z7627 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z906,Z4088,Z906,Z906⟩,⟨(R u27 Z1560 27),Z5091,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z7140,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z331 72),Z3317,(R (R Z7748 u44 44) u108 108),(R u72 Z331 72)⟩,⟨Z1112,Z4270,Z1112,Z1112⟩,⟨Z1850,(R Z5378 u36 36),Z1850,Z1850⟩,⟨Z2656,Z7245,Z2656,Z2656⟩⟩,⟨⟨(R u27 Z531 27),Z3572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1237 72),Z4526,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2106 121),Z6899,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2803 u102 102),Z7350,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z706,Z3776,Z706,Z706⟩,⟨Z1463,Z4912,Z1463,Z1463⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z2905 128),(R (R Z7539 u44 44) u108 108),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3197 128),Z7654,(R u65 Z67 65)⟩,⟨Z935,Z4134,Z935,Z935⟩,⟨(R u91 Z1598 91),Z5127,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2570,Z7163,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z411 1),Z3376,Z7774,(R u1 Z411 1)⟩,⟨(R Z1143 u85 85),Z4312,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1896 101),Z5443,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2687,(R (R Z7265 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3616,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1331 u25 25),(R Z4580 u36 36),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2163,Z6928,Z2163,Z2163⟩,⟨Z2833,Z7375,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z729 16),Z3817,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1506,Z4952,Z1506,Z1506⟩,⟨(R Z2380 u102 102),Z7049,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2947 57),(R (R Z7569 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3245 128),Z7678,(R u65 Z127 65)⟩,⟨Z985,Z4164,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5184,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2589,Z7186,Z2589,Z2589⟩⟩,⟨⟨Z472,Z3441,(R (R Z7798 u44 44) u108 108),Z472⟩,⟨Z1182,Z4354,Z1182,Z1182⟩,⟨(R u37 Z1972 37),(R Z5598 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2714 37),Z7290,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z654,Z3670,Z654,Z654⟩,⟨(R u91 Z1379 91),Z4656,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6962 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2862,(R (R Z7490 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨(R Z774 u80 80),Z3858,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1525,Z5008,Z1525,Z1525⟩,⟨Z2418,Z7085,Z2418,Z2418⟩,⟨(R u121 Z2980 121),(R (R Z7589 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3123 57),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),Z3903,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,Z5074,Z1545,Z1545⟩,⟨(R u128 Z2475 128),Z7122,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u128 Z3305 128),Z7719,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1036 u68 68),Z4226,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1788 u36 36),(R Z5330 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2639,Z7228,Z2639,Z2639⟩⟩,⟨⟨Z506,Z3539,Z7837,Z506⟩,⟨Z1216,Z4456,Z1216,Z1216⟩,⟨(R u72 Z2055 72),(R Z5783 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2778 u38 38),(R (R Z7329 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u16 Z684 16),Z3745,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1423 91),Z4704,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6997,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u128 Z2893 128),Z7513,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨Z35,(R Z3180 u64 64),(R (R Z7636 u44 44) u108 108),Z35⟩,⟨Z914,Z4100,Z914,Z914⟩,⟨(R u27 Z1570 27),Z5096,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2551,(R (R Z7145 u44 44) u108 108),Z2551,Z2551⟩⟩,⟨⟨Z352,Z3326,(R (R Z7752 u44 44) u108 108),Z352⟩,⟨(R Z1117 u21 21),Z4286,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1867 u68 68),Z5403,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2665,(R (R Z7250 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z548 91),Z3578,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1243 72),Z4538,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2122,Z6907,Z2122,Z2122⟩,⟨Z2808,(R (R Z7355 u44 44) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z716,Z3786,Z716,Z716⟩,⟨Z1483,Z4918,Z1483,Z1483⟩,⟨Z2356,Z7032,Z2356,Z2356⟩,⟨(R u57 Z2923 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3201,(R (R Z7660 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u27 Z945 27),Z4144,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1620 16),Z5144,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2577,Z7168,Z2577,Z2577⟩⟩,⟨⟨(R Z429 u25 25),Z3384,(R (R Z7779 u44 44) u108 108),(R Z429 u25 25)⟩,⟨Z1147,Z4320,Z1147,Z1147⟩,⟨(R u101 Z1901 101),Z5462,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R (R Z7272 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z3633,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1349,Z4598,Z1349,Z1349⟩,⟨(R Z2167 u108 108),Z6947,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2845,(R (R Z7380 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,⟨Z1510,Z4957,Z1510,Z1510⟩,⟨Z2389,(R (R Z7055 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u57 Z2951 57),(R (R Z7574 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3257,Z7688,(R (R u4 Z162 4) u8 8)⟩,⟨(R u4 Z999 4),Z4176,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1712,Z5201,Z1712,Z1712⟩,⟨Z2593,Z7205,Z2593,Z2593⟩⟩,⟨⟨Z481,Z3469,Z7810,Z481⟩,⟨Z1194,Z4362,Z1194,Z1194⟩,⟨(R u101 Z1986 101),(R Z5711 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2734 101),Z7310,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z666,Z3692,Z666,Z666⟩,⟨(R u91 Z1388 91),Z4660,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6966 u21 21) u85 85),Z2276,Z2276⟩,⟨Z2869,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z781 16),Z3862,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1529,Z5025,Z1529,Z1529⟩,⟨Z2427,Z7091,Z2427,Z2427⟩,⟨Z3052,(R (R Z7593 u21 21) u85 85),Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3089 128),(R (R Z7599 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R u16 Z790 16),Z3873,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1534,Z5044,Z1534,Z1534⟩,⟨Z2433,(R (R Z7098 u21 21) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),(R u128 Z3294 128),(R (R Z7698 u44 44) u108 108),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R u4 Z1005 4),Z4186,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1737 u38 38),(R Z5273 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,Z7213,Z2606,Z2606⟩⟩,⟨⟨Z488,Z3489,(R (R Z7820 u44 44) u108 108),Z488⟩,⟨Z1199,Z4388,Z1199,Z1199⟩,⟨(R u101 Z1997 101),Z5732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2755,Z7317,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z672 16),Z3710,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1396 27),Z4674,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2287 37),Z6972,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z2880 u64 64),(R (R Z7499 u21 21) u85 85),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z3142 121),(R (R Z7618 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z890,Z4058,Z890,Z890⟩,⟨Z1550,Z5082,Z1550,Z1550⟩,⟨(R u57 Z2503 57),Z7131,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z290,(R u128 Z3310 128),Z7730,Z290⟩,⟨Z1095,Z4240,Z1095,Z1095⟩,⟨Z1811,Z5359,Z1811,Z1811⟩,⟨(R Z2646 u123 123),Z7235,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z511,Z3550,Z7846,Z511⟩,⟨(R Z1226 u8 8),Z4480,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2070 57),Z5863,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2786,Z7341,Z2786,Z2786⟩⟩,⟨⟨Z689,Z3752,Z689,Z689⟩,⟨(R u91 Z1428 91),Z4732,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2335,(R (R Z7017 u44 44) u108 108),Z2335,Z2335⟩,⟨Z2898,(R (R Z7524 u44 44) u108 108),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3187 128),(R (R Z7645 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z927,Z4116,Z927,Z927⟩,⟨(R u91 Z1585 91),Z5108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R Z7154 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3353,Z7760,(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1136,Z4297,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z5412,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2675,Z7255,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z558 91),Z3596,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z4552,Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z6915,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2815,Z7360,Z2815,Z2815⟩⟩,⟨⟨(R Z721 u80 80),Z3799,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1499 u85 85) u89 89),Z4933,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2367,Z7042,Z2367,Z2367⟩,⟨(R u121 Z2932 121),Z7555,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3211,(R (R Z7669 u44 44) u108 108),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z970 91),Z4154,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1647 128),Z5174,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2582,Z7179,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z450 65),Z3401,Z7787,(R u65 Z450 65)⟩,⟨Z1168,(R Z4332 u36 36),Z1168,Z1168⟩,⟨(R u37 Z1959 37),Z5505,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2698,Z7279,Z2698,Z2698⟩⟩,⟨⟨Z640,Z3642,Z640,Z640⟩,⟨(R Z1354 u89 89),Z4624,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2188,Z6954,Z2188,Z2188⟩,⟨Z2854,Z7386,Z2854,Z2854⟩⟩,⟨⟨Z765,Z3833,Z765,Z765⟩,⟨Z1515,Z4963,Z1515,Z1515⟩,⟨Z2404,Z7063,Z2404,Z2404⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3105,(R (R Z7603 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3880,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1538,Z5057,Z1538,Z1538⟩,⟨(R u16 Z2439 16),(R (R Z7102 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u128 Z3298 128),(R (R Z7705 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1016,Z4204,Z1016,Z1016⟩,⟨(R Z1759 u102 102),(R Z5317 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2621,(R (R Z7219 u21 21) u85 85),Z2621,Z2621⟩⟩,⟨⟨Z495,Z3509,(R (R Z7825 u44 44) u108 108),Z495⟩,⟨Z1203,Z4424,Z1203,Z1203⟩,⟨Z2011,(R Z5754 u36 36),Z2011,Z2011⟩,⟨Z2764,(R (R Z7322 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z676,Z3718,Z676,Z676⟩,⟨(R u27 Z1400 27),Z4682,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z6982,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2886,Z7504,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3150 121),(R (R Z7623 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z901,Z4076,Z901,Z901⟩,⟨(R u27 Z1554 27),Z5088,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z7135,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z322 u8 8),(R u128 Z3314 128),Z7737,(R Z322 u8 8)⟩,⟨Z1109,Z4252,Z1109,Z1109⟩,⟨Z1817,(R Z5375 u36 36),Z1817,Z1817⟩,⟨Z2651,(R (R Z7241 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u27 Z520 27),Z3566,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1232,Z4508,Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z6890,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2797,Z7347,Z2797,Z2797⟩⟩,⟨⟨Z703,Z3762,Z703,Z703⟩,⟨Z1447,Z4908,Z1447,Z1447⟩,⟨Z2345,Z7022,Z2345,Z2345⟩,⟨(R u128 Z2902 128),(R (R Z7532 u44 44) u108 108),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3194,Z7649,(R u1 Z44 1)⟩,⟨Z932,Z4128,Z932,Z932⟩,⟨(R u91 Z1592 91),Z5120,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2564,Z7159,Z2564,Z2564⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3372,Z7766,(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1140,Z4304,Z1140,Z1140⟩,⟨(R (R u37 Z1888 37) u38 38),Z5432,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2681,Z7261,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z3613,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1326,(R Z4568 u36 36),Z1326,Z1326⟩,⟨Z2160,Z6922,Z2160,Z2160⟩,⟨Z2827,(R (R Z7370 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z726 16),Z3813,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1503,Z4946,Z1503,Z1503⟩,⟨(R Z2376 u102 102),(R (R Z7046 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2942 121),Z7564,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3237 u59 59),Z7674,(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4161,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5179,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,Z7183,Z2586,Z2586⟩⟩,⟨⟨Z462,Z3415,Z7792,Z462⟩,⟨(R Z1174 u21 21),Z4344,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1969 37),Z5568,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2706 37),Z7284,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z647,Z3651,Z647,Z647⟩,⟨(R Z1358 u89 89),Z4648,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2211,(R (R Z6959 u21 21) u85 85),Z2211,Z2211⟩,⟨Z2858,Z7393,Z2858,Z2858⟩⟩,⟨⟨(R Z771 u80 80),Z3840,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1519,Z4987,Z1519,Z1519⟩,⟨Z2414,(R (R Z7082 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u121 Z2977 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3112 57),(R (R Z7608 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z830,Z3884,Z830,Z830⟩,⟨Z1542,Z5066,Z1542,Z1542⟩,⟨Z2463,(R (R Z7111 u44 44) u108 108),Z2463,Z2463⟩⟩,⟨⟨Z247,(R u128 Z3302 128),(R (R Z7715 u44 44) u108 108),Z247⟩,⟨Z1028,(R Z4216 u36 36),Z1028,Z1028⟩,⟨(R Z1763 u102 102),Z5321,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2630,(R (R Z7223 u21 21) u85 85),Z2630,Z2630⟩⟩,⟨⟨Z500,Z3530,Z7833,Z500⟩,⟨Z1210,Z4444,Z1210,Z1210⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5776 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7326 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z680,Z3724,Z680,Z680⟩,⟨(R u27 Z1404 27),Z4690,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z6988,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u128 Z2890 128),Z7509,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3175,(R (R Z7628 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z907,Z4094,Z907,Z907⟩,⟨(R u27 Z1564 27),(R Z5092 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z7141,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z332 72),Z3319,(R (R Z7749 u44 44) u108 108),(R u72 Z332 72)⟩,⟨Z1113,(R Z4276 u36 36),Z1113,Z1113⟩,⟨Z1856,(R Z5379 u36 36),Z1856,Z1856⟩,⟨Z2658,Z7246,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z541 91),Z3574,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1239 72),Z4528,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u121 Z2109 121),Z6903,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2804 u102 102),Z7351,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z707,Z3778,Z707,Z707⟩,⟨(R (R Z1469 u21 21) u25 25),Z4914,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2353 u38 38),Z7028,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2908,Z7544,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3198 128),Z7655,(R u65 Z68 65)⟩,⟨(R u27 Z938 27),Z4136,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1606,Z5131,Z1606,Z1606⟩,⟨Z2571,Z7164,Z2571,Z2571⟩⟩,⟨⟨(R u1 Z415 1),Z3378,(R (R Z7776 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1144 u85 85),Z4314,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1897 101),Z5450,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2688,Z7266,Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3619,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1344,(R Z4584 u36 36),Z1344,Z1344⟩,⟨(R Z2164 u108 108),Z6929,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2839,(R (R Z7377 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z732 16),Z3818,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1507,Z4953,Z1507,Z1507⟩,⟨(R Z2381 u102 102),Z7050,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u128 Z3246 128),Z7682,(R u65 Z129 65)⟩,⟨Z989,Z4166,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5187,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2590,(R (R Z7202 u21 21) u85 85),Z2590,Z2590⟩⟩,⟨⟨Z475,Z3443,(R (R Z7799 u44 44) u108 108),Z475⟩,⟨Z1183,Z4356,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z5606,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2722 u21 21),(R (R Z7307 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,⟨(R u91 Z1380 91),Z4657,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6963 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2863,(R (R Z7491 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R Z775 u80 80),Z3859,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1526,(R Z5017 u36 36),Z1526,Z1526⟩,⟨Z2420,(R (R Z7088 u44 44) u108 108),Z2420,Z2420⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3132 121),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z872 65),Z3915,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z5075,Z1546,Z1546⟩,⟨(R (R Z2483 u80 80) u108 108),Z7124,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z272 u38 38),(R u128 Z3306 128),Z7720,(R Z272 u38 38)⟩,⟨Z1037,Z4228,Z1037,Z1037⟩,⟨(R Z1789 u36 36),Z5333,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2641 u123 123),(R (R Z7231 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z507,Z3540,Z7838,Z507⟩,⟨Z1219,Z4460,Z1219,Z1219⟩,⟨(R u72 Z2056 72),Z5848,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2779 u38 38),(R (R Z7330 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u16 Z685 16),Z3746,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1424 91),Z4712,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6999,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z2894 128),(R (R Z7515 u44 44) u108 108),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3181 u64 64),Z7640,(R u4 (R u1 Z36 1) 4)⟩,⟨Z918,Z4106,Z918,Z918⟩,⟨(R u27 Z1571 27),Z5098,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2553,Z7147,Z2553,Z2553⟩⟩,⟨⟨(R u72 Z382 72),Z3339,Z7755,(R u72 Z382 72)⟩,⟨Z1132,Z4288,Z1132,Z1132⟩,⟨(R (R Z1868 u68 68) u108 108),Z5404,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2670 u36 36),Z7251,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u91 Z550 91),Z3579,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1244 72),Z4539,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2126,(R (R Z6910 u44 44) u108 108),Z2126,Z2126⟩,⟨Z2810,Z7356,Z2810,Z2810⟩⟩,⟨⟨Z717,Z3787,Z717,Z717⟩,⟨(R (R Z1494 u85 85) u89 89),Z4922,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2359,Z7034,Z2359,Z2359⟩,⟨(R u57 Z2924 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3202,Z7663,(R Z87 u68 68)⟩,⟨(R u27 Z951 27),Z4146,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1628 u64 64),Z5146,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2578,Z7170,Z2578,Z2578⟩⟩,⟨⟨(R u65 Z434 65),Z3385,(R (R Z7780 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1148,Z4322,Z1148,Z1148⟩,⟨(R u101 Z1902 101),(R Z5466 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2694,(R (R Z7273 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,⟨Z1350,Z4600,Z1350,Z1350⟩,⟨Z2168,Z6948,Z2168,Z2168⟩,⟨Z2847,(R (R Z7381 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z742,Z3827,Z742,Z742⟩,⟨Z1511,Z4958,Z1511,Z1511⟩,⟨Z2392,Z7057,Z2392,Z2392⟩,⟨(R u57 Z2952 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),(R Z3263 u123 123),(R (R Z7690 u44 44) u108 108),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R u4 Z1001 4),Z4178,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1732,Z5204,Z1732,Z1732⟩,⟨Z2594,(R (R Z7208 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z482,Z3470,Z7812,Z482⟩,⟨(R Z1195 u85 85),Z4364,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1987 101),(R Z5713 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u101 Z2738 101),Z7311,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z668,Z3694,Z668,Z668⟩,⟨(R u91 Z1390 91),Z4664,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z6967 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2871,(R (R Z7495 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z783 16),Z3863,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1530,Z5027,Z1530,Z1530⟩,⟨Z2429,Z7092,Z2429,Z2429⟩,⟨(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R Z7594 u21 21) u85 85),(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3093,(R (R Z7600 u21 21) u85 85),(R u1 Z6 1)⟩,⟨(R u16 Z793 16),Z3874,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1535,Z5047,Z1535,Z1535⟩,⟨Z2434,(R (R Z7099 u21 21) u85 85),Z2434,Z2434⟩⟩,⟨⟨Z194,(R u128 Z3295 128),Z7699,Z194⟩,⟨(R u4 Z1006 4),Z4188,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1752,Z5294,Z1752,Z1752⟩,⟨Z2613,(R (R Z7216 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨Z489,Z3491,(R (R Z7821 u44 44) u108 108),Z489⟩,⟨(R Z1200 u85 85),Z4398,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),Z5734,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2758,Z7318,Z2758,Z2758⟩⟩,⟨⟨(R u16 Z673 16),Z3712,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1397 27),Z4676,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),(R (R Z6975 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z2881 u64 64),Z7501,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3143 121),(R (R Z7619 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z894,Z4062,Z894,Z894⟩,⟨Z1551,Z5083,Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z7132,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z298 u102 102),(R u128 Z3311 128),(R (R Z7734 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1106,Z4246,Z1106,Z1106⟩,⟨Z1812,(R Z5363 u36 36),Z1812,Z1812⟩,⟨Z2647,Z7236,Z2647,Z2647⟩⟩,⟨⟨Z512,Z3551,Z7849,Z512⟩,⟨(R Z1227 u8 8),Z4488,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2074 57),Z6884,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2788,Z7343,Z2788,Z2788⟩⟩,⟨⟨Z690,Z3756,Z690,Z690⟩,⟨(R u91 Z1429 91),Z4904,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,(R (R Z7018 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u128 Z2899 128),Z7525,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3188 128),Z7646,(R u1 Z41 1)⟩,⟨Z929,Z4122,Z929,Z929⟩,⟨(R u91 Z1586 91),Z5111,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,(R (R Z7155 u44 44) u108 108),Z2561,Z2561⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3355,Z7761,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1137,Z4298,Z1137,Z1137⟩,⟨(R u37 Z1880 37),Z5413,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2676,(R (R Z7258 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨Z560,Z3598,Z560,Z560⟩,⟨Z1319,(R Z4556 u36 36),Z1319,Z1319⟩,⟨Z2148,Z6918,Z2148,Z2148⟩,⟨Z2819,(R (R Z7363 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R Z723 u80 80),Z3805,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1500,Z4937,Z1500,Z1500⟩,⟨Z2368,Z7043,Z2368,Z2368⟩,⟨(R u121 Z2933 121),Z7558,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3232 u59 59) u64 64),(R (R Z7670 u44 44) u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z971 91),Z4156,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1650 128),Z5175,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2583,Z7180,Z2583,Z2583⟩⟩,⟨⟨(R Z455 u89 89),Z3403,Z7788,(R Z455 u89 89)⟩,⟨(R Z1169 u21 21),Z4336,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1960 37),(R Z5511 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2699,Z7280,Z2699,Z2699⟩⟩,⟨⟨Z642,Z3644,Z642,Z642⟩,⟨(R Z1355 u89 89),Z4628,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6955,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2855,Z7388,Z2855,Z2855⟩⟩,⟨⟨Z766,Z3835,Z766,Z766⟩,⟨Z1516,Z4964,Z1516,Z1516⟩,⟨Z2406,Z7064,Z2406,Z2406⟩,⟨(R u121 Z2974 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3106 57),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u1 Z10 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z3881,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1539,Z5058,Z1539,Z1539⟩,⟨(R u16 Z2444 16),(R (R Z7103 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u128 Z3299 128),(R (R Z7712 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1019,Z4206,Z1019,Z1019⟩,⟨(R Z1760 u102 102),Z5318,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2623,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z497,Z3510,(R (R Z7827 u44 44) u108 108),Z497⟩,⟨Z1205,Z4428,Z1205,Z1205⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5770 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2766,(R (R Z7323 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨Z677,Z3719,Z677,Z677⟩,⟨(R u27 Z1401 27),Z4684,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R (R Z6985 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u128 Z2887 128),(R (R Z7505 u44 44) u108 108),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3155,(R (R Z7624 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z904,Z4078,Z904,Z904⟩,⟨(R u27 Z1558 27),Z5089,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z323 u8 8),(R u128 Z3315 128),Z7739,(R Z323 u8 8)⟩,⟨Z1110,Z4256,Z1110,Z1110⟩,⟨Z1845,(R Z5376 u36 36),Z1845,Z1845⟩,⟨Z2652,Z7242,Z2652,Z2652⟩⟩,⟨⟨(R u27 Z522 27),Z3568,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1233 72),(R Z4516 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2100 121),Z6891,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2800 u102 102),Z7348,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z704,Z3763,Z704,Z704⟩,⟨Z1450,Z4910,Z1450,Z1450⟩,⟨Z2348,Z7023,Z2348,Z2348⟩,⟨(R u128 Z2903 128),Z7536,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),Z7650,(R u1 Z45 1)⟩,⟨Z933,Z4130,Z933,Z933⟩,⟨(R u91 Z1596 91),Z5123,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2567,Z7160,Z2567,Z2567⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3373,(R (R Z7769 u44 44) u108 108),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1141,Z4308,Z1141,Z1141⟩,⟨(R u101 Z1894 101),Z5439,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2682,Z7262,Z2682,Z2682⟩⟩,⟨⟨(R u16 Z577 16),Z3614,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1329 u25 25),(R Z4572 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2161,(R (R Z6925 u44 44) u108 108),Z2161,Z2161⟩,⟨Z2829,Z7371,Z2829,Z2829⟩⟩,⟨⟨(R u16 Z727 16),Z3814,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1504,Z4947,Z1504,Z1504⟩,⟨(R Z2377 u102 102),Z7047,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7567 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3239 128),Z7675,(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z4162,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5180,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2587,Z7184,Z2587,Z2587⟩⟩,⟨⟨Z463,Z3417,Z7794,Z463⟩,⟨Z1180,Z4346,Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z5587,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2708 37),Z7287,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z648,Z3661,Z648,Z648⟩,⟨(R u27 Z1365 27),Z4650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,(R (R Z6960 u21 21) u85 85),Z2214,Z2214⟩,⟨Z2859,Z7395,Z2859,Z2859⟩⟩,⟨⟨(R Z772 u80 80),Z3841,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1520,Z5003,Z1520,Z1520⟩,⟨Z2415,Z7083,Z2415,Z2415⟩,⟨(R u121 Z2978 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3117 57),(R (R Z7609 u21 21) u85 85),(R u1 Z17 1)⟩,⟨(R (R Z852 u21 21) u25 25),Z3885,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1543,Z5070,Z1543,Z1543⟩,⟨(R u128 Z2464 128),Z7113,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u128 Z3303 128),(R (R Z7716 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1030,Z4220,Z1030,Z1030⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨Z2632,(R (R Z7224 u21 21) u85 85),Z2632,Z2632⟩⟩,⟨⟨Z501,Z3536,Z7834,Z501⟩,⟨Z1212,Z4446,Z1212,Z1212⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5779 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7327 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u16 Z682 16),Z3742,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1421 91),Z4696,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6990,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2891,Z7510,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3178,(R (R Z7630 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z908,Z4096,Z908,Z908⟩,⟨(R u27 Z1565 27),Z5094,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z7142,Z2547,Z2547⟩⟩,⟨⟨(R u72 Z334 72),Z3321,(R (R Z7750 u44 44) u108 108),(R u72 Z334 72)⟩,⟨Z1114,Z4280,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R Z5380 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2660,Z7248,Z2660,Z2660⟩⟩,⟨⟨(R u91 Z544 91),Z3575,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,Z4530,Z1240,Z1240⟩,⟨Z2112,Z6905,Z2112,Z2112⟩,⟨(R Z2805 u102 102),Z7353,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z714,Z3780,Z714,Z714⟩,⟨(R Z1470 u25 25),Z4915,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2354 u38 38),Z7029,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7546 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3199 128),Z7656,(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z4140,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1614 16),Z5136,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2573,Z7165,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z417 1),Z3380,(R (R Z7777 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R Z1145 u85 85),Z4316,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1898 101),Z5452,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2689,Z7268,Z2689,Z2689⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3620,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1345,(R Z4588 u36 36),Z1345,Z1345⟩,⟨(R Z2165 u108 108),Z6930,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2841,(R (R Z7378 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z733 16),Z3823,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1508,Z4955,Z1508,Z1508⟩,⟨Z2382,Z7051,Z2382,Z2382⟩,⟨(R u57 Z2949 57),(R (R Z7572 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3247 128),Z7683,(R u65 Z130 65)⟩,⟨(R u4 Z992 4),Z4168,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5190,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2591,Z7203,Z2591,Z2591⟩⟩,⟨⟨Z478,Z3446,(R (R Z7800 u44 44) u108 108),Z478⟩,⟨Z1184,Z4358,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z5656,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2729 101),Z7308,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z657,Z3690,Z657,Z657⟩,⟨(R u91 Z1381 91),Z4658,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2865,(R (R Z7492 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z778 16),Z3860,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1527,(R Z5019 u36 36),Z1527,Z1527⟩,⟨Z2421,Z7089,Z2421,Z2421⟩,⟨(R u121 Z2982 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3136 121),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u65 Z21 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z4050,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1547,Z5077,Z1547,Z1547⟩,⟨(R u57 Z2490 57),Z7126,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z284 72),(R u128 Z3307 128),Z7721,(R u72 Z284 72)⟩,⟨(R Z1038 u68 68),Z4230,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1799,(R Z5342 u36 36),Z1799,Z1799⟩,⟨(R Z2642 u123 123),Z7232,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z508,Z3545,Z7840,Z508⟩,⟨(R Z1222 u8 8),Z4464,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2057 72),Z5853,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2780,Z7333,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z686 16),Z3747,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1425 91),Z4716,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2895,Z7516,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3182 u64 64),Z7641,(R u4 (R u1 Z37 1) 4)⟩,⟨Z920,Z4108,Z920,Z920⟩,⟨(R u27 Z1572 27),Z5100,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2554,Z7150,Z2554,Z2554⟩⟩,⟨⟨(R u72 Z383 72),Z3341,Z7756,(R u72 Z383 72)⟩,⟨Z1133,Z4290,Z1133,Z1133⟩,⟨(R (R Z1869 u68 68) u108 108),Z5405,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2672 u36 36),Z7252,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u91 Z554 91),Z3589,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1246 72),Z4540,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2134,Z6911,Z2134,Z2134⟩,⟨Z2811,Z7357,Z2811,Z2811⟩⟩,⟨⟨(R Z718 u80 80),Z3789,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4926,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2361,Z7037,Z2361,Z2361⟩,⟨(R u57 Z2926 57),(R (R Z7550 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z88,Z3203,Z7664,Z88⟩,⟨(R u27 Z954 27),Z4148,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1641 128),(R Z5153 u36 36),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2579,Z7174,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z437 65),Z3386,Z7782,(R u65 Z437 65)⟩,⟨Z1157,Z4324,Z1157,Z1157⟩,⟨(R u101 Z1903 101),(R Z5469 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2695,(R (R Z7274 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z621,Z3637,Z621,Z621⟩,⟨Z1351,Z4608,Z1351,Z1351⟩,⟨(R Z2169 u108 108),Z6949,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2850,Z7383,Z2850,Z2850⟩⟩,⟨⟨Z744,Z3828,Z744,Z744⟩,⟨Z1512,Z4959,Z1512,Z1512⟩,⟨Z2398,Z7058,Z2398,Z2398⟩,⟨(R u57 Z2953 57),(R (R Z7576 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),(R u128 Z3291 128),Z7692,(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z1002,Z4180,Z1002,Z1002⟩,⟨(R (R Z1733 u36 36) u38 38),Z5215,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2597,Z7209,Z2597,Z2597⟩⟩,⟨⟨Z483,Z3472,Z7813,Z483⟩,⟨(R Z1196 u85 85),Z4366,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1988 101),(R Z5714 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u101 Z2740 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z669,Z3696,Z669,Z669⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4666,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2281 37),(R (R Z6968 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2872,(R (R Z7496 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),Z3864,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1531,Z5038,Z1531,Z1531⟩,⟨Z2430,Z7093,Z2430,Z2430⟩,⟨(R (R Z3074 u59 59) u64 64),(R (R Z7595 u21 21) u85 85),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41862 ok41862)
