import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s26234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 99517145063587) (lf 8265006123018195828766) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 98415820406798) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177957) (lf 1153042460819062804) (lf 16175177957) (lf 16175177957))) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 129754989961356) (lf 9298275998224501112872) (lf 129754989961356) (lf 129754989961356)) (node (lf 1843409) (lf 13959618640) (lf 1843409) (lf 1843409)) (node (lf 2056419) (lf 1071964470836232224) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190661) (lf 7379562404179991855128) (lf 99516071190661) (lf 99516071190661)) (node (lf 1368215) (lf 9150395804158429397038) (lf 1368215) (lf 1368215)) (node (lf 139653010940118) (lf 7674539165976971395084) (lf 139653010940118) (lf 139653010940118)) (node (lf 114852675792889672658419772) (lf 127555966140476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477269) (lf 8264952078723155656732) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 9298059838636526469184) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526567) (lf 990876589946519566) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751809) (lf 15571058792) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1008900885806055464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 846775146571595802) (lf 128106595147973) (lf 128106595147973)) (node (lf 110621361578709332567638062) (lf 8781496940485470027802) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1417357) (lf 3375481) (lf 1417357) (lf 1417357)) (node (lf 4362461225) (lf 1080966176693944378) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 127558113747048) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 1153035862406725664) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517438318590189256710) (lf 9298275989428408090648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526441) (lf 8486403089496225153070) (lf 12953526441) (lf 12953526441)) (node (lf 123709958095056) (lf 7231862344203410636812) (lf 123709958095056) (lf 123709958095056)) (node (lf 9445872513900345000124) (lf 122058944790596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651824268) (lf 9371810766343270563868) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228341807) (lf 9298167929425630068808) (lf 4228341807) (lf 4228341807)) (node (lf 57731273269289) (lf 108861181181966) (lf 57731273269289) (lf 57731273269289)) (node (lf 3318163) (lf 1153049062720667752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 8855274917277769089064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712325) (lf 1112497970618089508) (lf 1712325) (lf 1712325)) (node (lf 62129722695761) (lf 8781587012478017601562) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358739894408) (lf 3408255) (lf 114358739894408) (lf 114358739894408)) (node (lf 1482805) (lf 1080973873275338824) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 7305757404690416893960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 1153052355081388064) (lf 2023655) (lf 2023655))) (node (node (lf 10330428900450345598996) (lf 8486258964412544385052) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004373065261234) (lf 8412580087702768582708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 64328745951333) (lf 7674737324360576057356) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099733975230) (lf 8707800060372300988486) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552427150) (lf 8855464061865049227292) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 1071977667123593230) (lf 136904835915977) (lf 136904835915977)) (lf 3326223))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 9150485872852442087464) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 1044942877702815812) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347153) (lf 1044925280483049504) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 774711505085333528) (lf 46730922074131) (lf 46730922074131)) (node (lf 466967) (lf 1117015864433901664) (lf 466967) (lf 466967)) (node (lf 139103053717661) (lf 129751499767816) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 1071977668599988260) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426366930962) (lf 1135001674567352348) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126696718364) (lf 9150449853951027707962) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9003074085041039229092) (lf 122055186694156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590849) (lf 9445732873716808532038) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1335331) (lf 864785697058848798) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9150666050922397696102) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 8265042151815214858270) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200121478) (lf 891811142040076302) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177901) (lf 10335027226) (lf 16175177901) (lf 16175177901))) (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (node (lf 516143) (lf 900815594529030190) (lf 516143) (lf 516143)) (node (lf 16174948553) (lf 1802359) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 120959567183904) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 9298023787849274884120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 9150422825756193669166) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8781343810401557757964) (lf 1843297) (lf 1843297)) (node (lf 14020102025498824900668) (lf 999920076172542012) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 86322065875085) (lf 7084387479601361141788) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 120955808776206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 127558247841886) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 1144008874627416104) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 135804451242010) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452463) (lf 990899680496353306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1216014783430647814) (lf 3473785) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 167133283991592) (lf 900825490133680192) (lf 167133283991592) (lf 167133283991592)) (node (lf 1531287650685190164) (lf 1112516666208354398) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549861) (lf 15838576672) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 6420178592157042720796) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9371846805035894243374) (lf 16711622825) (lf 16711622825)) (node (lf 140752589652176) (lf 7231970430594467725324) (lf 140752589652176) (lf 140752589652176)) (node (lf 2089087) (lf 140750642741316) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165847) (lf 9150485866255372320796) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341871) (lf 9150611991234194735176) (lf 8523341871) (lf 8523341871)) (node (lf 66527500738633) (lf 114358739402766) (lf 66527500738633) (lf 66527500738633)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 7822284270745919422504) (lf 2751766537) (lf 2751766537)) (node (lf 1810629) (lf 882808893070671932) (lf 1810629) (lf 1810629)) (node (lf 7584194641) (lf 127553684439066) (lf 7584194641) (lf 7584194641))) (node (node (lf 1812111379) (lf 1080962874132160564) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 963886880033259604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 7674728314962298044424) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950943288) (lf 990899681167441956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 783720903631814684) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 8855337974269622157364) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918533) (lf 8560181039900245147660) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 122059079008326) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 35736342749209) (lf 8855473069064303984668) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575997) (lf 8855473106447699329120) (lf 8657575997) (lf 8657575997)) (node (lf 132506789388489) (lf 990876590349172756) (lf 132506789388489) (lf 132506789388489)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 9150593959243499175976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449731087) (lf 936857586157355078) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 12616957984) (lf 1007733) (lf 1007733))) (node (node (lf 46732801187861) (lf 9297915701458217795608) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1080989266438127716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690034719) (lf 7305550241306580729868) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523833403) (lf 8560172059089269456956) (lf 8523833403) (lf 8523833403))) (node (node (lf 86871888846994) (lf 7822203199355556839452) (lf 86871888846994) (lf 86871888846994)) (node (lf 139101174472891) (lf 9298167921729048674362) (lf 139101174472891) (lf 139101174472891)) (node (lf 9003074085041038983332) (lf 140746884644876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926621089889) (lf 14765654096) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 811043) (lf 1008900885134966814) (lf 811043) (lf 811043)) (node (lf 11953868501719538221060) (lf 129754385539180) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255299691) (lf 108861583835156) (lf 8255299691) (lf 8255299691)) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 9298194927933650157598) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 135804451143694) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399366828) (lf 1071941381091754010) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 864790096044884020) (lf 4228243471) (lf 4228243471)) (node (lf 5704933395) (lf 15570231400) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 1071965570347876384) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957683957892) (lf 9371846792941266337816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 7896071250339426730030) (lf 4362543129) (lf 4362543129)) (node (lf 70925010214945) (lf 936825693675978764) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180221) (lf 108864805060676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 9297996768450533867548) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 9150666030031676768320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500755045) (lf 990882087504740366) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171569856) (lf 129757942218856) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 6862999535715749363752) (lf 11745435815) (lf 11745435815)) (node (lf 8560226109437932765320) (lf 108863664209952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144046262788341934) (lf 990900780007997466) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 434227) (lf 1035933478955040832) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 639585916024897544) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 127558113624096) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 9371657643955939688476) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 9298239972726016966702) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 8781496932788888633356) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887647) (lf 1071977670747471940) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87421577519247) (lf 8265105201110486532124) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 9371981927318366765128) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642281) (lf 8781587005880947834894) (lf 66528037642281) (lf 66528037642281)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 7046766601) (lf 8855301938875533361192) (lf 7046766601) (lf 7046766601)) (node (lf 1810573) (lf 13153894451) (lf 1810573) (lf 1810573)) (node (lf 111225898279995991999184976) (lf 1044956070164627482) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1144030865128407124) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 114360215797796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165338640520) (lf 900814493943660572) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860085) (lf 9298167918430513791028) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 114358605185036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808625) (lf 140750776959046) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 53328528777241) (lf 9372026939125384740892) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744829) (lf 9298276029010826690656) (lf 141300197744829) (lf 141300197744829)) (node (lf 136905372803241) (lf 9932374036) (lf 136905372803241) (lf 136905372803241)) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 163834346553390) (lf 8855464068462118993960) (lf 163834346553390) (lf 163834346553390)) (node (lf 12396716473473078771784) (lf 16577511494) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111830139851395718072385586) (lf 1071960072789655584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 1008900884732313624) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515671) (lf 1135039059036438640) (lf 1515671) (lf 1515671)) (node (lf 69825364451415) (lf 8190993956846249820172) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980598971) (lf 8191246184813662093372) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 8486285986010308657180) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 9372026955618059157562) (lf 103916399599773) (lf 103916399599773)) (node (lf 108203214782563847118798918) (lf 1071977666989375500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002361) (lf 130855843250256) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1017911383462019235) (lf 1135001674701570078) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026937276696404100) (lf 882803942382665736) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941613) (lf 14765162516) (lf 1941613) (lf 1941613)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 783720904437121064) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 9932529684) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 7231970438291049119770) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17985404941) (lf 3473779) (lf 17985404941) (lf 17985404941)) (node (lf 131403384938639) (lf 864793394579767354) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 15972810803) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 999913472794427424) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 9371954879332323426328) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 9298023799943902789678) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212113) (lf 1044912086343483404) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 114362363281476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990878240020267148) (lf 8412580074508629049372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592315) (lf 9372062987713613070400) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243913) (lf 7674728318260832927758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3187075) (lf 140753327095916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 9150395800859894513704) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 129754385448992) (lf 745551) (lf 745551)) (node (lf 7584211053) (lf 114359544709146) (lf 7584211053) (lf 7584211053))) (node (node (lf 14026924173) (lf 3441021) (lf 14026924173) (lf 14026924173)) (node (lf 1482931) (lf 1144019870012129344) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 9127067656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 1062977062656868384) (lf 974951) (lf 974951))) (node (node (lf 18143619768341) (lf 7084306414808068325404) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550665754) (lf 8264979113515059462196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930430972003) (lf 990899679556829196) (lf 59930430972003) (lf 59930430972003)) (node (lf 140204578824383) (lf 8781713136357328388164) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218043535) (lf 9150593952646429409308) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9298276015816687157320) (lf 17114325179) (lf 17114325179)) (node (lf 108807751488355205353373736) (lf 129751902421006) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 8265042157312772997160) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 120959432949811) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 8707908122574102265882) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 774706007527112728) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1144031964640034902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586587) (lf 114358336749576) (lf 6107586587) (lf 6107586587)) (node (lf 9445854497302812360888) (lf 129753378816036) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 1026915283510263836) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 7896071256936496496698) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474179749) (lf 8707800028486463782924) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023743041) (lf 1071977670881689670) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10625756950164884652056) (lf 774711505487986718) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140750441922748) (lf 9150621013826612281444) (lf 140750441922748) (lf 140750441922748)) (node (lf 8855486620552901755048) (lf 7231970434992514236436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326241))) (node (node (node (lf 9740205152083657170950) (lf 3178861) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739076749) (lf 9150620980841263448104) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756680) (lf 135804451602502) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007251) (lf 120959432949792) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 7084333434206809341976) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466519) (lf 1144052855360962684) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 81373255860236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889607277) (lf 9445624781828193304636) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15944730714125) (lf 9371729701549977747484) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557138589) (lf 8412616123096857378880) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777095) (lf 7305577264003856629774) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969537) (lf 9445732879214366670928) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10773348921001831055364) (lf 7084360459103108497438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 12013633548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639371844329750628) (lf 140747421515796) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 8855301933377975222302) (lf 125905424130211) (lf 125905424130211)) (node (lf 117661167575174) (lf 806234502782550030) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057823917) (lf 882790193923620890) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 9372062974519473537064) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1974481) (lf 16577593424) (lf 1974481) (lf 1974481)) (node (lf 2056403) (lf 1153029265336860704) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235077) (lf 7822284261949826400280) (lf 117108257235077) (lf 117108257235077)) (node (lf 2023591) (lf 9297969756748374245422) (lf 2023591) (lf 2023591)) (node (lf 123160269340830) (lf 84671790792716) (lf 123160269340830) (lf 123160269340830)) (node (lf 14020102025499227619388) (lf 129754989428796) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537319477261) (lf 8855247889082935050268) (lf 33537319477261) (lf 33537319477261)) (node (lf 103915996946589) (lf 9371846814931498893376) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143297191) (lf 891790796242812942) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686273) (lf 15839494252) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1026915284315570216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 882803943590625306) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735783) (lf 7305793443383040573466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 1116994973712973882) (lf 7583686697) (lf 7583686697)) (node (lf 1531287650685304900) (lf 135805257089128) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114405) (lf 1802272) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 9372062965723380514840) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 8855337970971087274030) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 7305649320498383061004) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513899808129212) (lf 127556503011396) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 8412616103305648078876) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9371954905720602493000) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642341) (lf 990900779202691086) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 1071986468451106924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 9150422822457658785832) (lf 1384489) (lf 1384489)) (node (lf 1810641) (lf 135804451323940) (lf 1810641) (lf 1810641)) (node (lf 7584194665) (lf 9445669799132769419290) (lf 7584194665) (lf 7584194665))) (node (node (lf 13959807116) (lf 3441023) (lf 13959807116) (lf 13959807116)) (node (lf 33538661720085) (lf 1117002670294368328) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248573974) (lf 990895281241817096) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023639) (lf 7231970443788607258660) (lf 2023639) (lf 2023639))) (node (node (lf 10330428896601853558792) (lf 8855193845887406506012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 8855301945472603127860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971973) (lf 108861046964236) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 8781587036667273412678) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 18144022470681) (lf 9150611967044938924060) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592317) (lf 9298167936022699835476) (lf 4362592317) (lf 4362592317)) (node (lf 136904835915945) (lf 1153042460416409614) (lf 136904835915945) (lf 136904835915945)) (lf 3227925))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 9298059825442386935848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 1112516664463523908) (lf 5302181903) (lf 5302181903)) (node (lf 141303419314385) (lf 1062939679260966944) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29139004497941) (lf 7084306412609045069848) (lf 29139004497941) (lf 29139004497941)) (node (lf 516135) (lf 1135030262943416416) (lf 516135) (lf 516135)) (node (lf 1135030266232471708) (lf 130851011411976) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615707) (lf 7305793462074738245692) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008792731) (lf 1144008873822109724) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187765) (lf 9371810782835944980538) (lf 106115557187765) (lf 106115557187765)) (node (lf 8707908163813707907236) (lf 127552744914956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70926889525345) (lf 9445777909713082318918) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 303139) (lf 900814494077878302) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9298276037806919712880) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 990899680093700116) (lf 7315742819) (lf 7315742819)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3408183) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 8855337962174994251806) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 120955808931854) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 120956614082586) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490135177) (lf 3309935) (lf 13490135177) (lf 13490135177)) (node (lf 385039) (lf 1080959579624177710) (lf 385039) (lf 385039)) (node (lf 16175079633) (lf 2023644) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056518695862450) (lf 999907975236206624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 9371810764144247308312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 9297996778346138517550) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 846753699786391564) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 1044956072446328892) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 103914386186389) (lf 7379535384781250838556) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 1044913185855111182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 129757271130206) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 7379481348182792060968) (lf 6912548903) (lf 6912548903)) (node (lf 128106595131529) (lf 98417296834592) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654084813030) (lf 8560172040397571784730) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1216014783430770703) (lf 3506553) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 167133284139054) (lf 954868685662224448) (lf 167133284139054) (lf 167133284139054)) (node (lf 121510330785941) (lf 7305541231908302716936) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 15972810784) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 7084261378811794538524) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 8855446057362144362542) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 7305757406889440149516) (lf 1859683) (lf 1859683)) (node (lf 115457138711704186634747966) (lf 999920076709412932) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165839) (lf 9298059818845317169180) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 9371972920119112007752) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738601) (lf 8191291195521168441358) (lf 66527500738601) (lf 66527500738601)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 7896071247040891846696) (lf 7046766629) (lf 7046766629)) (node (lf 1941701) (lf 891816092325429308) (lf 1941701) (lf 1941701)) (node (lf 8657969257) (lf 129752707727386) (lf 8657969257) (lf 8657969257))) (node (node (lf 5570207763) (lf 1144024264971190339) (lf 5570207763) (lf 5570207763)) (node (lf 93091568007182266614972436) (lf 1080980470345105492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951382) (lf 107761266884616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 108862657576996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828746454143238280) (lf 810742501396086812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026781) (lf 9298059832039456702516) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745918501) (lf 8707754992490189996044) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841393) (lf 127556637229126) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 53328528793625) (lf 9150620974244193681436) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362543137) (lf 9150666047623862812768) (lf 4362543137) (lf 4362543137)) (node (lf 136904835899593) (lf 882786895388737556) (lf 136904835899593) (lf 136904835899593)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 9298167911833444024360) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 13288128563) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 120958896013344) (lf 958547) (lf 958547))) (node (node (lf 83418980732527781374738436) (lf 783720903363379224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515699) (lf 1117018063457157220) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 7674485122781442850828) (lf 69825498701911) (lf 69825498701911)) (node (lf 8255266875) (lf 7674737350748855124028) (lf 8255266875) (lf 8255266875))) (node (node (lf 102265185861787) (lf 7895990175650529263644) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916399665325) (lf 8855464078357723643962) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 999920072951316492) (lf 1892455) (lf 1892455)) (node (lf 70926621089857) (lf 122059750096976) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11208532131) (lf 1026915283644481566) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 806229004821676040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909419) (lf 990900779605344276) (lf 909419) (lf 909419)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 9298239963929923944478) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1062947927880466446) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 1153006175592382490) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 954862088592457780) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 16577790056) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 1153030364848504864) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 8855446045267516456984) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 8412580084404233699374) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088922192) (lf 9395503116) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224719085) (lf 8560181070686570725444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298010295745849426076) (lf 9298239982621621616704) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731273498697) (lf 7305757407988951777294) (lf 57731273498697) (lf 57731273498697)) (node (lf 9482770506746634698944) (lf 130857453863016) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 7084360464600666636328) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476249747592) (lf 14764367904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 8560181047596826542106) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11745353871) (lf 3375485) (lf 11745353871) (lf 11745353871)) (node (lf 483379) (lf 1080969475228827712) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 990869992474001416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 129757136912416) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 774711505353768988) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232283) (lf 9298276001523035996206) (lf 67624059232283) (lf 67624059232283)) (node (lf 15504007331) (lf 7305793435686459179020) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887615) (lf 1153042464040288324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218076311) (lf 9371909845535072895004) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 9150666034429723279432) (lf 17114341567) (lf 17114341567)) (node (lf 62129453998121) (lf 9445669792535699652622) (lf 62129453998121) (lf 62129453998121)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 89464347826474012186542088) (lf 9150449844055423057960) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1941645) (lf 13154803780) (lf 1941645) (lf 1941645)) (node (lf 132507192107241) (lf 1062970468674142234) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 7084252369413516525592) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 1008923975818674262) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 108860778528776) (lf 6376087635) (lf 6376087635)) (node (lf 136905641238713) (lf 14765293604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101165338624136) (lf 954857689472204828) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723570860061) (lf 8855464075059188760628) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678058756990325784612) (lf 990906276626694156) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023808609) (lf 999920076843630662) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53330676293661) (lf 9298275991627431346204) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197728441) (lf 9372063005305799114848) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835670185) (lf 120956211429396) (lf 136904835670185) (lf 136904835670185)) (lf 3391773))) (node (node (node (lf 9740061028098481635332) (lf 3506535) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346553378) (lf 9150611973642008690728) (lf 163834346553378) (lf 163834346553378)) (node (lf 1513262256791076936) (lf 120959567183923) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 891820483057057824) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 1080958478770372632) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 1144046258291196016) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 7231790286609372577804) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816699) (lf 8560181066288524214332) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143888236565) (lf 8855220867485170778140) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021037) (lf 7822320312737077985344) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 1153042460282191884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 140751448047696) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 1144008873956327454) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 882782497342382092) (lf 1630279) (lf 1630279)) (node (lf 62129722712165) (lf 127553281785876) (lf 62129722712165) (lf 62129722712165)) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 837764099965665320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 9933086740) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 7305757414586021543962) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 147336437276676) (lf 3506547) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458745999) (lf 954865387127341114) (lf 131404458745999) (lf 131404458745999)) (node (lf 117661972979858) (lf 15973376110) (lf 117661972979858) (lf 117661972979858)) (node (lf 7852564565) (lf 1044949469739221024) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838659603) (lf 9150666008041444212760) (lf 5838659603) (lf 5838659603)) (node (lf 12416622761) (lf 9371810776238875213870) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490653) (lf 1062926485121400844) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 990906280384790596) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873428) (lf 8855301932278463594524) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 9371900862525073948744) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243881) (lf 107761669537806) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195139) (lf 140753461313646) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 11745419399) (lf 9297969753449839362088) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 846775147242684452) (lf 876623) (lf 876623)) (node (lf 7584211049) (lf 990906277566218266) (lf 7584211049) (lf 7584211049))) (node (node (lf 14026924169) (lf 3539325) (lf 14026924169) (lf 14026924169)) (node (lf 1532083) (lf 963880282963492936) (lf 1532083) (lf 1532083)) (node (lf 1098999269653250196) (lf 120955406123016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974935) (lf 1071984262045827104) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 7379454319987958022172) (lf 18143619768329) (lf 18143619768329)) (node (lf 138001528627387) (lf 7379562419573154644020) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520133) (lf 8191237151226128269324) (lf 59930162520133) (lf 59930162520133)) (node (lf 140203773386943) (lf 114362497499206) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 9298167905236374257692) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404901) (lf 130851414065166) (lf 132506789404901) (lf 132506789404901)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 8412616109902717845544) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 120959433859140) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363537) (lf 9445777885523826507802) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 7084261376612771282968) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1026943871886327904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255135771) (lf 8560226073697495678984) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 130852890460196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845128286226) (lf 1035922482765021212) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 8265006138411358617658) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 8781587004781436207116) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023611969) (lf 1153042464174506054) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10625756967207516225564) (lf 7084306415907579953182) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140750441922744) (lf 9150666049822886068324) (lf 140750441922744) (lf 140750441922744)) (node (lf 9150634525732254580904) (lf 7305757411287486660628) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195173))) (node (node (node (lf 9740205152083657170948) (lf 3195245) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884109) (lf 9150666016837537234984) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 1062958375723958342) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 999906875724562464) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657349) (lf 7379481339386699038744) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564839) (lf 6862999539014284247086) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 990873291277369356) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019261) (lf 114361826410556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025429) (lf 6862999529118679597084) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472885) (lf 8486403099391829803072) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777063) (lf 990873291411587086) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904001) (lf 8781713142954398154832) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10773348927598900822020) (lf 7084387480700872769566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 9396215820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441600868458) (lf 1044956069761974292) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309873))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 9150449838557864919070) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457260597382) (lf 846775145766289422) (lf 126457260597382) (lf 126457260597382)) (node (lf 16980517101) (lf 891797393312579610) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268778629) (lf 3162479) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1802291) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 936857579513495584) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 8265006119719660945432) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 7084387489496965791790) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139653010940062) (lf 990876589812301836) (lf 139653010940062) (lf 139653010940062)) (node (lf 14020102025499227553852) (lf 130854501072956) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537050976269) (lf 9150395794262824747036) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 8486511185782886891584) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 936826793187606542) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224555201) (lf 15973711982) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1080958479844114472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035271) (lf 882790197346467866) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192058031) (lf 7674728324857902694426) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997190170861574) (lf 3424633) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7583834159) (lf 1135009372222488634) (lf 7583834159) (lf 7583834159)) (node (lf 1531270608053633044) (lf 135805525524588) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712114389) (lf 14898937888) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 9372080980121890029592) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9150485876150976970798) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942032) (lf 90169349013516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9335178535360133824700) (lf 129755526299716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022454287) (lf 8486403079600620503068) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 8486529204579442917448) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 8191246159524894654478) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 1153051261743923308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 9297996775047603634216) (lf 2751782921) (lf 2751782921)) (node (lf 1941713) (lf 1112516662316040228) (lf 1941713) (lf 1941713)) (node (lf 70926084186193) (lf 14765211674) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13959807112) (lf 3473791) (lf 13959807112) (lf 13959807112)) (node (lf 93089501971846011145191444) (lf 1135017068803883080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 8560136001704948105224) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 990895283120865316) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 9150341751067296202780) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 9298023803242437673012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930430971941) (lf 990900779068473356) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 9445669823322025230406) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342749213) (lf 9298185919634883772444) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592289) (lf 9298239993616737894484) (lf 4362592289) (lf 4362592289)) (node (lf 128108608430249) (lf 8707908115977032499214) (lf 128108608430249) (lf 128108608430249)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 9371846801737359360040) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449862223) (lf 1062957276212330564) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837136) (lf 882808885621522464) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 8264898033328603856920) (lf 46731190542357) (lf 46731190542357)) (node (lf 516119) (lf 1144037462198173792) (lf 516119) (lf 516119)) (node (lf 1826911) (lf 1071977666720940040) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 107764756545596) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 7084333436405832597532) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187757) (lf 9298059835337991585850) (lf 106115557187757) (lf 106115557187757)) (node (lf 9003056068993060733092) (lf 129751768203276) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926889525313) (lf 8781713137456840015942) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6644080675) (lf 954857689606422558) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 9372063014101892137072) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 8560172037099036901396) (lf 8255283307) (lf 8255283307)) (lf 3408169)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 9371846796239801221150) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 120958292705294) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1044919782924877850) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490266249) (lf 3342703) (lf 13490266249) (lf 13490266249)) (node (lf 909359) (lf 1116988376643207214) (lf 909359) (lf 909359)) (node (lf 5839167571) (lf 15570108467) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 1044943972181000224) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957885309074) (lf 8265042148516679974936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 7379562416274619760686) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 882782497342226444) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 1071977670210601020) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506572230805) (lf 8264979100320919928860) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697964) (lf 9371954901322555981888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 1062927584633028622) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 130856782774366) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 8264925063722461151272) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249747652) (lf 103366105989152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131957436235950) (lf 7674737332057157451802) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 167133284139048) (lf 963875884916981824) (lf 167133284139048) (lf 167133284139048)) (node (lf 117112149942421) (lf 76974940848136) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 17180917792) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 7895918118056491204636) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 9150593962542034059310) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 103363488743436) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 1044956072983199812) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030448159) (lf 9371846795140289593372) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953575611) (lf 8855473093253559795784) (lf 12953575611) (lf 12953575611)) (node (lf 57731139051561) (lf 8560226076996030562318) (lf 57731139051561) (lf 57731139051561)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 3825541129) (lf 8265006128515753967656) (lf 3825541129) (lf 3825541129)) (node (lf 1613965) (lf 891820490371940420) (lf 1613965) (lf 1613965)) (node (lf 7584161873) (lf 130852219371546) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812127763) (lf 5829873772398985314328) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1117009267364134996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 990899679288393736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164280) (lf 990900780679086116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84122707067016) (lf 837764099160358940) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723839311931) (lf 9371846808334429126708) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 8781541968785162420236) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 129755660517446) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293663) (lf 9150666010240467468316) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575969) (lf 9298240000213807661152) (lf 8657575969) (lf 8657575969)) (node (lf 136904835899561) (lf 891794094777696276) (lf 136904835899561) (lf 136904835899561)) (lf 3162395))) (node (node (node (lf 22541666164743) (lf 3359079) (lf 22541666164743) (lf 22541666164743)) (node (lf 163831125229602) (lf 9371954888128416448552) (lf 163831125229602) (lf 163831125229602)) (node (lf 53331750412361) (lf 13289021510) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007699) (lf 1044938474622779424) (lf 1007699) (lf 1007699))) (node (node (lf 83418980840616371454885892) (lf 864785696656195608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 1117019162968784998) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 78074720927756) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255135803) (lf 108864268189756) (lf 8255135803) (lf 8255135803))) (node (node (lf 102265051635858) (lf 8264925057125391384604) (lf 102265051635858) (lf 102265051635858)) (node (lf 103916399665309) (lf 9150666026733141884986) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731273482311) (lf 1044956069225103372) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926620958785) (lf 127557308317776) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 1080958479173025822) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 98415417753608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876643) (lf 8707754996888236507156) (lf 876643) (lf 876643)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9372026940224896368670) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 846775146168942612) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 7231862351899992031258) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 147336437276676) (lf 3391859) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449468943) (lf 1080962878159061044) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 13959299104) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 8855301942174068244526) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922144) (lf 120955674558476) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719037) (lf 8707755023276515573828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730837) (lf 7822284264148849655836) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808193998979228) (lf 9372026958916594040896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731273498665) (lf 103363622961166) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770504547611443392) (lf 140753058660456) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 8412526037910170271784) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249731208) (lf 16577691680) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1974385) (lf 8707755000186771390490) (lf 1974385) (lf 1974385))) (node (node (lf 95668115988614) (lf 3391869) (lf 95668115988614) (lf 95668115988614)) (node (lf 417827) (lf 1116998272247857216) (lf 417827) (lf 417827)) (node (lf 990909030104334484) (lf 7305604282303086018568) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991351) (lf 130856648556576) (lf 991351) (lf 991351))) (node (node (lf 7895918115861830975622) (lf 6420223628153316507676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341787) (lf 7084387492795500675124) (lf 4228341787) (lf 4228341787)) (node (lf 126459139874978) (lf 7674728317161321299980) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304358756543) (lf 8707908145663846449220) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014032031887) (lf 8412724189696705167388) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 9298239987019668127816) (lf 12819325103) (lf 12819325103)) (node (lf 66527500509225) (lf 14765113358) (lf 66527500509225) (lf 66527500509225)) (lf 3260685))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 9298023796645367906344) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298741900) (lf 13154312260) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 141303419363565) (lf 1071977667928899610) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161191059) (lf 8264843990133075312664) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 1080981569856733270) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255168603) (lf 8560181037701221892104) (lf 8255168603) (lf 8255168603)) (node (lf 141303956185273) (lf 122056797306916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 963864888726962204) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 9150666023434607001652) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 8191291194421656813580) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808577) (lf 1044956073117417542) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53330676293657) (lf 9372062967922403770396) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624304824) (lf 9372081019704308629600) (lf 106115624304824) (lf 106115624304824)) (node (lf 9150666052579048063176) (lf 7231862348601457147924) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211553))) (node (node (node (lf 9740205143286557491204) (lf 3211625) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 9298185926231953539112) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099144) (lf 120959568076870) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056437) (lf 936856480001851424) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235091) (lf 1116987275789402136) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 1135043457082949752) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 7305577262904345001996) (lf 69825364418591) (lf 69825364418591)) (node (lf 139654890217658) (lf 8707755018878469062716) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 18143888236557) (lf 9150368772665060474908) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021021) (lf 7896107289032050409536) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214755541699262988326) (lf 8560289126291302236172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002305) (lf 1153042464845594704) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528894308389) (lf 7084333437505344225310) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848834) (lf 882782500765073420) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792478821) (lf 129752305074196) (lf 68726792478821) (lf 68726792478821)) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 864785697729937448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 98416625713178) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567834702) (lf 990895282449776666) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11610988677) (lf 3539315) (lf 11610988677) (lf 11610988677)) (node (lf 104465350049934) (lf 1008908582655885370) (lf 104465350049934) (lf 104465350049934)) (node (lf 1744981) (lf 15972884590) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 1062963868517138464) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 9298239960631389061144) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 8265042160611307880494) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 1071933684510359564) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664527037) (lf 8560226106682844512324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873420) (lf 9150449837458353291292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 8855446071655795523656) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755017) (lf 990899679691046926) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 1062977070173093992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 7084387486198430908456) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 882803944261713956) (lf 876635) (lf 876635)) (node (lf 8657969263) (lf 8560226083593100328986) (lf 8657969263) (lf 8657969263))) (node (node (lf 14026907785) (lf 3359103) (lf 14026907785) (lf 14026907785)) (node (lf 1466531) (lf 1008916279237279816) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 990882087102087176) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 1153049056546455584) (lf 2040055) (lf 2040055))) (node (node (lf 18143619751945) (lf 8264898035527627112476) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393243) (lf 7822284277342989189172) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 8560172032700990390284) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099734106334) (lf 990906280519008326) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 855771350710796430) (lf 9371954881531346681884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 136904835916005) (lf 1044956069359321102) (lf 136904835916005) (lf 136904835916005)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 8486403086197690269736) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465167) (lf 120959433367620) (lf 5436465167) (lf 5436465167)) (node (lf 141303419347177) (lf 882795691481792544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 7379409281792660979736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1035951071141085280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844703002650) (lf 14765064200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1121531563521933496) (lf 140748495257636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404368998033204142098) (lf 1080958479038808092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658630518499585720348) (lf 8412580091001303466042) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 130307497435301) (lf 9445669791436188024844) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889590897) (lf 8560289158177139441734) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10625756967207516225560) (lf 7379454321087469649950) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 140750441906360) (lf 9298240002412830916708) (lf 140750441906360) (lf 140750441906360)) (node (lf 9150666052579047833768) (lf 103364025614356) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227941))) (node (node (node (lf 10268778631) (lf 3244397) (lf 10268778631) (lf 10268778631)) (node (lf 129754989961380) (lf 9298239969427482083368) (lf 129754989961380) (lf 129754989961380)) (node (lf 1712329) (lf 13959299123) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 1044942872669356064) (lf 2023651) (lf 2023651))) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564823) (lf 7084360467899201519662) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 7231817308207136849932) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889558125) (lf 14765490236) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025421) (lf 7084360458003596869660) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 8855337980866691924032) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608413863) (lf 7305604285601620901902) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 9445804936808404729936) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10773348927599102173188) (lf 7379562407478526738462) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 16577036300) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 1062970468271489044) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3326257))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 9371810767442782191646) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575462789254) (lf 882803942785318926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091565) (lf 936833390257373210) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (node (lf 385063) (lf 864786797510000686) (lf 385063) (lf 385063)) (node (lf 15101206729) (lf 1802419) (lf 15101206729) (lf 15101206729)) (node (lf 1859763) (lf 13288128544) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 8855301930079440338968) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 7379535394676855488558) (lf 1515577) (lf 1515577)) (node (lf 139652943757470) (lf 8707556834106585333772) (lf 139652943757470) (lf 139652943757470)) (node (lf 14020088513050675347516) (lf 140750105870396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799912972) (lf 9297969746852769595420) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139100905971869) (lf 8855446067257749012544) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076843046387410583718) (lf 9529720846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250817) (lf 17181671552) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1135001675372658728) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 891811142845382682) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735727) (lf 107762474844186) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1216014782356905990) (lf 3449251) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7583834153) (lf 1144016571477246010) (lf 7583834153) (lf 7583834153)) (node (lf 1531287650685304852) (lf 130856648556595) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114357) (lf 15570108448) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 774706007795548188) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 9298059828740921819182) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668560) (lf 990882087370522636) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445872510601273245884) (lf 130855037943876) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52229017165851) (lf 8855337961075482624028) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 8855464086054305038408) (lf 4228243487) (lf 4228243487)) (node (lf 62129454227497) (lf 8707754993589701623822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 1153052361255551086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 7379562412976084877352) (lf 3825541157) (lf 3825541157)) (node (lf 1712269) (lf 1062947929356861476) (lf 1712269) (lf 1712269)) (node (lf 8657969261) (lf 122056126218266) (lf 8657969261) (lf 8657969261))) (node (node (lf 13959790728) (lf 131952938975299) (lf 13959790728) (lf 13959790728)) (node (lf 93091568025198314593337380) (lf 1144024268058640456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 7305793433487435923464) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 107763145932836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84122774184073) (lf 9371702679952213475356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 8191246158425383026700) (lf 57731139018789) (lf 57731139018789)) (node (lf 2105473) (lf 14765572166) (lf 2105473) (lf 2105473))) (node (node (lf 53328528793629) (lf 9371972895929856196636) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362575905) (lf 8855446079352376918102) (lf 4362575905) (lf 4362575905)) (node (lf 136905372803301) (lf 84672327663636) (lf 136905372803301) (lf 136905372803301)) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 1044928033423917192) (lf 8855446054063609479208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989263) (lf 1071964475467087940) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011597586640) (lf 891816085010481184) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46732801155093) (lf 9150341748868272947224) (lf 46732801155093) (lf 46732801155093)) (node (lf 319511) (lf 1035953270164340836) (lf 319511) (lf 319511)) (node (lf 69825498701915) (lf 1153042460013756424) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833435) (lf 990899682778054716) (lf 8523833435) (lf 8523833435))) (node (node (lf 837756402579759250) (lf 7379481341585722294300) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 9371846811632964010042) (lf 106115557187741) (lf 106115557187741)) (node (lf 9003074083391570215076) (lf 130851279847436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889394241) (lf 9445795924111591833670) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 319523) (lf 963864888861179934) (lf 319523) (lf 319523)) (node (lf 11953940565910847266882) (lf 9372081028500401651824) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 893035) (lf 7674737328758622568468) (lf 893035) (lf 893035)) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 8855446048566051340318) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 120955809488910) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484269) (lf 1062934181702795290) (lf 16980484269) (lf 16980484269))) (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 837768498280611892) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 15570722920) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 1062958370958917664) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230218758660702340) (lf 8855337958876459368472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 7822284274044454305838) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 891789696731185164) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768189) (lf 7674737355146901635140) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230797) (lf 8855274910680699322396) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697948) (lf 8855464081656258527296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243941) (lf 1152999578522615822) (lf 62129454243941) (lf 62129454243941)) (node (lf 9482770506747171700928) (lf 140752387571806) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 11342766243) (lf 8412499016312405999656) (lf 11342766243) (lf 11342766243)) (node (lf 936859236700815496) (lf 107764152565792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654084812974) (lf 108861986488346) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 1008911881190768704) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 990868892962357256) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 122060555403296) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 8264852999531353325596) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 990895281510252556) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 1062970471492714564) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52228882915343) (lf 8412670146501176623132) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642313) (lf 8707800029585975410702) (lf 66528037642313) (lf 66528037642313)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 7046897705) (lf 8412580081105698816040) (lf 7046897705) (lf 7046897705)) (node (lf 1941725) (lf 1112497972765573188) (lf 1941725) (lf 1941725)) (node (lf 8657969233) (lf 999920073890840602) (lf 8657969233) (lf 8657969233))) (node (node (lf 5570256915) (lf 774704908015468568) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 1135023665873649748) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 8560172030501967134728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 8707755005684329529380) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101165338640532) (lf 864785696924631068) (lf 101165338640532) (lf 101165338640532)) (node (lf 33539064504349) (lf 8855446060660679245876) (lf 33539064504349) (lf 33539064504349)) (node (lf 64328208785445) (lf 9445624755439914237964) (lf 64328208785445) (lf 64328208785445)) (node (lf 70927023841345) (lf 130855172161606) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342732825) (lf 9298239962830412316700) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241696) (lf 9372026976508780085344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 936830091722489876) (lf 136905372803273) (lf 136905372803273)) (lf 3195163))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 40134925950981) (lf 40134925950981)) (node (lf 163834346455074) (lf 8486529186987256873000) (lf 163834346455074) (lf 163834346455074)) (node (lf 62128917192783) (lf 13288529990) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 1062952873400696864) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237060) (lf 900814493675225112) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515687) (lf 1117024660526923888) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 990869992742436876) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 990900782289698876) (lf 17114833147) (lf 17114833147))) (node (node (lf 102265185853586) (lf 8412499009715336232988) (lf 102265185853586) (lf 102265185853586)) (node (lf 139100906021045) (lf 9298239979323086733370) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 1062970467734618124) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926084087873) (lf 129756331606096) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15235080355) (lf 1116987276192055326) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 846775145363636232) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007723) (lf 114359142055956) (lf 1007723) (lf 1007723)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 9372080983420424912926) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 882803943187972116) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856897071) (lf 990882088310046746) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17985282052) (lf 3424627) (lf 17985282052) (lf 17985282052)) (node (lf 7449468943) (lf 1135006073687605300) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 16577822828) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 120960238354464) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 9298167903037351002136) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 9150449847353957941294) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088807456) (lf 999876089398689804) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 141304224653533) (lf 9445624786226239815748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 846763051944411276) (lf 8265006121918684200988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 9298276011418640646208) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 990895281644470286) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 130857722298476) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 8855247895680004816936) (lf 11745419427) (lf 11745419427)) (node (lf 647235) (lf 127550328561696) (lf 647235) (lf 647235)) (node (lf 62129856946257) (lf 8781541976481743814682) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 417811) (lf 1135012670757371968) (lf 417811) (lf 417811)) (node (lf 1098995421161226388) (lf 891787497707929608) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040503) (lf 140752253354016) (lf 1040503) (lf 1040503))) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 7379535397975390371892) (lf 8254873627) (lf 8254873627)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 9445777908613570691140) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606218076303) (lf 8855446047466539712540) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9372026963314640552008) (lf 12819325087) (lf 12819325087)) (node (lf 108807456308923179341512744) (lf 122055320911886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402149) (lf 9371810772940340330536) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 16577495108) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363561) (lf 1153042461221715994) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 8855139800492854706200) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 1117010366875762774) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 8707754990291166740488) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 127554355527716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 32437673631771) (lf 1008900885000749084) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 7379562422871689527354) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132901) (lf 8560226075896518934540) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023743073) (lf 1062970471626932294) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10625612834976808796184) (lf 9372080982320913285148) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027620231151800) (lf 8855473108646722584676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9150666052579048063144) (lf 90169885884436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277089))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 8855473075661373751336) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 120959567585350) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007267) (lf 13153894432) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 1135001674298916888) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 1144050656337707128) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 7674512144379207122956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 8781541995173441486908) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477275) (lf 9297942725255005323292) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138605) (lf 8265042170506912530496) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608643271) (lf 8781713105571002810380) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969569) (lf 8707863116264642429008) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10773348927599102173218) (lf 9297942726354516951070) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98530627489893313900199942) (lf 9395658764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 130851816718356) (lf 68727060930661) (lf 68727060930661)) (lf 3211569)))) (node (node (node (node (lf 89070240841860) (lf 3309885) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412490009117514285188) (lf 954857690277511208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 806234503587856410) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 8707709964190497603610) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11611119757) (lf 3252619) (lf 11611119757) (lf 11611119757)) (node (lf 130854635823270) (lf 1026922981165400122) (lf 130854635823270) (lf 130854635823270)) (node (lf 46734814781461) (lf 127558113624115) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1071971067906097184) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838659591) (lf 9372026936926361485336) (lf 5838659591) (lf 5838659591)) (node (lf 16711622837) (lf 8412616113201252728878) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564942032) (lf 1152998479010988044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131228) (lf 14765555780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 9150593976835685220424) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 8560172033800502018062) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 1071984269427851368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 8412553059507934543912) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 891811143516471332) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7584211025) (lf 8707800036183045177370) (lf 7584211025) (lf 7584211025))) (node (node (lf 9530605704) (lf 3383707) (lf 9530605704) (lf 9530605704)) (node (lf 1466515) (lf 1026930677746794568) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 7231970428395444469768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 1071986461069115424) (lf 2089207) (lf 2089207))) (node (node (lf 31338296188949) (lf 8412471988117571960860) (lf 31338296188949) (lf 31338296188949)) (node (lf 855787295844221082) (lf 8265006135112823734324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 55531981545509) (lf 8781532961585907662860) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881521099734106302) (lf 8560226107782356140102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459926) (lf 8486529180390187106332) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 8855446078252865290324) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659625) (lf 1062970467868835854) (lf 128108608659625) (lf 128108608659625)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3162463) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 8855337967672552390696) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 999906881429028932) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856721) (lf 120957285204000) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 8264852997332330070040) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1080987067414872160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101304989) (lf 127552476479496) (lf 15101304989) (lf 15101304989)) (node (lf 1153058410315186360) (lf 1062970469345230884) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404369013426501156891) (lf 1116987276057837596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658900736126696767516) (lf 8855301948771138011194) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9003074085041039229124) (lf 14765096972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590881) (lf 8707863110767084290118) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10625756967207516209176) (lf 8264898036627138740254) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 565315) (lf 9372081021903331885156) (lf 565315) (lf 565315)) (node (lf 9150666052578913616040) (lf 990895282047123476) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309861))) (node (node (node (lf 11342520455) (lf 3260781) (lf 11342520455) (lf 11342520455)) (node (lf 129753983254668) (lf 9372026945722454507560) (lf 129753983254668) (lf 129753983254668)) (node (lf 16175079633) (lf 13960110160) (lf 16175079633) (lf 16175079633)) (node (lf 2023635) (lf 1062957271447273504) (lf 2023635) (lf 2023635))) (node (node (lf 117108525703317) (lf 7084387477402337886232) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023615) (lf 7379508373079091216430) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 7305604284502109274124) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 122058407919676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143888187405) (lf 7379508363183486566428) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472877) (lf 9150485886046581620800) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 84671925010446) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 14899970142) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 95119098552483) (lf 7896071241543333707806) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007083520135) (lf 135804451127308) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441600868452) (lf 1071977667526246420) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p26234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f42734d0c91a65108685384212142116c22e84390a12432c2248e691b6a3bf47c281830e62026428287af034606dc45790c31c8939a686590a1214e108422d8e6908923ad2734c44908ba142439885051cd2433c0be90cca19f36240db8e0aa19b10e428487310a0a068c86450cb88ba366c850845b0a12432c28287311e4d432e85390a1084210e40d181b72196380c732817d2191432e85384210872389c772817521930264863c7af218b22bc861c7cd21830cc40af50a7a14e11242288d36a14f357c2268f1e89771cc4282442188ba108425d471580760242387c70f0e2a1a2a851c05f084610127ecc29d0c6512ee6da84491b351086284843908da4284853809308de10ec235806521461cc42828501034606e40dd81b72176108425d84551c8a3e047c1817520de3f64202863308460a148558cdc9fb3321c36180650126160c1fe830507a6031c01d85fb0dee1e441948fd8897742ec36181a300ca024c224871b1c4e3c8c6298f2502ea41bc860858307fa0c141e9879106520cac0638091007217e42a28ec6884342ec03280930a12108485f84551cfe1c6c25d90c1816618ca7ffc24b1ffd12ee61786c300ca160c1fe830507a61e4436283290656031c04880391cba092c25d50bf88923a8a85ec1f304fd108621084491cf942ee32b85790c55108622a84211d61428e22d90a3217311247c2506f90f2220445788610f9a1edc83750afa162025a850d0af214142de2fd90b59f7e0262859c2bf057a007a858cfbf0bf542be22484591efd42b622c8f48a15700841288ffc884315e42108404a15304dc0ea809104860ab2853c44f08963c7a852c8610ff5428e22d8f26a143116479045d3805a174a84fc2610292024284ec02902fe025284dc22b1f554266014809b1f7e17e284bc8611101425609684caa06b1afc1dc90348e831afc3a0509381a6007a848c32904d1423e37086b70e961864395508d857203f418e82dc867f0aec19f508b83c61f72844c82b1089421e016809708e642163dc882110950cfe1db833e8db71af436d45b98d7a16e2841c0772103227c3d5505585a2099a45ed055117941fe458887a9fb71af47ed507d81fe066283dc32b1fb541e61d9877b07b50ce61598157067141de1598338917f22fc45e50758d7a0ca436c507385fa0f6a838c0c902b941be04a800302b920ae458882aa0db403c1f5506782ba3f0c3d745d3a0ce02522dcc5d30b7141ae0989069892a1332833c3e920cb1ee44108830904f209c41488ba902322fc408506387760a72830d04d059140be35e8329205d417e35e85cd0db1417635e902ea0b70ec41ed504f8d6a0c348274fcb877a18b2429d05510a5201e1748fcb0fc51e963d2880685930ac4164473d8d7e1bbc39e5059916e213a82bc2b906f60c6435682dc90130ba4366880920ab22fc45047e791221f9a829c2ef0539209641288a5914e2292828c2b906320b72827c6cd058e413640088a2a0970764824c7b111621f52823c6810e3d41163568720a0871e94413504187660f6a81fce511ada05d4758503d8a5e157a42cc85910e3224443848938d7a1a9c18f86d88f9322dc3e447a78f4e224c338503ba0461f1a81cc8010f9140de2978586900322dc40050358de61d02819c7a710120ba2436c8bf10d93f562468fd501f540c611e86250b1140be35086d8911f2244447502d8dde1a2a815c6b105bd1f2e0ba8dd28f471e8c3e5502985761afc379868a85b70ae416d42df85720b7a813c86d117e1f8a812c5e70bf5408e45f88528e7f1bbc39f472783d6090216cc2b905b11c8e39386750e45408649c8a33069e28f280fc6c302521254265501d8d7a1a8c805501985760cfa803c6bd203115a635587248ac71af480343dd8d8208e4299858482a7158c33b8568829b054c178814c87b30f7417683d8a037295c526875314a5406619486a50db9405e5c68bcf0ed62f4a80ac0d302d1404e357855ea0231df41d9874090ef0c9c13447a18f4221da807c87d10eb227c41644c38d76130a36fc6bd0b730ca436f44bb887615142fc85b910f622c443a44b5896a19e425d500d8cea1a0c259426b8e6218ba133c26705de09aa805c3290db9402619586dea00f0cac36e5005847a14bc2c250038d461b5a800c13109fe0efc26586830e813ffe0158ffd812e0aa47fdc7b111621fda7fcc4171fbd3fde45787ea9feb0f7c2a1802707d53fce3218ff18a8617e27f7c3df0a9a00cc1f547f18f421fc27f6c3eb0f3b1e744164feb905e1f7e43087de9fd302a47f3cfc104dd3f9645887ec9fc70a540544fc19f821fb23eec02b0fba025a7f0c033049210447efc04d00ed1e663d787990fd63f762f5828d04dd3f6e35086da9fb30cac0484fd786460f6a7eac67110aa3f4e45b88948f3b1e743d98096906722bc4194fd18c7217e27e7c5e70bf13f3617487ff1f9722fc4044fc98fd622bc3d74fc780a602a27e2c8af0f753f0e45787cc9f8322c43de4fbf910221843db47dd83f21ecc172c89f0fb90b8617082e5079d3ef634b870290cb219c43240fb891a12fa078c0f101f6007a7ddc6c1046a0c127dcc32302a13ede7db8be10b4e29e27dbc58f0b2a29ea7dac58f0b262eca7d9c58f0a5a15427d8c09f03413ebe04f82829f5b04a42654fab8a5a15ca7d4c1ff041a007a363c6b50d8d) (q (ReplayFast.packedGroup 6 0x3d143db87311b26218405988810c5e3fc432b8f3e8843030c6e687c9018e016402386f719fe3a3c6a583c7013210843db87b110c222c43fd87d51afb0aac0ed8d4d850a068c05a4cff88b6030c6e687c90892011c37f881b1a9a068c05981b719fe10ec6be4d4d9b9a438c6c983c719eb0f64140894e8f931f24427d0ad1e751f260b880c3018e01640358449008e10e421b8cf51e823a3c6a58f15078e02643db87af0f62218445788b10ff61f343ea82ab055a0a1405a81a3036e075c0ed81971c6a0c5423680df02ba174c06680cf0d2e129c0a187c9109d33d60b880c3018e112402386ff196e206c67a8f451b26068c05981b71c5a33fc6a64cf5808e1bfc26f817100b2112421d8cf5034602cc0db8cff1afb3d443988d4d0c5e388c32b8ff11c65353621d84390e6239a43178ff10cae43246a44cf5a1c6364c28280b5078e0f64674c62719af0a045594cb788b635047428099196b0f1c3db88610ff632ae14682aa9037030c06380591d223d0c6a683c721b61edc3d78861115e1fec3e682ab050a02d40d181b7219638da023c0471dd91fb639d85048fd7196c13540738cb60a044ae404780e6011c0c08177078e05c46558da108760a2c15587f7116221ec3f685fb04e238d46f6832f0f77034c0b647ab8de20d02039cce9195632d4023807305163682039c7eb078e10ec15587f70fea1fe445888af113e21ec3f6881b0f761eac2fd835f06c2369c7a08e35065e0b0405e826f19ae001400581e103c6029476781a3007e05ac04f8189043637b4121813d00e51fae1e3843b0fd642dc85a85fa808f33a46558cb51d0a360c86b80bd10f221ec65b88af11621eec3fb804705160aaa023c04708ce3a2c2348e9107923a4c398851d08ce3a2c14580a503461412674ccab018633a467a818308863512674ccab1afa0f1c83788b10fee0aac21d90b70bf6220443087b701320a2c67450b78516369a837c43b10f61ec42fd80991a953bae19183d48fd70cc4775835f0fd622bc40c4ef1887241ba775c43b21d5386e7fb88789bcf05241824ddb887241c26a3c28507820aaa67fc881218a218467f87b70131348e3798340995732d465580b91e7532ae65a8cab1dea34ac77590e501763302655ccab19ea060c6a14cf59d1e343c8688e89005a11247394cab996a379c6be83c71bb6068c21d8d470176435445887d50fee075c15690d9026e0f1c43f88811112218440e87b706c202641608cff1956092409e8d451a4633d402080d3031a04226f3c43b1e8242dc6a04ddb8876437445887f705560ab414280b50026006c02c8de7048621fc440888910c220743db80991956092486f8d229a8f35f46ed843b1de2352c6a385fa9bcf17ec8704d47910221843db80991a8e069c8624ddb996a376c87790c31bb632d46f381b701723a140bb8e2c9bcf430c0b88ddb196a386c0bb8181017238b480a8de6a187376c65a90c321df02e477550c39bb643bc0d181b71c5e32d421d90c5218543be6ed8e1b078e32d421d90ef218621ec43f88b111121fdc40e82ab06be0a1419780b5017200640b78e2ca1df10ec85a90c38bf602e47a050b590fe222440e8e6786620d7a70dcddb196a02e47424ddba16a05c46e68e671a5605d40bf8e1b1bb638160db90149b9b37340db90f11c0a05f46874dcd82e2373468790f10302405467a4dcd82e2060c0be81851c0a40546e650b59a863bc621d80990f6e218444090d89afb435c85a8d0e9af320843dc4cb59afa35e40d18459087632d47788ef51cce06dc2fd8e1b2186330487480b71a5543a621c817520dd430e8728d2b08a23bba65ad0ad21d232d23ebc8890fad32d66bc81a3036e430c8778cb502ee43d265ac0b7196943de3fb82aaa1eb10ec86285fb016e335a879c7eb115e1fd2877cd79034643bc878c18302ee33fa877c43b21de33fc85b8e34a1df10ec86c90c58872431443c50c39af2068c21c90d7196e430c05b8d0f02fa41ba874cd79036e43a474490ef02ee38c2877c43b21de17ec7ab50ef878e21fc444881d06be0cc471850e988a23be60358ef788d6031a6bcc45d1b42116c6bc845921d23bc477c8ef71b263bba876c6c3099943a67a38d7908a243a2875c33104e143a623590e3078e437445887f705560a14873c0b500b2031a86ec43b10f617ec86e4d938e62364a871c45908b63a4c7458e910e623a246c9c51b0a0935f622e8da09af335e42288f469af310ec7a685fb110221843db845d21c633a46c990d1013205f401481711afa40546bc50e388763d342fd887b11621fdc23580c700b2438c05a50e580424342871c28505560f241e68e66a1c33bd46a590dd11621fdc15582ad050a090c05a80190026006c02c8cd70042092404b8ecf0f6e218440f90df02e205f40b48e34a1bf0d841608281043543766a587b10132060c74750db8306026286cc5fb1e99435e21d85fb1d1d43563d8887b087617ec66b8d4b21a7008404b50d1887642ba867c6c30d7e141a210c46d086e14242718421093a174a866c6c30d7e1402865c45b0872057c1988f04a14f096c04844218842429c22490cb0a223e1a865d0bf214f429c2888e76a14f108479446d38da61a2a850c02100ed108621090a72141430e0db8e04a14f112422b8f46a0cf05d483350a18842115c7885067a13a032483347d19112) (ReplayFast.packedGroup 6 0x196c2fd4895804222523fdc3cd1e0d196e37b80bb0882120423e84831d9e0f647358ee7005a330c0268411173a2df40ea80748a33118478244cd8042094404b8ffb05590d0e5408a6b0ea62a12039c04700e633dc1a144bb8e660a6c317434388be3dfa1a0c2bb076e0d0a039c009008e118423180730976146428e865b07b21c8c1a080b919620f1c6df8ce709162e4a1a0c1710f7232ec0db90cf02d205ac00c82bf01b6035c05a84cd0536141c39b83408977110c32d87fb197612ec1ec872319620f1c6df8ce7017a2e4c6598659091236f420b8b80996332ec6c68d8f19ce0f245c98659091202f46c58b81082e32c265dcd89030633ba3fdc1710fd602e43dcc7b9030605dc68247eb836e05a40b585050fda0afc69147b99a2a05f4705465b8cb602e46e0465b9d6a060c6b844bb89761fac1d7905307a912ee32d873109761af43ca44bb8cb61cc425d87930f2a1a8439286831b421402039c009088e011c23187b919ee36fc67b87b90ff63acc1e38009197606dc0ce807319e932ee69a83d90906335a3dcc7fb0012011c2318cbb078e33dc67287b91a22011c00487fb197633dc67283c70a3a196c3988cd70a020ec41ea86c30262133419286790d061c943c647b983460f1c0db819d00e60f64391899f0dfe35cc3dc8e5699cb0f1c2318ce51aaa1474688c3d90e46339c6884d558a0a1cc41ec872319ce120c5c94ce78dfe370a672c3c719ca14741ec8723078e344437f8f8699cb12ec1ec87230176110423e848316fa2e4c37f8ce708223cca65dc7fb0012011c231843b19ee362465d81a3036e067403983d90e4633944cf85fb0792384c7788d1e997702ec65d8d358a3a12ea65dccbb07b21c8c67290e51a3e0f24688c281156d339637f8eb68ff7011c23084631b76002402387fb01723392680c2ef053d339623084631b76068c0db84611d56359c3dc8e4c8ff70024023846108c634043fd481b878e0aaa3fdccf7008e11842318dc1008e11847cb8cf70012011c05d846108763ad46b88ce5078e02643db886111021fec2fc82ab055a14dc1428243049202d440d8ee09a0302e46dd4cf788860022675c5c904411ff641087fc89bf004c26f4ce98af6222636a83048013011c0048888912b09447fc488988ae3bea43fc8950ce10d7e198843906bd002600487cd008d21ee0bb8e3a907315ac2eb482d816a00640b7481d8036087a3e6c4571ed1137e00d821a8013011c0048451018614243e6851b08ae20b41e384df1ab2060c40e90da89bf115c28487cd0a3620b41e3843b09be068c0db8ce90dfe17ec43d8881116221843ea87b721b6213c0bb8d0089bf0f6426f8171030605dc0c08d01202a33da26fc28109be253a3e6c46308be115c6aa8dab1d32060c1e387cd103b1edc3d8886111621fec3ea82ab03b6206614281a321cd0026023800908a220721afc35f02be3f0c40c481d88c6115c21d8839103a33ac6d78d851b661bfc85890da9073117c22b843b1ef23ddc37f90b10f99207622b882d078e20746ac90db0f6e21843fd82ab050a439c0d181b70f7238fa40ec3c708ae10ec41c81a3036e33a437f85fb10fe22044448861103a1edc86d8d0102ee399a674cd5d0f72390a41cc3c708c2115c21d90e70a0a0a1441c86ff0bf621ec45890f690730f646748f7c905b10ec74e8ea11a221bfc2fd888110c21edc04c817102fa06147038e051b9d0026023846108c6117c22b80091eee36bc7bd8e9d1b26068c0db8e3f0f7211446ac47b982ee10e486390da8013114421d80090bf6220443087b7008e118c22b87cd0f7233ac86d8d848f9b117c22b8d5521b63a623dcc047087600242fd888110c21edc3dc8879115e1f3422b84391b26068c0db882d21b634040bb90c0905b3444703817d1de11ee623084571d3e436c6ad400988a2002221bc45f1ed5002602386f708c2118c22f8457089200246d58ceb1b6236146cc87310306026471987b71b5a218432b87fb1a8d002637b845f08ae3dac224846108ae10ec21c8437001234446ad8d351b263b3c0d181b70cae34046ab8177081e150c7f8887910fa22bc44f87cd105a057400183ea8013112423084571c821cc46c98ecf0a02068c0db8657097a115c21d8439086e38f473a8e251e3a0f1c0c190db21d21edc3dc87af0bf2218441088af0ff620e43e682ad02ba16542d6800907f538f621d8439005a025c3db87af10c222bc44087cd1fe23a6c71e818321813b3e3988ece9c8310e474f83c70306436c3db87af10c222bc3fd87cd05560a1487381a3036e43047204f3d805a150c7f64f158916121c5be4eed90f622c44224ecf8f261e3419283d5037614126a3c7931a8e18ba03dc2850555011e0238eec80f301ec0008078808f011c7a34e6985fa0f5271bcff10a8641b2719c43b005a3fc47df809a9bdb1b0c8354da78f261e3419283d49b4304c42664d8381da1f0e44f87c29a9722944314857914e215a023c443008d350615d834099ff0cac1824047808e3d1a3ecc8210fb1011e2288046996f1b0c8344047808e3cf40238d450872117474483c70306436c3db87af10c222bc3fd87cd05560a146d190ad21ce068c0db90c11c61213e1e381da9037004c00d8281043d1f261108421859e0c12023c84f01861124023843b1b9a10847a08d411e1e1bfc65b881b0132))) (q (ReplayFast.packedGroup 6 0x43c601090ef913643ae8428096a1d300a404b4ff98b2a3fe2872c1c50555438e7e287f4a14f052485350e1801642b286fc57d0609437618e814ea1831ac486050d984b609547d490d781a20c126e1cdc3101933d63218cf49fd73fac0fc50d58f5a01da865c7d503b143262f385f9212e2032863c0330a9a0fb2862c5e71015430e0298463014d0d7e257835ea183085416d50bb8bce203a85bc7310c5542d614a80aaa1630a2c856c5e704dd428619782729f8f05b47e381689fc711a47f1509f861a1b2284dc0c9202142661db816ca12b08e429981f0a11f15347e8c5e11fa141ee0a78090a0df1ec484e4ff38bce3fca836c31d05b941ae1da8d40a0d30a6c05a83bf0c65419614c829b0609417e0058fdca0a706e4827c1bb060940de24c90eca06306343dd501f898a126a80ec209003d19c683b88170ce140460d384d702b93c260bf8f091f55403e0308063060910de0da8436a017129c804c851107d401624684bf094e416442a50038772141a800c01b04413f262f382731f9202627fac14706093fb603483049fc3119c7f04fe7819203aa7f0c1ab014d3f4e1db8d409f8f0edc3d54fb5863a05427d6cf7701293eae09e8074866f0cd419b8a9c9e831a9c7a04f7d8402007a7bdc1090d66042a1a0c6f106813de60168547012e3dde83283ea9ecf1ec404b4f5f834605a27a1c5a91289348e3298d229e830c7c36d4ef1803a087a089c2491de2011a086c113002a043279ed0d31102428242fc86f10be1542799c3b50f55225677888949e13220404a4ef59fc23bc644090d29d9f1ebc7e28e969d43103c74e4e9f8e261a2a44fc7b70f5e1fc47e2889e8f3300ac0f1879901353a762a383ea9d373a5c3de87b101313a663d7809a9d2f0a2c6dd42e990e20ba2742c4c90269399e2a3841d07d5390e41983f89c831cc485d4e3f800a09ba357c7310a0104be095812f003d02b67f380ac89731abc25c4e3d83c609ba71dc05f003d38d680f84029c6710441f44e2d8e5a20844614e2590d221ba703c065050a02d26e7c1eb003d3736256868a9b87222c30f4d238af218b2661c065016932ee0458402916f179c1458270916b14141dcc6f307723502458c2951b7522be2f082950c41229e2bc8404913f02a4005826e913b00b47f6489b88ae330a44cc4571975225e1ef8f3c91231a4c827488587be348a43fc037213d219e35c909a8f9705e43e5483d8d723eaa2bac6b90ae915c635c85708ae71ae42b943e987be0fa21f6c3df07d90f9e1ef83e687d70f7c1f544bf8d7612fa07dc6bb01f51b2e35a86ca8d9f1ad436746c98d6a1b22366c6b50d99130635d84c08e5b1adc396472b8d6e1caa1fac3e107e90fee1f083fa87f30f841fc48298b223ed2162c2b105890b1e15882c685970ac416543f787c20fda3d5c2bb0f55205e41488168fd320a43f44821914e20f23e2c8a70f89048641081208fe720843f947e190421f823e0c8210f81203e458880e802322c400847db91621f6a26ec86709b9216e433885a90a3219c428486b912221aa434c8b710fd218645b88b490bf22dc4344813916e204a3e9c8b70fa5207e430881e906f227c41b480b915e202a42ec8af11092106457885e8ce32274338483f913619c241ec8970ce120ee44c867089bb217426e443f907e10fa407c83d087d2036420843e901720ec21f42e9901e0ba23e2c80d05d11e6e40582e882431f1409040118f3600423cfc79f002133d61ef841d0a86009c67a4dbb88c63f1a6d9c6bd20f536c61d4908e9b5f126484a473f8d7e1cfa6d6c32920bd36ae36090309b431b0481b4d998d7e40426cac6bf2001363e35e90089b1b1af48014d8b8d7a402a6c2c6c12009357620e8ff4868b0aec1a247458d7e1d1236ec6bd0db91b6635e86d88daf1af436b47438d7e1d0a06ec2bf01b90b7615c82dc8b0f1b042c3458b8d82162a2c2c6c10b091626360858883e30af40f84d5b8d863eb2268c6c309a1132e36184ca899f1b0c2674d598b9a40726abc82b0f51222e430888a9aab179c84c4d23805a15347f64d1180b601741824cf78bc2188267ac3eb19cf403c2fc4ce5881a00b467284748f5b20843d64ce5908a335e3d880949987104c23a4cbb882a11d2023c04d2141002602380091df52a7617486711fa6202a004c00908ae192477a47cd84ba0c12386c2c1044b0a0410ec225002e087221bc1b10609011e00480470e1a10dc02380091e761c3622b84590c923d7a023c70d008e1f323e7c8b10f9d21ee43d8e96948b0c841ea47eb85462912386cf3b001219247a6404788a2011a1afc4ab0d15011e004835f08ae011c7b986471edd011e02380090c6a01ca28cc03904be08921afc0470012373428c82810a36002428c8d93036e068c31a8ecf0dee1c341a0835f0c9211bc71a833115390d7e7428e2d078e0d7a28cc5191e82193c7b345198c8e19247a240738e62364c059862e808f0024023846108ae3dc2023c0471e82116c7b240478c7219247a1400980e6011c2318d9500e60024023845f0a32110c7844519801214640b88073008e118405c8cf71e1a196c24087ea8cb734bc73581751c39146603980470a32196a658c25100f122063d487b191621ec232dc45f1dfd146600480b919ee01cc6978047001201cc67b8f030a3202643d888b10f5210ec3db88611102) (q (ReplayFast.packedGroup 6 0x16c436452198d320b22413c3130d1a0d3437283cf104e1c0290bc693058d485635682daa42703f40a7419781fa065a908c76d241f1a4c8cc46d78d421b5a906c6e520ed482e3a792098dc21cb2903c3b5068948161da862e82c33fdc7e1827104da10f40078160a407218445148258d1a2092837d06f108948061688198a3ff1ba43964e478356391a8fec31b0d62084416f51fb8dd213bc3964cd78042335a453c425114d47ce35391f2814f029c0ae51f9809e01443e251f78c9a11d2076c0c901d947d618f82dca3e70c7c36e51f1863e1a9c16d40a78872029a8f7cea302ea39126e3cdc702ea05e46e84dc7a3de371a6c3c8bf0fc506be0d78d87034e36da0d7c1af034a3a928f7c17f1c1147b625e8500a3d70ab47fd8098a3d31a942b151e786fa0f62871c0ab21c60aaa8f2c039059a096c10d5105a20a226a8f1c2a9061e0aaa8f0c1e31fb9477e0158096a3bb0194202404b8092012a8edc583060947667e2916ea3af02a487182a8a3ab0a2c154511d8bd644728e9c32704c51eb602684150f59474618082628f5b1eb444c51cf863a0b62853c039214d1fce0f8801e84df187c3f9826ea39b17240a94f7b9ef612cc08551cb8eb62dfa40ec01310391fce3f9888ca393109c8e3c05f08091eb63d68076a38b0c6c16c51c385a2086a8e0c065114d46fe0c58e04a37b09540f5821aa37703440a3810e81530a2c05451b98ab6155434551b788b211da8dac03b07e146ce18682caa36308ac8d7c52d0ae946b6032857f08093fe601388451086211c415883321023fe41f551ab88b618dc23b51a98c9a11e289cc463227133d62f38cf4a297230c396480d8832452c8b347d1843e08740f682d30d1510fe2f38331087e20343e887f102c2003c89a51a7878e0ab28d2c6490bce11dc8d1ceed0bf14506013841b07d144e64198fc500a644e405384bd22814686880883ca33f01341fc519d887617e26c2c5570c2116ee2dd8d84a157131406d849a8cd71c6430844a98c9a42aa252c4a90cd61292888c30b2221466e08e80faa3330c343654fed80ce3fb28cbc029012a42148a851958ed22aca8c9c089064e052a8c8c04d082201d2025c04b2065463e00e8017021d46360458150a2f716a43664b3d891a129a481cd4102d923f68bd88fd01ca240a4cccf6f13323c92481c0e3167923f647e88d2901316ac122880891fb23f40748902a31701942014999883633824cac993132a0f944cc518985fa0bb40a85187802640028c2c45b0c7e11d28c1d04d05953f4e0b68fd302d14606020810f22ff0074110517d88c644e28bdc8d312fa039c4ca515788ba11ca55fc19502192a3e34886ca8207122c06184510a5103d608180f5003d0d3e547834f12960d244a7434f951e0d2c1a78a9094bb455c530859714b92a665608abf0b462b0a04dc0c90052026c0b04a978af218b414e806509961022547c94d151e0d5454c4a93952e2b3c34c8a92952f1a7c34b8a96a2f33d34792840d1edd45de8bb8ab7152e0d245525177a2ee2a641a88a90a2ef0d341ab8a8ea2c7458c79d841b1e21458e20884151e31049e08291628247049c091801ea2eb106c0138074a2e700b404b515d8c4a296a664c027004a30f2663ccc722ba33228b8c71b09c545be4218474a2db00c48b3516b8a9a151469e51698f62211423a51678a8610641f54fad805a3eb28b2c12d003d026e3e887b50135458e35982dea2c31b8488a870311832184460515f88ba02aa8aec41d082e3c3a663c4190826107c6634b6586b60d3c5b2514ba11211d252dd14b14b5427e349909ea2b71e9445d49c98b3e27228acc8111165455e2d8859b175d45562cc85af0b6629e28a9c02d0f3a0fa28a8c45708e92f7636086bf0c552dae0208108913b0f7c44e4b5397ba2dac1a88b52a1af0104086810b0572435a8a7c41908263c428a5d14b229a16cc2d28a72a29b452c53d85ad17b5452e2d785b50b5229c28a4cd110121296e52d9149174e16ac5d951498b4e16c45d44a5b94be29842d18a5aa28f178422d880aa28b192423b51438c7217ea8a0c1a30a0544fe02f8402a27b014c1fc513b82ea026289cc05307ed44de8428476a26b179c1395133809a0fda898d08907d144be016809490771f9c41d512d84561654129512b8d1e1b1a894c40d08223362893c625047a16126ccc4fb1b321a0c6ad5125803e42cc11b8304a247045c0e5814487530ea439551218026006c111511f835204e40ec511d851a09c288dc42900be229a6accd59200e0fc287cc02b0a8a43e288cc6930d99445e3749076a22b1b84395439d873a0f3a889c387211944460738140a21f443c5308a5d0b22296a887d10f0b56167c5d2510f975e16545d448258ec20c4c3658825079d443621d884708e9442e3248898a213117423a90f10151441e37787408fbb15143ee5105a1e236ea87dd0fb11311d161df8744a20704ec802510183ce08b41375099a13240527d5c0231f5537362588dcca1ff062480a50a19fca1ec42f38097000a42840b641599fca1ec42f3880f0132025c0ac800504e543f635e85d6a1e31f0442547e18c82179c2a285f91ece1f8444147ad8f5a212a7fccff907f13c2602680211e113d9e0f181f8906b115c01090f11ece20d287dc837108d20d602687a9106a0fe42cd8046a1f317e487acfbf012d) (ReplayFast.packedGroup 6 0x45b444d426f84de350a42ac1a724150156445882b1fca1f3c83f83df0bce3f3c40785fb00aa0a346c38fdd0c42002c278c4f107ed0156371853b0a9201541f4800107ee0fe42498e2523410156371848f10d220843d3886f10aa205442691a1094e0fe41fa800b00aa42b489a84bf0512426c83b8181109d09be05b826ea55b179c71e426f84de3592955c88b20e1340e21b924684df4aac02c8429080a15ac681911b04de3492955c1211a06358c69285430c9200cc406843b19cd44367f780330a9a21d48868ce69a0702dc68152a79be6376c724528b8a1a3dfa8b6ceed1fe53746753916d1ba1437e214887f21be1012238c4590a1a11c2681cd031ac944a627e80b3165541c62f5928a9a070484838882f1092340c88d91289a07358c2a1916707ce00140188d03225346146b34d038c9244a48b1849d1c1601642f38ff310f23fdc8568273050a330c0db8cf923b6022c68183311abe2afc696512988ea11646b050718c92382c01c8059212e1fc489490710852097c04892a72553100c09484050afa179c7e785fb0a6e1bdc954814f060a06ec6618285215a078400f80f304414aa6176832b06460a7c2ef8cc30cca13f427f8790a54f01648388429007244a43f884031b5e007c0f08fdd1acd4a6601c825b2531381e15581a31c0d4a9600e821a957f0b4455f520b82ee213a8edc403080a429c26491daa2c706ec896c29b198544a688d90708843063492380d3022206c40da8420a0e3425c7f98d6299a3425c2f38cd11f9d409e0b990709b0f18e42f0888b214a425c1468fd10bf6188430f82a90556478c9058d87225933463f887df1ece0a8c71e412187c6048481392a522c644a4668529d886e15ec94e52a5816e409c6a852a3853606ec05a4e1b8bce386a950c3cd0a1e076a94fc2c101dd4a7621b80b30e4d4a6e8a38842a51b09d48e147cd84ae1f3270dce1b2519409e206841b02424a6c669483b8c920a3441d91a50552478c8d8902722594a6e05b840d0242350a80ec57b0e4d0486090901d252e031a94cc2cf04354a5e2288f689c37386c71e5295834e135c27b5293a0fe1fda3fac3c702ee0cc415581610fe94a461e383311609204e409879aa51f034c0c58b6aa03b048405b8d509b870b440a7483b851a178431c83df08ca370c30f84d309aa221c446907f1fca1ff484785f91fba478c15485490a76079c41d82528243048480e528d8a9a17e280ec0c70836201e2288cdc8243407420580b700ca10142b591c1024209be4038d7703c6116c31f85eb051a09ba403cd6703c6423c70d8fdc824302dc6b280b71a4a192420580b708360194202856b080612f48e0858d0072097c04881371a262fdc5fd8d670bce116c146861f110e22344458fe50ffa21247ee911d05520aac8f184770016003c0f3839904a607340908806a5170a3430f52898322138a943c40d1e95336e66d840f083a334266dcf3f0822336a942c3cd0559468e8d191b6a4d700e413f501da03a02dc935841b0832337a941c85d10f140766a884191ac5382e02c803921651f2e3e5901d02fe382a80ec7cb1b91086610c901c9de30054778528185720af4111527f8342495c0ce482d836e20b293ec6c10d8601942044dd39cd606146e9527b892a12ca93cc02d24ef43ac23a4feb83c63faa93ac6c1081149ce2309132a4e3115c0268ff8a4df1164936c4d7101549ae7b6841d19b149a626b81a702bd499e15f82bb02d904ae095812516d549962068474a3ef10648fb52638542076a930c06b018d497e069818b00820b4408851b78a1a46da92ec44f1909496e89b8094a4b30b3410e525781a605ba837d06f08f1495635882daa4a71b0c0988304a4a30e340b18394a1fb1b0487e522782f2056a90dc125029d45ee168821c9ef704b47bd4feb80663faa261c6930985455634f9226904f1d84413409b82f2026a457c639115d4136186904c9d431d7490d4a5d8d1e45ea41ad15514b9105e20b88349d0b00cc7504e67804a399a033c0671d0922461588890a447163c91151bb806e46ea8dec0392379482e1cf920aa27b118c89e51ff874a47fa8d8c595236146ce34991b2a2330c3488c5117874a445a433c59510cd339e67383ea824f0c7409351138d5a444a65bc129196d36be3618dae9b5b1a8c6d6524f85660ad42f58272a49300b4924524d88ea42241f54d83805a0adc1588d83225d492e1e682aaa493025c3db87df24913dee09484c71ef53f2e7e5862aa38701048e1480d8c822032924c2b5056200ac0fd4d839b061eca2e9c3df0ba5491e0c69014a48b190c2fc524388ae10548cf524186561b6a882c64d2209376e0b98ddaa47f210c7e288451fca0a2c054d0e101511fbe17287eea47b03cc00f521788b2485a210d22f084148ee26992398f4e22cc3815237883a09444188d5ca13705cc84d4fe782e63f9a91ac45b0c6e11d2919c881012d3fae7f583eaa42f143423950d582d605bc06981a0906343544184e3787be38da8ccc6411135214e1b98f32898704648cc88530985413690b904d213d48c60698166a45f01a46e745658aca112c2b0522d8252053a915c6e50e05196e3dc865aa45313b48cd522781d22cf2912c6b3020a41b2911c22d0c2e20f2910c3170d91487e18b85b10d9d47ee1d291faa43b22e445286ca876b0ed414e521b8d1a)))) (q (q (ReplayFast.packedGroup 6 0x42cc93e8f830842392a1aec0492302454c01680970f6221148d48f91009239bc01680970f6621d41f585370f6e207c852809305020d72737c17d02ea39ba1aec64d1d523c0c8d383c706620d7412182c1043946a67c8849d2352492c6fa5171832a45c2925c5091d523e0c288819522e23e628c0c02d012e1ebc3d88f911d523e0c7e18845230a485c8fb91a91f2e3e2c21c85111f32364c0d181b7204e392a8a0d141009145e61f19178a28300b404b87b1108a3e447a6845723ed43ae14292ac84e30344138501f8822011a808c53707ca4a7c110479b88be49b2147c437198506b695587b6835307b400f413f835a06a427984e90c420a3c3cd83cb027e077a137c45f04dd1f961e381d7027e039c1b085f70df60ab443482290fca094a7fcc647249517a62f484d510153fbe2d589c098ef05d48084bf78d52159a26ec45b18ed0a4e2f080970f6e425c8a186e30f661f0c852817f09ba03ac0ea813f02720aac1568293051e2fda26ec0cb019213727f5d0eb22a138de18c830499cf190471b4ca181aa12ca64bc6270c52175a63bc5e10c3d31ce66f91c119a53116806834498830b3c08646d38a8e3faa25bc3050f9a1b4c2eb42d3843e0884169838509c612dc24b801e8093012494b8ff897fb069c5fe4495892a356c084433382ee40449348333019e402a5fec17703ad2afe14290ac911300745b547438f160f62112c3b30e85048603a8077026e090c8c04055a09e0b3c55f82248093015409080491ff1137626e883e900f42ec422442f834e135c27c42f38b061022024c04908a23a8a138c0d3037d012640383e300921b0417983030ce619f435e927d192e443413882630ace31048859271188a10bc2ed4271900e012493e8c9708a209c48858c7884e3009c4228849108e20ac852888b210245041f5869b0a7609c493e8bfc809301242288f83221a3b4a2e7d01f0d15012640392cf009211442e748098c92469a2e7c5cf0dff46147c245cf8c92009c2f38ce70a7615244228849108e429444590811f0a09c622d827080934b3c3248807004e1144024910b242e11d423c8f7f087614447a38c8722c63e1c0328cf50e62339c7c085370af2195c204863109920a643e692d306090126013884510560fac29b8d5d1092429483f84510c26192401f902517fa0194859804900ca192477e8f810dfe206c8d385791f0e0a1412184090cae330c80e86310bae04c4399888880932114013882b07d614dc8a0849d04ea4b140a68df1004e211441583eb22821a6c42390811fca192409e8fab194201e447788f3190a32240058049049a173c85688f5051220225fec649108a009c41583eb0a6e450424e92d525ae4b14324884520fe40942f3802710560fac29d91410d360f7c00492d5101e1b8c2478bfd18e631dc8054ca18c92211483f9025004e20ac1f5853b22821a6c6ae884721023f9409e8fab093e328464f8079001601247f752d797fa37aa96ac649108a41fc812802710560fac29d91410d36211c8408fe5027a3eac24f8bfd18e601e4005804918ee3fbe12690ad226a3fbc3728868a5a71b542eb4bfd88ae01345fe4cab878e32aa968c24304414b3e2288f82a16f3d347c88f990af242da966c33102ee2622804c4931c492cf6246900916794b2e39b86f4a5934b1c11052c5807e09d496252c7803a0442962c19305a2044400e822280af0fdc1fa805710bd493e0c487ba90bf14b442f8572a2eb13f4293510d8c924432880c2cf230109c62f0882b22823f9483f864907be0a3492790ad04e241c440785fb23c60aac880800b0dca0e6435c848f22ea21a409d879aa58721a443788669ff301540634bfd804e22643d688451086211c7fc8245105620cc84083e907d6467c8998fab0d3620f459e885110e52afe0ca82d107d20fac24e8537157e0444193917e80ab02dc5fe80b700a94b062a68cd0a55f0a1440d414982924aba02ac0551aa14afe01c825f00b202448538147209f419405a901d209d4af61c182209cc315342a18e60a5771cc428d8794a5730d5c82652b781ae007a238c47108ea115c7a452b585720af411042d984160c6c1c182d880ab02dc02a43c588ea115c7a641dd80663a72085c037028e034408540e5878a06b40ed80e503b94ace216809082cb0594818507784b60954182405580aa35927f7c28705121e6a137c5e724d90156090826f00aa3fba257c4af0d153fbe22b864924ca21144158fef1a4938b60c5816c80ab01546894d67852638b2674cfcf1fba14dc0f084f1843e0884168828081f7216c07d405587be048403590770b1a1924137845703e649944228849108620cc02a8285111642947f2907f0bce42b40f3880f0016361c278862083cf179c7e790ad0552478c00581e704a60fe43f1886d23412fee29b8fce97ef40cc3f1825280ab33a413790770b1a01ac09090e703e6068c22b864924ca212c3ec8843106621244228d6717ee2fec6c3850d00a94ac6092830482cb0aec12f8059253a052494e816502c64abe1678b6a99d3016483b80b504de07cc035812108ae1924932884520fe179c2fd86f70346212c3ec8843106621242c68bf717f62fe402a85090a2214346b48d610cae1cc43c681bb037233a4318483ba14a116c6c3850d1075390e42180011c85482e0a380d1026941de6b1864904de) (q (ReplayFast.packedGroup 6 0x3f0c3db90a501263da40708def01ca3bec1688195258e13c2072cdef1ed231f46408e951906206c19982851c72059487340e19d2a22147688039112e3db412f805900d63dac44e853b0a9214dc8a9802d012e1ed43eb87af1f861edc40f87f1214a425c63e8c8101260f8c1ef80df02fe426c24f8e39019e3bec0c880e10a4e3dcc16992a1003a3d7a070cfc3213638e40c88f6d22363cec22f8ed104be01ac309849d106631f464086570e3603344e789a7128614242fa808b01ca447c40588d709aa079c1438e4a819f206c40c87e4819b1c6c944407b8092024c063805700923a547b788851da2225c7b6825f00b2454c24e889d0a6e00b404b87b310ea1edc8528c7f1906024c7b4807b1bde4afc02a8f731ff20a1487381b901164404827407b9ed23a544428ed1112e3db412f889d0a7615248a9802d012e1ed43eb87af1f861edc852809302fe127c0668f7300f6195c6c9851b0d5e44a453381a324c5033624f853b0a9231f46408e951ff20f3414282ad21ce08a40d181b703ae38e409c831501c20cdc0ad407b9ed2139463e8c811ee6144c6c98863034606dc4108e3909b6409a02bc049005a033402b8649012e1edc44580cf0816103403d8e8700ca47042028eab0ad6116c838407b819e01240168057012e1ec442287b7212e1924066815d00f606b48d584771db615348ce41ad805a025c3db909702ba19243d88845236e106c23681ad211e361a0d6cedb0a9a3f3a03dc049019a015c067815d0c9200b404b87b1108a46dc20d87b703e601ec7c6845b1b0d01ee067840b0092033402b815d035a019493e8649005a025c3d8884508361edc3f8909700f646ac1ae407b8092033402b80cf02ba07cc324802d012e1ec442291b708361edc236807b1b0e3e1203dc511019e11b42848049019a015c0ae81ad0816019420184c903e6192401680970f6221148db841b0f6e01ec6c3927d00ca326c7cd8ce31bee437c0dd87350a0901ee067846d0092033402b815d035a102c03284050ad607cc324802d012e1ec442291b708361ecc43a87af1f861edc3f8888b214a425c2c683df02fe01ec6c183ed0a9214ec1e285e1228e0a4c35b861c878b019493e835d9936338c12f80392552024203dc07b0a1212741f28fd10bf217fc21e86f7204e138c1e28e4c835b07cc0168097081a106c3db858d18d631bc41d8f4e82bb192401680970f6221148db840d08161edc852909723823d240ae8ecb0a9a17fc8ce86f708ee14242888f510cae1cc46a3415d8b1a103420d840b18e60164324802d012e1ec442291b723823d246368c710f661f0c3db87f1212e097c01c92bf012237a409b817f1f9e0f9480880eb03c2032489a90ad1c5e0cbc142882c819f012402b8649005a025c3d88845230a3fac0668093019e3a1c1ae8eaa819f012402b8649005a49dc8689153012e1ec4422847908b2227429d8549230a3fac88687af1f861edc85280cd0a22033c0d68ed51d96390476e40cf8dee142424e843919323e347c28f4f193a138c03d8171078a39346ed815d02be033c372900a878b06dc0c88cc3255e3c120d6c049019a024c1ae8049019a015c0d6802d012e1ec4422864908f214447f587b310ea11c46388c6d1bd23d4402a8f46835b00b404b87b1108a192423c851124ee3fac3d78fc301260d742388f511e8e364c0d181b71bb638ba02bc057081603348bc91c11f2e18fc22d83e313320164202856b009200b40d6809680f7068c0e6807b1985015e75480cd00ae012401680970f62211490b91850f6e1fc40498ed91f2e3e2c1e286350c9e3e64398846f08aa421a237c43b08ae38f47a682850af218c222ac6350f62211490b8f8b0f5e20cc284846f0a0218ac25e856b0af20fd47a643c5a30a3e5c1e2835da236031a02bc0cd009200b404b91530f6621d41f5869b00ad0156020802d07d614dc0498d93037206ec3e684f10036015202bc0970f6221148c287af106616347548f97242e3e2c1ae80571f050d7604b87b1108a485c7c5858d1fd611e42888f990cae42da02bcf9703e618d43278f99216e1cc428d845723da015a066c049005a024c1f1835d0c92025c3db87b30f62425c852888b0f8621d44229167019a102c20d840d19be32447538f4b191a01648db84051f1215ac22a8e4902ea359c7c986fb25823b5a37dcc8f1926102c37d8f011be5359e324802d012e1ec442291b70f6e222c84b87af07be116c2f091ab1fa2451c26e861d0a22152429d84d909b6359a780c0591ba3458c8ed46fb8816323c37d83e51f9d11562b58649036e330c14284dd1ff23e4c7ca8d9308a91bee06f803900b2100c26284c9080a055406480dd01d648bc0d481370b0a02448b1842184b63eea066c02d012e1ecc43a91670f6221143da87d70f5e3f0c3db90a50c92443444e8feb24ee454c8c284790a9214ec21c845921a212746e88ed70c9211e437b85090c9232447538f4b1be63e4c6498c8d191e3e247c085110082138c7ca842102e206546c98e491e02068c8d383c710361bec0ae815f0452075c1d080cd019e392e18a8a9c9ba31164016916701be37447c98f891f0214447ca8d93034606dc953435d9c960d74024802d012e1ecc43a914107d538160c68e04a2833e442a38ed89c9710647c8435d809246048a0915306ba12746fa80650082) (ReplayFast.packedGroup 6 0x9d410d822305ee0bac134855718fb11442268c5b88d603140048c5a98e73f049564c718c9a09443d641c398e2072c0e1899698e324140e388d298df0aec15c8a1d013e4082161c28b220900be01782c298db00d45e04c53908646aa33fc67f18a531ae0d1925697fb0aec15f81a3034a05bc6114bc1857a0afc71d418f831e499a573c2bd057e00dc71d454b80b2152a4cfc99f06a2262255fc19124cd26660a881088fe701948c584051b5e15f43f948d782ea385a006c00d228d227e0c181751c312226069833d1c591cd638787970f261b5439a8304910b034c0ce486382ea38a225fc4d5097d21660db8502909b1044784483d836e05a241dc1b724ad20e60698e2c9043034c850454b807642ca29ec54b0a7a48e240fc51108ed1e9e2a287a6903304a426742c3858607ea3f2c7c919e600bc69047c9805600a46ea40e59dda03920eec5471f39059684481dc82bb057420c81648f4f2b9c511859f15d51e6e0bc8e1c8eef0e5492881988e37377c0be8dc881930324913470d932e26ec3a789bc8df71bec80c834e8df7252c0b6894f0f560d5c4b0467f881a31b20afc83517662eb42cf8a5e82b7056c0af800f087a09ca338ce6f1c3e060c70741df843a3bc40ef461d86ce05ba2fec05f084e100a076c2c101d917d65e0875d177d17ce42287b121a5170601b810b02220afc182446d8a16421a09cc02d012e1ecc43a83eb0f6221143d788331f8a454c09c846d22ad03862f580e08af72e743b28b768a2705d472944db8852100a236c46d09b513c633f84b289d30cac0a744dba27a45f48618dbb045a20f442c922888e30ecc317446f83164052070c02d01c111b66dd8617227911560b680db0d15018602092b5003601843e44439857238da207d22f086d02568248094878b1b54829436f80c640721b0c17d06bf0cc489a800f02b50d7620c840d0836335219bc4111ea90cce26e888b109248d2169ccdd052f10447a34121824217fa149c6830e3d0a1e354871e84df3fb4264840883d315342a18ed683cf4a6c91a41a785a2069a0efc36f02d9005e00e8017022106b60c28e00834f22248e14165a50e05767b6840f1e7504fe35e86bf0f2904e622e9276824300b487a40efa45e0c12075c5e10c6e17ea072c5e10c6e17e2070c469052e033e44f80968153025c3db87af0fe23f1405440cd8dce3892065d13108e9026e3d583b90f2501ee198817d02c23a62039c175034e4a8202bc6b70d72187202ac2d1251d0126069903124be06a419e835e8013012404980c700aa102c024802d00ae3a547b780970f6e1fc484b805900123dc42f08639211e3f447f88ed11eda00e412f809b012237bc09b807a8013012401680571ede025c3db800925823b42004c05900aa102c024802d00ae3a547b780970f6a1f5c3d988750f861edc3f887af18fe320c01c80cf0c86191c7b68f732382097c048813701960fb424e80091bde4afc7b580731df6060c1e38bfd03ae38e40d192471ed101ce79d83df24be09bc71c4009809200b402b8e951ede025c3d9887507da127409b80550816190c7b691c11e76191c7b987b50fae1edc3f890970f5e0f7c0bf849f09423da40398efb00120f1c0ef81d70346364c7b584e9218901ce7b486471ee618d47e18c7d19020d1c0398f6b2136117c71c80cd0a12077c15285e70bfa202c26a923903d242b2065c0590072102c12f809123823cec31a8c7f19060f7c29b85f30bbe176436a857b01c237bc95f8f6b0f36032c7b440e187ca04dc74a802d0126037c0bf80eb029e003c0928abf21cd033e024802d00ae3dbc04b87b7212e3f3c01c80590816012401680571ede025c3d78c7f1906024c1ef85370a863db48e0825f1e76024409b807b1bde4afc43f8f6b1ed213c42f381eb0f36032e6818e3880f73dbc29d83e50a9214dc01680970f661f0c3db87f1212e31f4640809302fe03ac077800f01960324160821d05020d1c81290ad1f920a24372867080ab012401680571d2a3dbc04b87b321021edc3f8889d110a454c29b8ed1093a01547b8807b19b2033c6f780e11df60b4482f812081c33dbc7b88639005a3a5465a8096819f025c3d990810f6e1fc482f8faa80f7015c02a8f7100923dbc4428ed1113a225c7b69153005a025c3db87f1212e097c04d807b1bdd026e01c8f6f0c72024c674407b9d2a00b404b87b7214a425c2f0914300f601ac31c853b0a921ed43eb881f11161ebc63e8c8107be05fc24f809b1ed611942f4880b10d248e409f87e51035026e74a817f1ed23dcc37b849d18fa3204049851b019e138c77d81911c7248e426d86e5013501ee1468ff880ab012402b8e951ede2274049807b0c6a191c2f985f7018e015c7b980491ede454c24e88851da2227429d85490a6e225c7b6802d012e1edc40f87af18fa320404983df2236097c79d80551ed6117c3cd8f69101638e426a84d30f4e213445084a70d8e05fc070871b032203344d589d30b821ddc31540e19df60f1c386836080ab012402b8f6f110a3b4444e8537112e3db401680970f6621d43d788331f863da4398911b1e76097c02c8c7f190601246c9851b00aa14040d181b9036e37bc25e904f1c72376c1fa86d5107101ee0248093018e015c0248f6f110a3b4401c88971eda097c03d8f6b22a6127444e853b0a9214dc01680970f5e))) (q (q (ReplayFast.packedGroup 6 0x164c2d685a914f129be537859d0b4229ca537ca6f0b6a2f622ccca710b322f5c2d78bd88b3316742cc8bda94e32ea45d28597174d16962d285a917c108fe4e58595128908e611c823e936729c47db8bdb18f62f6211fc23f046526c61ae8cce92630c741d683d4925b0eb46a044ed925a13b44d884f5137913b627784ed136524b6497892d09d624c265ac61710bd32c610c92548467040491e422f846608ba64ec327232602248e84c9b8dd222fc14683a8853f189c14f4c998c4a330a64ac0271eee434a648c45d247e4512647c1ab18291c161058704845f08bc00f41fd8d1e168c36441af835e38247238d7e83ef07f400281f6991b15342a28f2c99032a043a88a8498eb31d473e4c7d8a6207c25a8cb5106922e2a50bc3e31cc231d475c450f8a1e3dfa4fbca1313ee186450b44b38d0a19dc2594c7b8b3629ca538cc7b18fa29c42c88a7698fb16ac2cf8bd698f716c42cb85a314dd31d663a8e630a8e39fa63ac5430a8a3972267cdaf003e100409984ce98df01ac0a84c6785f60bb41314c65804e48da45ad25708de22d2629d14718a5039607291aa98c30a6c05a4497892e05b2384c5ab03ea2e62382c31b242919a638286690e11317e1988e1295b31d645ea4ad38d26418484f49e793ce2b4c4f484f515c9279e56c89e709d627ca56cc4ed09de2b6262dd21721e23f82626cfe121e246da012c02504923f7a625c03b0846017c0484c498492094476b4c4782fe377a600c75518010dbe12b836e86bb0d7466d48278732209a457c469115d14d62aa8534987f02e400445c7864a171a61ec0d32131240e34f89028f9300b43e44c3b80b6482a61cc6a524f530c618b8ea0985f04b481b47d1a56a1f422bdc57b174130b606990990d11137631b84dc9857017c86f4139881a04e2613c02d081a3faa611c42300be097c2ac8715184338d48da45198a3247720b2c41902ca47da29ac1ed0afe14d204ec63b0139307e7e5829c983b17848a14c178c964a1260ac4692169304e20e8cb08b7718942dd4c0988ba20340009108980f4af410f4c05a2d6348233dc6a9208e159a278c4f10cf641da601c1e9228130063a4875317152ff63a8875915692fe60bf904b21392fc6319862d0e62199a054c28b01512fbe0db850497db18fc22d84768a6708e429985868b8f1e1c2e386d897d316c484f4b998ec24ae249bc3232459240e18580e7059520fe35c852d25851a2625a80d3029213c433d80391a221a240a38dcf06091a2625a80d3201a015448144f18ce613c233dc6890cf612ca41bc837107e2e243ac8bd2907f1d5c3b78b98906f1dac3b48751171920267c3850b1ed11efe3b8862a8d5f1abc6f68d928da73ac46b6817f1bf51a1e01c9001012119fe24c812d01b917b687d92428a970ecc1d686f482b31ec404b800702b114662b590708923461431f884524ee3f941f4c0051fb90af636d85d6831f092c36940ad8056193493b409d9fba0a3487982a8802311ac008818f057a002404e8c650a96031a04ec18f08d60af4004809d015a152c7058c3c813b004423580c7013a477c3d888450c92063c23582bd0012152c1f485e721f2318488d8c4d0cfe45421f4c09d031e11ac15e80090a9630bc32491df0f6221148db8c5f07d2016405a81b7184605d43cc8c6687d302748ef87b70fe243aa17bc46b01850bd605180c2857b11ac00880c2855f439c061418f889e321a08dc64d1ffd02b60088ef6813b00445fc407f84ee155c28c4035881a4432008c09d18da113400880b700fe30ac6178c311802115c74b8fc5006a210c61c864924c901fe22980ac806b00d415e82b904f2086c03f90b2815b113404e8011016e31b401a82f505d6046c05683d5031e115c1578c651892301c32483c705162ff4871418f85ee0bd414e82bb1812312c1459291184e063c63a42af857a0ae422b82af182630143249265108a212483f90a51f9e202429b92d0855f115c74b8fc5108649943248c94823730f461f8c47180603ee2068053126d02b601a86870cf60af415c82750446086c12f855e8023114c04e8c6d089a00446178c65189a179c22b80ad016e301a056c1e305162ff402980ac8023078c23582af07be00cc0048bed18722fa463d8c1300a6103474b828b0f7a1efc7e28fe51056004441b88431c7a0fa41f5849122fa485c2f785ed0d3620fc08d80fa97db19248868e1b081a0a2c6044beb8516386a49bc649051644220b3c41b22190276226846b05ea0bac15d80c5182e027c933809d17d62fb45f8800904f60f546418bee813b11ac2268167018a305c04f9267183e0bac17b826305ea092463e827b07aa02746108c1d078e31ba04ec46b089a059c0628c17013e02749338c1f0492332417582f704c60bd415e82bf07aa24dc60a801f00ca02c449a893918960a943d64c15985a0bac17c82b9057e05cc4cc8c14926f0aec15c833118de24dc1aa8a30983f0bd417582bb185630f460f800904f60f546418c3a982f11ac062845305d60bdc0b38263089a11ac15e82f9057e00246178c65187a2fc43248249004a1eb46268065003e00f40a58c17027a23820b3c44d08d60bdc17582bd057200fc64090b3018a02bc0b38223043609a42ab845118b5059e17a82eb07aa0aec15f8279013e00240b38c2f1892308c641c3c72599320601f82b9057a) (ReplayFast.packedGroup 6 0x16345d78211139214bc2ce45c78f060f621cbc31d072e1ab42e387810db5171e1cb85c720ae040418e9215030a066c0cb80dd02ee340c1d88ce9175e0f643c185d102a2022c03e80890ca206a46618cb10186177c4e591c88ba30c7490a8151011601f404485051f1208642ef45c78f0a0f621cbc5d1175e066c2e383971f7243746dd828307b218243c6465189ca206427645d1863a171c35391f105ba08144da4397863a171c86081850336065c0bb8d0307620e5c6748baf126248943a183d90e8e1e242e8865112d224a44bc897512de25cc34d887b126a488445088bf2412445427284f50c2618544b589711ab6206434283fd0bbe1612328c31d244a0e5c86085d10ca2271c4d789c1138636c44d286c68ca30c741cb90c10ba21a5432889cd13a2223c43d8942911f488445088bf051a4452328c31d072e43042e8865110f60a8c4a3487b8416022463346518bee18646d888c3118a2294447865108d60a8c89589450112031a2e8c99113ae25dc4e289cf13a61ba430c872b1186229489545c78b8e48940bb81850336065c5d78ce912a61a6c4a48d0307620e5c18e89270ba2257c43d89570e862574151893312b702240a8487b92c2258c3a484ef10f517468f881f3063a1a9c16e922512c2254c4b189490d2e29bc49982010466020413485c30ba2256c4ae8615045a17dc42f4a6f854625743c383d88b8f06140cd819702ee33a45d7893114de1a9c8f889590422171c4a4893305462572537d225063a256492a821113d325844a98963129a25244af89330d2e1d2464d88a1244126d66cb8150934b1a4434b89d2917b22fc8ff487b92c2258c4af92090d8f22f43634835862e08a4129419b88a2066a414c06b018909f63af874d13a9066e0bb8185033643747da893101ba09f418e9225089a022c03e8cb119be338c102895912a2254c1f2882884fb114c4a68dbb04f920a671483311dcd166626882da8a97269441444d189a216b47a144d1938616d449f419b81fa066a0c2c31d24260612172c58d0b0e164a16dca6f134506be4dc89b50b5624f20c2c9311a060ec418e818482ef340c1d88931063a05c40bb8185a462053a0bec5a50b3105de18e8baf19d206141ec878b02fa1e2468183b1035e0b6c86084531e06462453980890bbe296c75c81771cb10b6e06e845108a60b6a0d7cbaf19d206141ec878b02fa03743c48d03076217c40d7845105b70c742268d6705b630fc22380c5011201f46588d7e85b70c748e782db0cee07c42238c3f046601f406241af975e33a40c283d90f1605f422881af063a43040c283d90f161e24102820b1a8e2f64119814e835f17c413e417d8cb618bc227817c830b05c468183b119d22ebc498922507b2437491881af0cb6138c38b87830c5e05f6140818509a205f41728d09030638420bec17702fa0b9468e44d185ca388473881751a610b9631c828d151506160c28f02835f24c468183b102e2437491880f307b233a45d79225063a13442718835089a359c2a58fb500be32c411981af08a637220d7ccc302e2138c2f882e50a9a361c10285051a3621ec43e81af13d121f69458ea2905f071c0ab8e0885cb330c0b884e305ca14140d789ea85cb0784160820523e2361c3c680330c6a07ec3ef82e5105e21f42fc85e11b9e446c53b91671ed1373e72a8eb502ee3c326e4cf031d6605dc7294d879cbe385c0bb8ec48a97134468190dd175e361c07983b105fe489415c85050a9601f440c823319c6126c16b81ed0d1536ee1028d9780fa08ca6c3c83502e2489426884e31262340c1d890dd2462114c2268d671b0700240624d679dce39e40bb8e28906b0c7405e815089a311440b8831d242a114c35689311a060ec486e80f319d22ebc39286831ace02241058835088e14142684d67975e33a468183b121ba24c40b8923107b21e043c1831d242a1ab422987250d0603cc6b38835088e14146bf821900fa13460628cc3001213444f38f2a9aff351c40e808b016a03126b3c3d90f061e0418e89311a060ec40b890dd246243045398d4794b6177c53b4d1b9cd63bfc6cb8f031df614346484d0782ae3912681c31d07a933a618e83af07a9338e18e91cf05b608cc33b81f099bf0c74119801f239e00e40a54cdb876206fa11dc3af047610e206ec31d01e60372404c8091efd33563a989d685e701a41794ccf8ebe273a5edc75d17b5324e11c8bae8f3743f4649471b830605f4701467183d6087a0c2c671030905ee0bd8ccf0f361c6a667c17b1a5d3326079814e98f71e1c4494be189ea466a5efc3e51e692f6e4e98769137510062008bd694ef3c2c53b8eb0974b38347368331129926c61ae89b11e26105478e4a7782ee394241ac44d02da196a2cec62f0b09057e5d2815f106a16742da8a769397272c91785849397160c5d7862e9393272c4e489410b2e250a4e4c5b11391272e4a289cd0b36272a53cc3b114f126964d2859d0b6a25024d2c93b0b3e26925ecc08302a12f5e24d86f50d152ebe35f83b308712ea63a9875f17bd2e9e1d786c1047a10e25d2c15f106a2f842d08a7a94f305b40de4829935225142d089ca8b4b20a42d28baf0b462eb2539c08b1f71061668381771a3505ee0c28cfb02f634120c2c1850e3529c63a48a6c94df24ec2d589a88b27164c88740dd85ba19e406e459394de)) (q (ReplayFast.packedGroup 6 0x480c0434157863a05dc16a904102ad0e9650d84d113b1055e34b858501060ddc1b1834702ae2a8c57b874b074a458430c861507fd055e3ae8157117222cc4528811117e30c45148a1b0dc207bc06e89d885ab18d419c858501060ddc1b1837b144e2bd45678aa5062e16c4348856715f21d4416a88a10d91159e0bb831d2081158640880dd20b6279216ac811117e020c1bd8347074a1ba406e911723fe1cac0aa84e519b627dc5098ba70c2a28420f7d11723fe05542728cda82ef0c740bb814e82af1a5c0ab417785aa020c168877d07a20ce404086b1063a146c0a8844f02ee19f4224856682ef020c16880f302020204358831d03de05dc2b042d5863a463416a831d12b50b56041878b07a2161416a85dd02be3e022c2c5850f123d022c2c08321ba0b4407981050202020435886bd06ee0de41b1837b068e0c742718fb91e821d1c1e8877903de20e42898d5f1da647bc4a98961129a258c3cc8697074a4582289c453089a159a0cbc1971a7112961d9874084770ebc11d91248803031422380be872f254c4ab896112aa25344b186e11f7a13ac1cb43f187661de41ed435d8f96357a040c33901010b9601c82e4829726c41ae8cc6810b0ec41d985068103020c1b1837906ee020420083f121ba052c0798085094a29e49188a9f12b2341c4f544a5817600220a5c3f10802020c86e82d1029602040428377063a129461f895b1a4e32bc1248a22894b100404190dd01e6052c040837706f20d8c53c9231094a34546778d05034a27aa252c44701890fc653990dd02020fc40408f1e880329cc86e810107e2020c1688081010a3c7c7c1854d1da50e5e1d2839682af021c7de86e1154d052e18e814f080229cc040808501060ddc1bc836306f60c7408083f112b6052c0ab83f1094a20e41ee44a592a225644a9859917bd0f762898eb282af024c2c685db0bbe2e9c83c8f250a96198c1ed8eb3076227a40ba92311ca5052e539810107e2020c16880df08020204042837706f20d8c1bd831d094a052c1ee85850bbe41e4245866307b60ec4918819702ae153446b8e5e82af2a7c5758adb175227ac0ab8e5687bb020c0498363107240fa0a5c31d01060d8c1bc8377010a29cc20082d102020fc406f84a501020f742c9814b07b60ec49188197112e150c57585b51445052e04183d10295161604983630a9620e40cb454b8012030a252c95f12a225644a989330b321a3c1f283170d9a228c82c84a48a5f44ac6a58516894722a4451886b20b2154c33784a289a31b9406e9159010d10067dc86a714e6020c18e91f30db6053c1e8878701120b542ec43ff951a2e9c57643dd8d8232943d38c4285ab1b040a5c2390871023e4f9874913e102060a58fb5063a020428d814f020203cc82d90cf04ca016404780b484cb110c22880c2811f0ebc89240818106052c19c844301023ed418e814f0a4e1df43c583d10f1205dc36090fd011e17520bbc08305aa03cc080836306f60c7415c81ef185620645eb4081863a3324221831d0106052c04086c3126e04041b190311f6a05dc66d88190a4e017c1e8912507b905de28d84fd07b60ebc1ee4081863a020c0a580810d7a0c0c17f86c102ee053c168826513661e6a040c14b01020ecc18e877d07b50206041831d07fe02021eec45107b90ffe16a814e8103020c1bd814b06723ed41bb8363063a0ae45eb808105be04040f783b107a2141c221852683df0ae421c8d1103de007a117c22f04c902063408685007202043e842e584aa19c20a5c08306f20dec19c84e2810b113c22982e5063a020c1bd836306f20ddc0428611107205b40b583b1087219cc16f814b1de10e5e460872c85cb0ffc041837b06ee02145d7839705720c741bc8fb508021414308808900fa022c22283dd075e2e9c21c83db080a1b0c33e86bd0cba13b41728ca887ff0ae418e808306f60ddc0428baf1f6a0e5c200861107fe31ec81f80890116164c5d3844507b910061d892530a0206fa1ffc611063a197432f83db07620ebc1eec0c300fa02d21cbc08306f60ddc308878b091614a219cc31d020a053a0cbc8631cf102160cb82fb01060dec1bb8611063a0f6c33082db010a19c4093831d029e0c74041837b06ee184417d83db0cc20b6c0428379089e114c0cb808b06060ae4688865d0f0e41e41b180f3047220e48928593207e27a216dc453018d066e7578d6b02ea393a0cbc08306f60ddc30882fb0295061620d9278829702240a541778f160f6a0a5c083063a0f6c0a5865d20a9020e18e808305f60f5206ec3a30671021e1a9922a81070e5c2c691f3072e16340c2819b032e03740bb8d0305fe33a45d78931244a0c742ce80870802020c658823f05b60f742c8862e87bb0c742c283dd0cee08cc16e4083863a48944988baf1a060bfc0bb818501ba066c0cb83970b3a021c200858d19d2134411f82db01060ffc317858889a30c749128931175e340c17f8177030a03740cd8197072e1674043840121822f644a844018b1a0ae420584d10a961ac46588da10a5e1002043c58d063a099443b8081810e02047be45918116171a11fc591047e270a2c8c5d1127e16444a045d18b3e16ac4df40838106171e24480c68b3b0e5c18e921520ae16742c6820110ee0204119459d99d205dc0c2819b032e0e5c18e92150b8e16745398a5a8b3b) (ReplayFast.packedGroup 6 0xec45b38b29141a0acc11480870f8e22842e3912283eb2d340fa8bbb0b561c245de85fb209a1d1c3b6876b17462edc18782a117622ca43128ac70c0e122c33245fb8e122ef41a48b67158e214c2bac2a11651154618c837707a911861508b6710a62ca2187c30f0a5a08ac0fa869d058e1ffc401886d10d6219c2ba8551054217842308cf7250617ea2d0c22b0b42094a395d1690131199e7f684088b93403c05a437d81420df21ebce271c5e103471c437d86fa120c3be82ae86fb0df424180a101850df639586270c460ecc3bd83db06420bc47eb872d06fa0d941eb80af0f061d0427f882d0812120c05086090cce031c2a5926b01221e2c2e4842b0f0a007408487888f170c8431a8091081617242158785003a042478c8d371bc2465c788417386ba09ec61f8de31cf205cc71447899b8e34da3c2c65104fd1e0e39b81bf02da005400e848301421824063866704fe33ac048472b8ef61caa3bec77b0c4e1caa396c77b07b11cae24186090cc91ca634980e320c244621ebc31906ee0f5a11ec62b047a18ba383c533003d1b9e329862a8db73cbc6468ec88d9b0f1c0c191ea81530a2c05485e7000a00047f4466f86a2252a336c66f0cd91b2613b86108d8f0784968438f97962f343b08b8686771a2c19d838e8d6344dc8ef46a78c461e4233ec097210a45120bcc17f02f23822339cd57182519c65e98bd50ec22e3232ec7190cba1842074c0e9059119be3378ab70e922ad2337c7550e9e2bd2336caf915721d8457b465186320c841104619861a2b4a079c64901e5040e08182a88c2b1ab416e45dd85f60bb413445478a8e3d9a2e8c6b5048a40cc45085c784a21b3a2dac39b104916ce20c8ce68b5f3f4443c88831f8a35e47f18001012d167627c82850e5218ba089c4150225164623584530011162611882628b0b02cc05f44ab81aa12aa2b3c4c5081112ae020819505a212ac08845658aca27543ad89b88acb1d543b689bc80d301a42c184048ac3106444b4531a30a217c92145138c92309a006c2950c9221e44419097001a21743fe8849115e0aac3ad91aa87d30fa404b44f38e221a2a1d2c5210a5209ae32a826a86b70d6c07483a489cb1dc488344d1838a0e72260c3250db1129e1688041259112361dd92b0890b1a641ab82c688731a9492043ff920640e488843ef870e41121f6c327193a02248c981f3060241342c6826887a31a9c8fa416382c60cfa18fcc9d232607fc106812285bf1a9c18f82de826704cc8b243a790d6200a0a1c119091a039c260903b02850e9634b82c9100a1e9442888bb094e19b4381439f8822467a1cbc021215d0ce61e6901a862f120c11340578042015c04b42d5a1a63efc7e8423b8d1a20d43a487e9115a4882055c29508d2475a02bc881203d003622d85e110f2217402b88830ffa3f1414a88af1fc602ac15591e3073e003427991f90dce452a113c01118fd07be1e68a1c82ef1edc84b8fce824f0a2c7e792930551040e3fb8fe51c7904067e78eed233103ce22e923f08e903761458c731d2d021e1d38117206501f603e8fb881070fbc25a407d81060c746e1807c810302044a289a90b662732040c081127616bc4a140818b6a16c44d3407d80fa020418e902b01e6040400f8531024e03740418103010e1614358895b011615942c6817720f245c41e8874706ee0de41b1837b068e20e40f784390d8630d45ff8c2902ea0e5a0f7c37706f20d8c1bd823713d247bc6af4177810e1614041837b0f1a324c2ee40dd81021ac418e807d02ee40ac06e851282ef0c746e180828207020c18e8dc30205055e016879d07d905460a889b917b626da0a8c15113a61d8c4e641518ed2333a081c31d010240ac079810107b601f417d8c7d003d021e18e895b010d03762988232810f05dc19c858501060ddc1bc836306f60c74043808f1266257c1ed83b313d216d45398950811f0ebc1ed408782ee0ce42c2808306ee0d8c1bd8347063a055c0438af1144e2bd45678aa50d220f6c83c83b115f227c437480dd102a22941ff8a731589021e0ab81770b0a020c1bb831d05aa021c577808f15ae1b0c49b8151020203cc11d807d0916040c8ba80b4811f16140418377063a05dc1b18aa30dca41e41a3905b15ee27bc06e881510ae2f82043c2d502ae020c1bb8363063a021c5508a1b011e41e4553408f862e020c34b83470e921b8490e8fbc810f0b5434b815701060ddc1b18347063a1b940438a2520f228a43a483a51f7a22cc40888bf03dd021e37282b30d6a1a5c0bb808101060ddc1a3831d062e023c1d180dd102a205c45288bb010e1c1c3a485f107fe12145d78d99044e1f1408e8ad509a22aea242c1770102020c1bb831d15e62b1c2428529029e112416891cc87ff0c5c2da86cc811f05dc041837706f60d1c18e856720b61b9404789f31f7a45641ff44d1890a14a40a782d1089218048e643ff8dca1a5c3a48fbd117222cc45288bf244247fc0f785b509ca27b44f184850a4d0b5619c858501060ddc1b18a1f159a2a6c18b86e507fe2b443a482d487ff0ce4041836306ee2a6c1598585159a1ad40bb8347063a2ebc6cc905b044e2b244f283a301ba047440942d58672020c1b1837715361b942c28acd0d1a05dc1a3831d010e1584459415786721614041837706c60b540ab8a1f159a2a6c618868d0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x98412c82a920a60a1415744ad8d821af42ed433b8c5e02cc28240fba17e03ea082c42b0076097c0488559236a03fc43f80f5096212b40a3810503d607b410e858b050217642ed86650d7a1e1c3bf833b06091c16398852081f71c1407d85131ced1c96008846b20a6439a03ec30100fa46f230ec61d02d11c2613b8d848e0b3aa42278ea281f703ec68947018c7e1c0216cc45d05b11c0614a910881f71144229844d01f51bee0058fe2882f193422b91d91d2d03ee20b8e891cf2362407d8eb285b322c487882d883ef151412581f6882f02dc20b8cb88dc70ecc3ba9106878b364c1e292ba897f115c20a83e1113217b492680cb0f5a211442188470a5a152443390bb106642044378873091e44cc242886910b6046425f4531a0a6172220bc4170c9214c475444179d0e1b8c20b8d128dc710540108fea882f114420b46d3a21617b4422884320fe3f9441985e7204a3f3c85d91a122661b3e37186950a5a4022298c44f082f3be47438417089a115c2358eb31cf20024885923f1b11105e2258e870be2114c02684151cf234548b98417192a044c29845f38042009c68645318be61ebc79e91530d3620cc122853083ef17fc0fb835705591b2e3af8a6286230c4454e41c5846a16fc6d041c3838607340e481c511a91abe8ee85770fe51a9e6b28c9119d9009620a802482bf296c6d0815e80bb0174120469f8d4e1e5a348c42323151a3e56e8adb0b2a2882346c3570a2919a632184cc8c0745447218fea8bf7192493b400d8bc200342fc45e988ae44e48b745d18e06456c90c45c7801236e22ddcf830c923da2118c2310c5916263698fad1ad916161788e6881cf039c17c457599c215a6754813d1be9157e77d90871a5914be18587288a2b1a6418f915b0e01136e77d841909b513861c083d889b73bec2068ef289a302248e9439d839a0e72251c46b0a951236190904085f31a4c17c430d85e20c0413442f9861a460c907426f85f209ba14fc3bd053d003e0ba800e890b009c8c840e98d3e03a2238c32324350dbe14c836e856f1a8415b4463868e1bea031c0af25390186031806084df0bc4137446188ae33921f8c51b0d5d0fb623285e8879f05b41ae43a785f60e9a1e1c37107710ebe35086ef0e3d0eb61d78470874f0bbc1ed4399875e3404047436b877e1cfa1acc3291fb50d2e19283f0863f0c24242431588c602a2181c321011d0bfe767917285cf353442742e38d820bfc18186bf1fb10b6631f9264814f1aa42af400f801e002c7e18fc5014d084e1028213003d0b2e9458f6885930bc483942bf80be136a117c99f06920d5c4c840db81b63f4a0d2c10d19420422053c1a5014d036e15f80db2371061e11781870306060467d42c1847a368431542b78f021302136c26d056e2b943a88ae0856f1d5c3b48af684db2bbc579875315bd094e17d85871f9502ae31c80ab052a00047fe422f9ba63452108c6f10e4907d694c801d0291061e0c38c471a5d061e6e98d0a80b7016c95b41859c7e025a0a2c323075e123418281290a0d041e1168cb4820719a48ad82c6813f0b1c1d38fb2810f037c165406d8bce040a011cb8303ea2d340118ac700da0d1c0438bbd06b20d344d68b6701fa423416c867514ca0a848358b28810f444c1bb89ad14ca0d2c230406d958e07d45a68023063a2eec08388ad208622ac43288a30fa622a43f38b8317461db4189806d0d5a444c1bb8385135a299478392252182485416e81d30f2a2e6c5d581f301be0f3c31a86910b5614bc251818705c614541298459030901b65638bbb03ea2d3408388a310c22e0c5d1876d177a1e443468f0706d648ac5b34023958e08bc1088a6517462e0c48881d5177607d45a6810711561e8c45487e70eda0f0c04382a716522edc0118117141a01b45b3834d013e2ef2036c853062a2ef41ac89ac80470c4c46581450282008c2e8806d056a0acc15b879f0fe209b204fc607068e0c4c1e180871652214c5b382b3069626b404f828303e608545d585ab058217440a242c185ce045c1298a0d00d61612117cba3170624440ea8bbb03ea2d3408388ad20861db418983cf07360e645948b67158e0dac42987911e0d08460fa8b4d0422082c563421183ea2d3418d8ba3170624440ea8bbb020e22b482188ab0f461db41898211068e48543c88eac84230f3c170839b028a2ca40358588820f2e0c5d1876d06262a3c5cd86cb0d9e1a3c2c68bab058229948fe831b042203e4083822e85830c4c365868f17561b3c90f859f176e2ec42dd857483eb2eec5d18b830eda483c5dd8b8317460eb4488831f0d261db418988a3115a200482182c70592037c1f689ad09a2283409281f30582464c53282a703ea2edc5d58ac70c060286050827e87db2eec1898693063e228c40082c901be0b1c0f983ad12220b043b683ed14ca0a9c0fa8bb717562b1c301809f04fd0eb618f86930eda0c4c90781d5114622b4400904305920e741e780e3141a0e644d68b67062a2b1a18fc76d068e0d541ab8349158e26b45de8b6710a61bc4594920f1146200415082a514ca2edc04f8607050607cc8d980df063e24444818b9b09c215a21bbc3850e090c561b88162861f082c8e2408785422b1c5c1837707b22b1c1508b8306ee0c641518bb70e862e8c3a383d505fa021c03e8910810f1ad418a83ad075e) (q (ReplayFast.packedGroup 6 0x122080c5e700a6192422b83e10826466408090ef02260b0c4228849108614b42a08595000a000435c907f1fca429441982ad226a409415a83f7079a1bb42499238870f014c03d8649184e115c19884131f021124791411380a6115c30140ed81da044c224805307e603ec0bf8df081db014c74d845700a601ec198840b022600941c38559236a127412f844901321ec442291450f661f0c3db90a50c9200e41f980fb078a00a41e580ed21523f9c72240ed80b2461c0768d80879703ec2ac91b504be11242848db52516016442c8cb70e290f162248df0870f01ec22b80530662104c2248f808227044c1c3805307e603ec0bf8de080c7419403190e6870f01ec28980528227014c74d807b08ae014c1c3840d0796009408983e107e603ec6cd840b00d607cc0bc803904be016404880990f62211423a91450a1a00447938c571e423ca41b78d930cae11c41e243cb897e0e1e03d805308ae0cc6324872a822701ec089805308ae0cc41c385451bc90e1e01685fa8663014c22b86410e5505e631f85eb051a02643db87af0f62429444587f11016211415491e3055641c4310911d17da16843ad84e7117a1f8a089c40d022504e60bf8dfc8227104c791407b80f6112403d844b1f0503764448dcd24bd01fe2b2899680f701fc03d8f2480ff04e423585c700f7113c78f813908d6171c09c807b01ba1ec442286fe80f70cc403f840d00a6115c089864f1b6a3e1c0168efd210e142443e826b0e620a145f7807b1c8901fe012825f0aae194c029827700fe1c2432e87c5070e077c1e5817908c2193c7c343cb8226193c700433186623c9422783ca866304e41e5846b089e0cc41f4413980a60cc409c43cb87963e021f4c7851e690f2e78f83318c9a044e613805281bb45cc029c113089209cc3d380dd0f9609cc1f480530795037613987a706620374324833107d217a428480a304e61a9a1fac4ab24be222425743e984e633b419882730f590f2e62d8d608663113c08942d98caa18aa15ac2b50b75093e26a85ee82b709dc0ad4161849e0f2c15640ad802a45fa012c025015a105a012c161004a1934056802504e6226c422882b1d0a1d0a0b0c0ad04e63594012864105b102b60568ed3004a19340568c270f1502b60128457082602b20adc6550cd5047e1df8c6081bb09cc6b24025804a03740ad8ed31f0200b422b840d0bf604e48ef87b1108a421c284915324ee193c3c3925d113a153c29f87af10661edc3f883f301f6485c43e86ff1b6a3e1c644873104d61b9c5f782850ad647bc7228e3d07f20fd40b086eb023e3f520adc45701ba103401685fb0272113c3c340dd82b60cc406e91df066b1edc3f891e081bb0cd406e8f26866b056c19891df0f6e1fc48f080dd21710cc62b68ec684b31ec47f283e882b709cc69b8449022709cc6af40dd804a09cc22b83f301ba044c2b7802b23be1edc3d787b1212e1fc47e188450b22184c791844f1e4a192433e82591e4203ec2888f290cae364c1f88731034606dc713827f02ea056c198833515e62b2c812869722c1164606e802502263c7a2b7c02501ba3b1c089c449022509668db80fa822715b4089827308ae0fcc66e8f81089603ec7c1842b0896016401d91df0f6e4294015846b0c9219f428482cb0a22322c12c8f870122195c3988bef04fe47bc4ae8cd1033214dc07f91b48adb112476940dd81ba366c06e84491b69151601485fa88eb191440f40dd88ea0374139879a81bb037423ac4750a8a3b1a23ac44b08ea3b642a2cecf23bd11d622b80a881bb09cc69c8d27089603746b7441784e63492188c6950a7248e216cc54502010b0e324880708e909ce228809304e6104c16c4273889a1fa420b82c308d6367422985910da646644239081108620cc42490a5108a3f9483f864d18b2317422b83e104a231c42f6913300f200142b7856d0232179c85d90251f9e42b413982ad09261bb434a828906211f2e1f980fa882f105c3f442c38f9611ac2298009058636fc6de916d23310b0e04982c305b11fa604982d88fcf310486b47d38caa0f623e5c0930b1a0b623e3d1bf107606dc80147c584ee45ea237c0d302de11bc1dc47ad88d6002469b47a7881a34da20ac729132d0b6616c84151abd1dfe314878e8e7f11ac6c144158e7e105422680f3097f103478f4415889a12fc20684151b3a1b4e05b8ccc897f1cfc3bf84be807f00fc0c480d3249e052461e832f1a2244d40f0801e897f184c22b83e1097e317462c8ccd0c921b4a25fc5f108d600246078c0b1966009c32484be85b300d46af844d0f4e36d416c8f1e8f4f37047988e971f8a210c37f479f84ee19723ccccab1dfd1cfe2298f828b230024797410580b2041201acd5f089a00d42f8846b00123c7a01ac5910f310096012873f006a1e6a3cec13d19f100d63ce80351a491e762278d648f37112469b4799889a114c792478b88923b1a3c3c46b0b8d1e160048dc48e7f1144012c73f004a357a3c1c29d0c6100960128f8301ba3b4a012c77f00491e061e692388eff02dc6da45bb856609ca012ced319ba11ac0129081108e16ec44c477d851a42b22f7c5ef101d1dee09e8df08e87112c69b473f88a6357a396c4531ded1ca61e387fa8dff103437f458b85462a1a258c4191d390986326802d083249da07dc0fb1d0d0966008846b0486) (ReplayFast.packedGroup 6 0x4342928c39003a088c303850b045e04d42ca897d03aa2342285c50b1df515be08d85658c120872278c1b50185103e08d804105c6031c02f844b02c60c5c278819d01a600dc91784e3081e40346a0927e881f058c18b811b018e010417184f1033a034c9178609043a096c186c08d09950b8e93e82e282c7031c0b1805f077615920b1c0c700be046c1868bdd02c60ae416780f70ade1eac020819d0186103c0b7416382360104063805f08960c340b88bdd033a034c01b8ae7245e138c2c881630b0630e4352900708061b7410e840b064a030c059860f036e3e042c0859d0b42169c1a48b1914aa0a8c5c945a7968a28ec1508b028b432dbc3f58b0a8b3b16741a8834d168228cc2d38b428b3b16741ab8b5d147a169c5af459d966a28c41508afa8b2b16545a88b688b2b16541ab835116b5165659c834d167d16460ce80d308964034256816e8b070c340ce811b0082058c0638ae717ba034c917805f02e2030c05981b1107610dc83b90a7043a102c3078f810b02160c5a985910b5629f451b8351148116465aa8be306a22db22c1c583054616442d18a3f14ea0d4451a45919502290c1a88a388b07160c2d185b1145d160e5808b0906a22cca2c0cefb1dfe1164326872b1a5d15be1098610853b08f414e862e8adb1e5c3978e9e861b0c342acc3bb097f44b406143419ada174c796430d8186046c2ac82b9018e0b3c5ee830d003a0344182906520ee160c02e430d8236156416782b917ba112c7f68041003e084c91784350402184425f80b30682414c32d83a523e601ec5d282cb12ad08c6186823104d115662ac811b17ba031c278c44b0212095412d85c109e204ae02f80410255042602092b5044200740f5810902923fd22acc3bb05da0bec17e811b0ab2017c2b2cc6101850eee1df83bb0c5d15660208269044200744cc42319f7608c20a3c6ab205904d6117898512fa261c413897a825703447bd8147025604d20a8c79702a23dd22a2c5451e31153e7d68d528a8b3eb46a8441f8a8a107c20c8cbe8a8f2584337894c8a8b107c662453f906e405c5e58755170d01ee03d853f0b623fba29fc9cd0b4e270a285ceff1e0e142c03f452797ba007430592cb0b9d144e31583fd0a0d10d6020922f060a3fb47bd8403187610d20d6c1ad1ae513de5d0875d173d139e7e3861089c7463c8dd8de687cf21f424e900d095a05bc0d184f703b7138c22c8473108a212c41587d907ce076c73c44e389c6139c0ed44f7878245da273c7d510560f9c79544e39a2e3eb473d44cba4a63fb420144bf81a60b3c61e8fc71fda086430844b1830e06840a8441f8836107c774411b88a6046a257c24b0b6d12b61dc92051a81124e32a84bb1b4d0fe61fc8a4c88c3458c93e85830c4a14c222ec10f0602132c17940498c9a01221fcca6b0e9e29b21f8c76714a10cc61e1816e84c311747e288410b3a457a08dc0c708ae02dc08d8ed106620fc408d826123be1edc3ef911b1eda00b424943f182363542198c11b066109861f8811b889e046c769418f88b2098208dc457016e12ac0c7811b0056446c8ef87b310ea12c42278f808237063c23084ab2236112c79191df0f6221143db90a5023619341258285236e305c1fc8f2088c311840c7802b0956477c3d988750962446c753418f8e8612ac88d818f1ac512ae22782c31e8d063e20c818e8927092c2a3447588ba06ac28684f6806f00dc84944718a0a0ee486a4461889639da22bc453018510561ec85270829105e8a7815d1e25104e179830487f309ac79443f185863cea1f5c45908ba36921f4c35717690f8668880d9003d0f5e13b925887971cbc3c643c58ed22672161c44f05850e1e76780968663112c78c42d7868e0682161c0251ed109ce1e68d7c84bf06c40da82e5086e41dc92c4183814602fa0bcd0930339044e3b99106821f307c31640f99796121c5d9406183da010403081a9044208cc07b80f90fcd0416020810f110a1f9a076c4bb17ba010403080ed040a0b3c109823301ee035406880f90fce1a2c83285810e4d03b611080ed0a661efa080c55107aa0c94076c2210a6626ca03dc943127e168c4a24063804e20c41f5405385f636847e54025804a09cc77b40498c9e3e8200bd013002d0096139846b05ea012408080250ab2097c21584ad089211ac13980ed08ae014c03d83f301f600442f88db500b2041438a90a706de04dc0a38063060a41948f78e4518c21c940ac81a32516432a080c02501da012400883f301f61634029807b0c92309c0808179030605d4089803908d60fcc1eb8d9b18ae034c02c81a907ea3b92089c5e700a6192422b83e10bf6454408982c30922000442288430d7241fc7f288331f9e409415a91a10d9e0fda0bcc0ed00920404139802507e603ec029807b0c92309c22b83310132102c3db87b1212e211423a91b71e523c8416b807b08ae014c04c87b1108a451428487b7212e0cc43248c2700d600940f983e107e605e48128f270dee0fc427142d784be06542f880391f9e0a0429b881d043a024416b908c8203014c03d8649184e3c7a024c38700a601ec07684570152012402983f301f6060c008807b004a09cc08084491e1600e46de8ca3207e016406ec0d303520372024c02500a601ec3248c2707e603ec0c181750022040401c8c631e5a367c7748e2b00b2))) (q (q (ReplayFast.packedGroup 6 0x14d40c381a107b216141ea80c30c1a0bac12d8325043602442058083011240642938521037e330c04d87750c560ff42768f7e813706840c385470f1a18a44e485891dd1022608d80c300be09040d680db071e0f2a040c07f0c02046c06881a1030e01fc04083d1042a0414294860b096205447ca864d12b9020603f860101a2031c08d807f0ab6061c0d080c31c16103c04d80d50ac602240408f80820b182c09a409b8186103c08d80d10342061c063807f011a026c6c685290c1a182c00a84b108c63c1a04dc07f0c160344063807f01060234061840f0236382c0d081870072156c29a860d04360e3c04d895722ee149c43e8efa81ab017c12080390122100c101813320ed0346068811b01aa1f4c16783ad07a9035606887d301a2031c02f8241023601fc2ad855d0a6e0eb477580d502e20f641ea819d01860bbc8538325006e034c1c781050816081c305878d093a1cc418783e70a89035601c81a481a301fc300807f0236031c02f817900720824849841f0c160b3c15c82410432035406891b925961bd46d78739082505e603f86010236031c0bc91bd03ea05c402f8241007201fc2ad855d033a030c01b8e0b081e080c271860b093a03fc93d900d01221f1c256840b22ee0c3a0bcc1f5018e017c08d803900fe081c0bc41f580fe180403f80c70236157430691bd03ea08c415d8011069e3bea118c11b0256017c1208559060904d63cb87050f1d005600a92a4825b1774190823081ef1d245e740d780d2132a03fc07f023603dc06b80c7011204b4303821d063a1852096c0f7025a01fc06b80c700be022c6c78529238e188c31280690236022412081a1030e030c157828f067e0f642cc81351e0e396c6418ebc851f0c5c147831d0ac9035e07b80c70112046c06b8039256a017c0458403025201a45ee80c3081e0c1418e823e81af035c096c0f700fe046c32a82dd025a1c4c83680c7011208fa096c65517ba046c063803900be2f0404591c700d2100c094812d02c506b632a811b0a6a031c01c81ac85bb3bac25d80c282c71e4c3cb873319fd04b60948655126e13a43bf83a481ef01fc0d081630c0a0b7403f8351018e030c02f808d0806471c08d825b04aa382c2078fbb24a6061c264812d01ee20247d4895686a7266c4c7834913050d4616e8163023614d4389870b018e017c04691c70806030c12d8bdd1c16103c34584c71f7506b65e081ac861f16041a042dd82c6181403f811b02c60b740bd835107a20c3a1a8c11b047e058a187c07b1f010b763078ef109cd08fe307821c835b2f74389870b095a11520b1c07f03420d4432a83d900fe10541e883510caa031c2258163061e0c6c04682dd238e1acc311866d1e0e06b44ac895312be25441f285a91e6d058e03f841507a20d4432a80c700be046c01c8091047e0d4c0b18187055e189c09a416382c6061c09a43538caa14a211fcf071f4206b411f862307fa14a40d78501101109c61388b65166e0d4c5a54415818e0d4432a807f07b2061c21b856f011a471c31282af067e105221bc0c3062e017c120811b0ade096c0468255086e32648e344618ed21dbc5cb443597721da45da435186a2035e30880c7023601fc0c381a10186035c1e8820b00f63e8429484b081af103c1ec811b0072017c859824101ae107c20ac22f1df9103e1dd912c86a301fc0d0840f02361844063803900be42cc120844b00fe061c061858509760f5483b8551064a024406b807b08160e3c20f84930e620d4443e8f6c86a326ec4c0898d06a21052207c0c700fe103a210c4211336250c15089728843108415282a31271108649a82a712c9107e1dc92052031105677d8eff08b211cc42287b10132157c694440f8c22017c08d8039030e030c20783d104161e5c1c78090881f12ec3a3811b0c2200e402f90b3048207cc2f880d7203208bc77d840f071e124c398887d1376265c4c0898d0dca1a32207c05f0d0e462c33f8fa8871f14841d287310166144a06bc38f077218bc31580b302d202b406b8420871f05ac0b681b120ee02b209ac1350e190c361c7830d17a21dac5c5430d8eca1d8c3ae8b8884fb1d2c3b18b8c84e326ac4c5835112fd08be117897b130e0d344be423b9df6107c49d8993054e269a111cae315c21d845574213868629c4534416380be058a100c93d137626e44de81af047625b20b1c6231b2a102209ac27d19aa274a07ecd5f0ba63c7a07bc0670a3d01fe063805f01ee01fc0ce80c3036a318203fc0f702c6195409a84bf11260edc3dd865b077e01fc8b180c280ff14a41ec88090a1601fc20a8c5f131903de08d8163062e031c02f82410caa04d444982cf07b20104111819d01ee03f401b922f0426080418280910c0a14a4061843708de141461d880907fa09c4171c67118022f443a78b8884e30f641388729155d09c63478ebc8447031c02f824102c604d408d82cf08960c5c11180c3055e4194068843484831b0c93a422382360c5c22582230cb6195416783170186090412a830c848302cc167805f062e0b8c00e80d104e20c14230824085c714a405982cf00be0c5c020922f042614c4404895684470b3c02080d3245e0b8c1828689021504d620784bf081e04d4278819c826b103c06381630ade046c020865509e2196c1db83bf08960f642f880c3011a02248b1918b16d6) (ReplayFast.packedGroup 6 0x15440482c3003a046c13b80d51eaa14943258eef079218245c3405585b6030c02c8055023603f41ec81ad011e0f6c1d880b481fb0b0c00e805501860b6c7ad88090a4a046c02c861101fa189c05a83bf0e8219d406c822281fb3d6c404852515ca2abc3a78ae280ab183407e90350236156c2ae855505b600e400e82c300aa030c02c852510123d6c3008253061a0f6c7eb825b2565040e6d08601021d015644984c100a903f600e80d681ef105c0ae8f0e81cf136c77140d78c020b0206acf451a9e3c5c7b1818f1ec103467798efb1a563bfc0c78ee281373bcc77d8d2b09523302044c11b08a6030422586bd003a020c315823d0c5e161c84880b305360184056816f033e05ec138823a8107112c0a5407f8046019c60091ca80cf2e8c5d08749173d01561c691771ddd007608d801d00aa089c2bc86e70dde194c7e58bdd0aae14d4033826f0e621f342eb8f410d42461c2b3868a80cf194c2bc8fcb0dce2f742ab8d230a6a441c08984e50eea325c2b6825d0f9a131c3334055844e0074329811b0aae15e43738fcb17ba114c88d853500aa09bc39887370f9a175c7a091870812131425b836f0181015600e86530236155c6c285790dce3f2c5ee8453223614d402a872f018215e4032836f081236bc7d485d70daa1b4418284c70d1501562bc8fcb0e821a0c33a845d0af23f2c032836f08122a5c6d782f11f520af200fc27901850076227811b00fe0b6c00e815b003e14a402a81ad07b60ecc1d8850480ab046c033825b007209dc94082e500be090402a808d060a13242014067823600e413b928105ca0f5c778845300be0904061916320a60c1403384c91975007e08d807f003a007c22981ad02b6202429282db00d6023c041809b07620aba041c1ad02b609dc0f9821d0f8a3bc4449905706c60de4229861102da41e41ae8200803f01fc00e82db0106007c02ac08d238e0154302840f08ad015608d82770c22189408d803904ee4a0402f824108a6030c157825f01120e349008390803f046c03f82770106007477887c500aa056c404852505b6017c1208039089603442018409081612d400f40d1823600e43e282ed05fa017c83d805f07fa114c83480c2810701fc00e82db0106026e08d803904ee4a0402f824120ee096c29a808d238e100c06b84c703ea189422982ae8107046c03f827705b60074172805f048200e494083d7060a020c0948cba8107046c16d844b003a01fc3e2803904ee4a0425a82e500be09041eb83051de201540ad88090a4a024420580830812007e7b4801f0e22126c3e8401f88a6184400f86351d5a37e48378d688107007408d807f0f8a09dc10e805502b6202429282db00724a0402f82410a6a04c426381f50fa21c4422982af0c4e19b437a8f9506da0cf41ae81ae80ab046c03f8277003a056c0bc401f8c22188c171401d8236156c16d805f048200e4300860b2166007400f83a50a521cc411e80550dba04d41d6814501aa144c829906280ab007416d801f023601fc300860b0072017c85985290e6209dc17882ed059a0f4c09a832b01aa144c1c781a4803f0b6c00e801f023600e402f90b304821804229811b01860cec39b91b9098a0bcc8298502803f046c03f82db003a00e402f90b30c161804229855b0482112c13b853505de0bb412d91e5059a005400f83230122102c061804906761cdc1a28527072612740b880fc809306dc30e401f871a0e5400f84e30316311200fc395071a12d43bb81990a0a42ac814401d8a42046c2ad804905b61b743008083075a0f0401c805f2166182c22985370482112c1ed878d003e1cbc00e81eb041246e418284c7227e126c205849d096a04ac61d81710346015443e854f059639d202ac1db0a9e3c6a024c60101060eb4229811b0ab60b6c02f8039089601ac03f827705860bc4183825b23ca0b3419283d30646149440480910816012402a81a7231e06fc0b8849d24f64034252826d01a2026c507408b979603dc5e6404988162024292860b0c02114c0f984b50432022c0248bcb177e244c0738b4e811712d4045864b1796299c4898b4f0b3e050c5e483fd178d022e2fa8bc28107148408d855b010601fc36e86010c161e5c404830d04ee2b7c024c0491ee9020e290811b05b601fc3058277059a0e3412d830705da0bbc178803900be42cc30084530482112c1a381f30be2020c3a3879302c61bcc04883450816494402a82190186330c25a86290116045c5498af102062a5208bc4b5022e0a9c10d88e0822f08544ed8a3311c6292408b81cb07fd08562cd8ab081172b7c10a82a71441020e08d82db00fe09dc30582cd071a096c300844b068e07cc2f8903510123634186832d0116020a10dc1d51d45086629b85891e450856526859b1709020e7ba80831f2a106479440838106008c3708ba083eb2f74308871d09e506f61dd873b0a0d06b619083d6834b49440de417991261b7c10e41518ec61182082c3430e9a1d7c54140db81b604144e6876d133504163b783c481b726e44db876b132d03664499075043903467ba864d0681026e5e38bcf1796244c5a784f5098502261db912c803f1cbc39991b91fda007c06c84990825020e5bb8ba1168e15ec28a4081979e2f343a78b8680ff114c04087d301020eb477580d1023601fc2ad9051018e017c01c855d0a6e)) (q (ReplayFast.packedGroup 6 0x283c27a8bc681db2bbc3aa8ab281cf20dc29f80e70eda1d6c5f240e78a7e20dc5ca87531721035e35080d881ab2e745bb8759174503465d98bb70e922ed2060cb7d07d22d2204fcb7d0ece2ed204dc1b708e1007600e84aa811b1dac5cf4089957e0fd202ec64100b9020e3b2827c80ff1afc0a3407b8d762cf2030c69d013d017620c8c08802b00545f8405b8bce061202ac30b0285014e2c781068047285c63a401f9e823f6c12e821c802b112c22b80230586007400f801500a61dd438c8655023612ec160862b0a66015401c865107a9015600e80230586007c00a80530eea195416082b70e2e10c403f8f5480a7112c08d84570586007400f82db004619545ee80150e320174029870b095a12ec22980610e2e10b407b8f4b1532082c02d8eef0342061c02a406180a60b0c00e801f002a008c3898d8a80ab268c1a985a31351014e02e805508ae014c08d80230caa0b0c00e801f002a1c64229870b0e261c5c7a58039136614cc10f80ed00f5014e22582c3003a008c32a805d00aa10c4029405580ba0b0c00e801f002a008c38c865502361af43b880550072020c25d823d0c5614cc2c3822100c20f42041c11b00ba015401c82c3003a007c00a80230ee2195438991f30dba088417782ed0a661e0a02ac2c3003a007c00a80230ee21af408d865500ba114c38c80c1097608f4315858700c20f4411f402382360b0c00e801f002a008c3058605075a015203fc12d14b5008e229844f00460174161801d003e005408d80c70072030c03f8f550106181412a825b00b24a8c03f803917ba41dc8298531011a05f429986290266141a041c605136614cc307821e80ff224c817823e80fb1da45bf402388a6112c22782c3003a007c00a807d205e017408d802304ee181c06a807f0a4a020a03fc0d51eaa034481780c101fa0f245c78b910b5202345be40238a4a030c03f807d0586007400f801501aa202404d82c3003a007c00a902f011a03dc01140839012026c29f407f8586007400f801501aa01f4817851f00fd008e5cf8b770eaa008a03ec2c3003a007c00a860500f901fe0418431157a2b0c3b68aa880fb0174161801d003e005408d845300fa01fc044809b047a18ac2c386770d02113c390409ba20e0efc1de90e68113114c13b844f0e221f1410e8f5b0a4a0fbc0ef835d01b501fe08d84530586007400f801511264174056918705da441c31587070072031a03ec453089601f402e801d02360b0c060807f04ee035406880f7011203f41e48b8f172216ac52840899e7e3d747898d4907d611b203fc0391de220741728707021d01f6161801d003e1b5c00a405d8586007400f860b0029007e0088c68802b007408d82c3002a007c02e865504d61cc45ee83ad050a0b0411e862b08a6113c0ad86110a66161c2258681053a3504522855100c208840d08039086603dc138809a80bb0b6c00f80150236017422b8059254601561ec81ad07b5007e00a801d0236007c32a87310f261e3c160823d0c56146c8f9815b0b0e112c33b8681085a158c6c584ad0d0e022200fc11b05b6007c12a825b002a115c227852900b24a8c02a805d003a0b0c22590cd00fa189c298407d8a5210b47ad80f7022601fa00fc01508ae113c16d852900b24a8c08d805500ba00e400e82c308961824866842d02260b9410e8091003e0c74298405b84b6344486c40558236017422982db0072005400e82c317ba1844225844f04ee01f402c92a301ae07fc105907721b2016c0d08187011a107c11780e700a9035e00e805d05b6112c216811b089e112c00e82c301ad01f6161801d02360174229844b0c22005416d8bdd089e09dc03e873b077210b401c80d703fe41dc097805b026630ec07b805481af044c52d8f5480fb007411e862b053a161c17e81bd0d0a43b202ec01d023615742168601002a115c16d80592546113c08d8039003a0b0c5ee82c10e6e18348dc8145012201f418082ef03d646f414c805d0472053a03ecd8d02be3d5202ac19f1dde05ec4c589ab069a264a00fcdab0c4e164c3368f62802b007408d82c300aa195400a827700fa00e406b844f003e0eb452281011ea9007e225801d085a007a03dcfb1030e01ec7aa401f823601f402a844f002a007c32a84bb00b20b0c00e827904ee112c0688bdd0072040c0ff820b20ee436402d8fb1030e40641174103803e015432a844f026a01f402c811b0072024400a82770206081411983d0820701f402c811b007202448f480550caa035c5ee844f002a12ec161801d04f209dc22580d1015a088438381eb09c60b6407b8fb1077209c206bc60d0029007e08d801f002901f608d801504f2031a029ca5b1e95005602a8655003a046c161844f0c22114c06b8bdd00a61cbc8dc82db028a01f4095877907aa0bbc18c8da1002a040c316892d0166045c93f81488257046c02a86550c222f7400e805301ae1cbc8dc82db028a04aa081d1bd020501f608d80550caa18445ee801d00a6035c39791b905b60514225844f058604c43bc83d3085a00e48a48f5500fa057a0a2c03904b6080c1f0907682630074095c44b085a046c16d803900aa19543088453089e030c02c8091026a046c2ad8562822f061c0d089c91ea9015622780548227224c21686df1b1e1a1a07ec64b0c9e3cfa02ac4530236015413b83d90896) (ReplayFast.packedGroup 6 0x4ce70381d6825f00747c2412d8e62195c315411b827a375a085c03f1ced001e3618006820701c453340eb8cee411a001c46b0c6a191400140dd896a0624616400d801a43a2067c00d012d031e1f28120801b1edc00687ae815704fc39a405b8c86150c090404f9e4e00ce14a84690bd6096406787bd0065001e36084068007000c06e80071e4900fe09e8de0800f040c00380c6801b42944458fc5009d001e00380b7021602ac06e8003026232446cd4007807e042c32480ab08b203740018025001a0d1c0989145108a2124421907f0f9e4294420805b000e34cc67e8d0d09ae426c217929519e612f416882bf1a7a469481290bb02c2150437085d11191001e0128459228a21147f2907f0f620d1c01c86490cfa026400381710f120b44096811b057e179c15a8159234a40946128e2b0d2a14e4075411b81f644ec71141139cee44ec713405b8262016c69b40eb88b2093c91d90ba80b7055422c9145108a3f9483f87b1068e192433e8005000e4694812824f00b644d434a87030512456490640e5a4fa313a006c03f02161924055845901ba003400180c301ca03ac8a2884510961ec43ec81131a5233f442a8d0c8227026444f814481d711642868e651c12051426b8281118e10fa072c0590022009401c845902624514422884910961ec485287d901ca49f4075818d248e034c61e81b101df052407740eb8c9203ac6948d0d19e6206c0c082e681d743a46e590db1bb1039609a80fa807f046c05b811b021603740068003015601643248459004a00fc73b850d236e211442488430f621e8442080e51a4234cc67e9295097a10248c582bf0ad6102c69e8c05095d039632486b12276385201fc03f068e192422c819104fe231c73b850d236e2114421907f028604cc5fa8bf31a4234fc09780e501d60fb40894143832200940998d33223630148d241338cfa20843e4403f8c920a0c463803f0266050c6868e811c12051404c85e124de1eba0a1c64908b214348db88450f62050c69f8cfd09ae04ba0a2cd0d0e363992099c64908b204cc4ae818d0fca04c492d8d368267004401280590c92116409891450266211442487b120fe1f6c852813524fa05140d881b50286348469481f7030234f46158cf2828719240a14145816a27b414290e4807f192422c81450a1a03ec88d8023007d05160128649228a21143d88133026a446c01f8c050287436c3588ec2826b34cc86d8ee2826734343588e5c8263143473b411b8206030a044c0d303520222089c4d30a79042e00180dd1e31040e228800c81bb0034228854a8153405461e810b0381015632181f6807f054c1418ae8801b00347c1403380023f8a006c0031e3e3da405580a9001200346c183df0c9211640128033007e36246058c0f1b4614348db911b108a21246e0907f214a469485d824f204a32ac29d8549247500fe43e8c90806700fc0198dbc807f3244079850d08323ac2019c5e7182230341ef864908b2150c7f985b3219221e401884d71fee35ec01f8d80805f10647c0400d80123da4006802f197a364420d80f2805f059c66e400d80123da4055864908b200940068ecd1b22397c8db8c4d108600047e2880d191e3b5c88d8ee0801b01ac32484590a9a05940068033223603748a280e5108a210c6e08eb5194e41fc3ed882b1f8a210462681ab234617fc863915f001610f42f285e30d2e0a4423a84f922c200bc03d40338a9a00cc01286491d12368c28691b7189a06ac8d188451086212c005843d20fe1f6c41588410fb207e40fd84750bfe431c123805506b60762006c6491d62327c6de850d236e06ac8d1800d108610f41308f9e8153040c05480251e8d040e6a9810301560024089410380063c6a054cd5f0236031c08180ab08b215848b987b70f5e42944458fc5001202a46da8f85190a322402740a9a23602a46de412f918e314a08dc0031e3d040e00180ab0236002478c40038892000c7c140dd8c92143475a8c33001a3622001c44d000611246af4003820619240558459004a000c09780fb0a1a1ac42248ecc8007040c06380ab025e030c07d8649236e21143d890db0f9e1164286867d000631dc0148025002200ec02c844918f237ac71880dd1ddd04be06180c7020602ac3488459025e451442287b1013205c46d78449214247ba097c50d217d00ae015824b0fc104b66d78495022101b6145806c82572a2c1508ab282373544089cda9021f119c054410388923da2080c30103e102ae7c581011ed602ac0818f21022636da080c44d020102ae0558f8882033e2c0878f6b015604047c485611e4104066ba8d3b0202044e20c80f2821f031c7b580ab05ea00ec32480251f1235846db8f4900b21a4421191c71b5e133c0f081071daa1124290887d15be3ea41038c4b236a47a48a68b9c820f092c3ee41019a76002467840ab8156114408040ab9f16043c0628ea51ed6040405581070225045e14a84dc8227446c290887d1f1a044c76a91ab109242943248adf04ea1e62089c0e50a9a3caa087c0091e42041e22681018202030c081c0091e41040622480c701863dac01d80ab0856308c35740ab804a3d4a027c6390bc20a5423485af01563f8c45788b1182a478c30f822b2362013c1d582e88107020c56c8b8a81fb0a3412c90f681b30964443401f8d42007c06c40f7979e)))) (q (q (ReplayFast.packedGroup 6 0x1e01d911b00be00a401e80a301a6114484980a9000e005201dc0590076110c01d84451f05016601d844300b20c547a3405980b200ec05180bd080101666af8443007702dc02c801705fe004200bc4510055000600b8000805303cc014403188863c7a014c0310052111c01d40558822351201dc06b030500c601480a3105100a60188ccb006200a401d82ff19a500ee01d8447006232b201dc03b006300c479280290062015418a8f1080ab051405b40318052015401884431e8d00c617f803080ab00c401482ff00b100c60a1813e805300a466e8443029500a601480311e4a446c7918ec70496190c0364031805200c402a911b1db2300c0848f9080ab446c01481e9006201546eb81091be5015688d802903d200c40a584431da645cc0ab92490f6e3a8c250849f19123e0484b90a50fbe041c02d824b248a01540f28c170bca48e2018c029029600c42218cdc806302f469b80bd1aca02f401880bd19f100c6018911b03d2358c692824b022d00a60a380290073024c0c140298296051c0ad85fd22363c8c6f08f250c8600a404b87b7212e42943f8810f0992109c02f803921623f3c8ea81e10a6e090c04890dd0441043e0878f2082b7052c0ad815d88863e0a0adc14b028e446c0acd1730f6e425c7f9814f88863e020a5c1470293024c17a4147827e050c2238cac828b02f469b4143817a110c6af413f8056114400841358cf20a4a098c5e7215d04be354903c822f078c7b387ef21610426125908a817f446c05f410195522b041528a8881bb070c466892b026e07540894015a12a005411b81088153062402f8037202a02a461e84b301ba04040e0411391be28040e7892e8213418c1da816e81f72454245891a800f31b400340f3888a0072072c0e51abd03be5918a2b054e2c32072c4430021036665c8e87082239da066cd370822350a017c02f0a0500060008efa8197000471c40c98002145a061c0011edd02de0008f18811300046f7406980023dc202ec0011ed901660008f3a80a30004768403b8002336201ac0011b5100be1b58500805700047b4401180023542001ce950003000c0008010804b155c3cf4001800200ac06580248057000c000845b01b200ec2484001800600d40008453005633b2012c46b004a030a015c001014611ac22b402588a60002008c46b025e0002001c44f00030004235854b000500062288000800f017c1208039031243fc0698c3d036603ba000c0011f05000e00080031e49000623580010126152c028800100ba000c05b800701f6036488d8f26800f000402e80b7005604c4001802501ca014402c80110c9203cc06c800700d2378479380890f62211423c802f08163742044c0510072000c86d81131dca022478f40698262000c01280e500a2016400886490a223c7c0668de11e4e3ca47028d932546044c71381b90f6e1ebc0ba9077212e1fc47e180691dca06541688bfb021101a600180cd0a223ca478f8d9303460d7c713400780a20164001802501ca04c406c80390022192484e817f0f6e1ed43d89097214a1f5c42291b71e423c8c79392a3019211e423b8273081610ec794918b23ba46b403485f90e62132418285ad20ee1b340488ee50656001a064c00318aa314484e87af1f861edc3f8909702fe14242888f1f1e521cc46c98bef0346389c06490670dda13646aa902506c20c4207dc0cb01b100ae001805101b200ac88d8f2701e70364000805d019602da02ec0a30002024c17b402f80063c847918641236d00ae00080031d8e00ac7914001800211ac02e802f022e002402880f300be446c21484050ad636d409a8f8481e7009401d80f2800311ac02e802f022e002402880fb223603ec6da80011d5503ce0798da2805f017409f846b001200bc0798db4827f017408bc0031e3d02de0018d9a80bb114405b4001852a017402881170ad61ae48e3840b085230dc0004117822e221c4468fe50f821bec3be41358c6e116c14a8117111a222c3fe87c110920aac60a81cd228904c60018e7681b300940018f10816f128c0018d36807710347a34007898a1c3c1e987910f1e13f40a24003800611ac06c801d08923e0a001c46b01b200740288007028602dc00190bf0076116428691b70cfa211442480050f6241fc7f290a521b644ec8d29135215a409429b86950742483409a8817189622ec1219285245500ee00384491efd001e028814301b2446c008805f0846100c264800700d204c49518305027e02dc22490a3007619247518f81028e3b4c83b90a7189637c409b817f17f2068c6aa8cc30a6e45720a3c64921f210ec358403b80a2050c06c911b0022017c21184030992001c034813125460c1409f84c5016e1124851857f007614243248ea30a223e1c3988bef23de02643db87b5214a1f5c854813307820f1c34f870f1df904fe211803b1ab204fa0a2d127198502de0288131089202dc6af4143804a11247a3413f8656312a06cc449004a03647a3413580be108c610413188d6113406140d9889a11ac061844d1abe032c7c2401784ea4a340c982d103da005c10e40519dee114422680511e3d032e06c80ca819b04c479040cb88b618fc09a849080a31cb439f4001852a017431f802508b60f7c8c2870103ce0ccc424800100a2222c92680cb115e152429d91af091e033209ac40b0a31) (q (ReplayFast.packedGroup 6 0xdcc5ab405383062aa45bd827f03e6082c1078b3b16f21a742fb805280c3120423e84430906111407c80cf054a021c3168b211512061413f8a89048607cc105820f15fe2c7c184869d0b1e14b40c48061058e18e43ff880310da21ac2b8855300ae35c20c4c34706920d5c5838b270d4208420c2ca89164218b458e876f164a165c0c281f30416083c57f85d5209a0f1c093418584fe2a22043c47d09020a9458e876f0886111407c823503062c94043818509a223ec0ea8eb6830b2a240f9820b041e2bfc58f85a31732413459383470e45021e152847d01f2060c5928313046a120458e876f0886120c22280cf0f2e1e54544837715fe1a4c0c281c5163e168c0fe88a3100206244b383891f5e06840f9808683130d54826852f03e6134447d418787120a020c2c6ef01f211f40a5814509fe1d1405e8165041a07fc267408d8ede02320c1c5c3030503be0608b7d1646243c5da8bb303aa16d2061c0ef030a030c5be418585460a94523409f813e1dbc3b18b80830708d4194816c830329443b38a7c8207040c489417b920a01c45264179912e04e20b9c8f311da0a9c470416f8bb612242eb406b864631ba021c06b008505b6035826882cf01ac131416580d6099a0b1c771075d058607d87ec821704cc0b540d98ad2036444b810a828710747c040e18d36013422f919f07ee202c29684d500f502f62128142816f02f407080008013113400480b6807b00f41fc40f1815e03c202cd0d31ff60292016c0590059057e19d802c82bb44b4016411f823e00b20adc531005905660b9802c82af17240164151a3ba00b20a7c7f3005905361b7802c8297462c0164149a0ca00b2004c0090059051e416802c828b330c0164143a38200b205ac0b5005902c6058802c827f0a640164133836e00b207dc1bb005902be057802c816702cc0164049809203ec4928767121503ee3a6875b1211026648c809901f5049e75d86391d710486128805c822f1dec75140d98f3a344a05dce8d083a39ca032c02d088202ec23e899301b200b403288a71d56111475486390906266a02ec14f00b9001e016912f0f6a1f5c3db90a5212e1ebc1ef84651fa218e400383ed101614ec2a4813309a60f1c3c041099cfe104474741079eb2104479840d182de041c0b440b981a202e45de8751177102e63a5875d1775020e186815101061d9c3af8b90810705445c9876d17c502060418080813701b4377862e811302242218df081271b6c0f481dd1dbd018e13f89328093246448b874f120900fe0168001036e024c0008049090200b4000803f017206dc5f78859185e0cc441e4049805a000405d8443007e02e40318447022e05340db848110b2026c0848c2f0091045e3bd80bc8203278c55481c911dd02e601680b908fa477205cc02d0c5212045f74063805a000405d806308820362031c02d000206dc0318093890222d2031c02d01e602e4049803f020230bc41e8001088606840db816f06e202ec083829900c6045c5f7829f08fa05344778ac10aea191c756411789f611ec23f8ac715822b143a58eac820300b4000848110b102e600084471a2500fe01681b7016a006441e8001017220b4661844301761104240848308fa18bc04d88b507860d9c0a68101022602f4169803f11e623ac15288ec82270004087c4431d45042647888d9039a23b2083c3751e6503e601680bb0179038605d802c81bb01ac13f815304ce31240118a22819f02e401640cb81ba070c08981d103a6236a016c26500590316010845f073e015c719849f107d030e1508a5e817f153409040bd813a3372054ca01140e13ac4ff40a58c8e4a12051c647215d0276221800081331d2448b4037806e03e2048c445000101b6350871e80d344bc4408c12807b00f43b3875b1509018e0db8d3480bf273c5c991e715e1016e035814c80b3481c1a283b70169007600e891e80a329fc53d874914f9013e4808b77039627f201cc411007100f652b874d14a900ee3398d5c8073013403140378912122c5cf40338c8e04c200ec91d0e92246a000c001003900b60008db4801b198c36a85de80030004223800c8003000407240178ece2e8a008ca0714021d5c501400f9a7a10446a4400d802e0bd2003c0991f7e3072000c039000e0f8c000800d01c201a2006c445001a001c1f1800100663e5c01680970f5e1edc3f883e30002003c1c38f4e801f017c75590b103c2003c01b8e4c801b001c016800d002237d460d8c19019d00d673e83cd1e6d00460088df6800f05242208007009d00c62208f248057110478f401588823c8a006c149002a00340a484431f0900360a4844502920384220800c8053277452c81cd148d00360038f251e4e3154628800c80170a3431c9097214a1fc47e882a91fba14dc363400584a2002c002809c80170a3431d8251055202743fc800b2105007601a801d0be2002405b844900550076061844f0055004600a81490021005622080068023001c2208007089a0042003c001000700c405b40018002000c222800102ba000e00e80c2800300ec00180a30002024c05f81588007000401680290006025c3db87af0fe23f1414588b721620cbc005800f014a31ac06540018002111c0c181430003028c00880c5000600ec014911b000e032c02e86430a8617c41458beb024e1fd402882430001) (ReplayFast.packedGroup 6 0x238c0e880e30616011c086804f217a0b12027c30b100a20043d188a3028204645258c3914a61da490740478886045c07c4039815e0494023805b217a00e2023c30718dd00e6140838514660dcc1a380df10720b14402880110a2228c13f803901ea29248aa81971496107403c889114a500e61038a4f14ba018452940118052110c241844501f2033c220824d00e20a8c12480110166021c0544011807203e41248245054600a4038824d0902110c2418445019e011c0e389f500222782023c0f904920a8c0148071049a09442218483088a033c0468065008e214c469898912560a041a3838512fa016c06f82c50ffe200445f88a3009e26740b18db313421d1c8fd406582e627844a79113152201941a3805b01be03fc1628aab0ffe408c4489229156a01e45564065833a068406980d0807303e412482a3005201c4128848108fa110c2418445019e110403e80a900ca05cc4a7803922262ad4548876905f2413406f82d680cb033c2228483088603e401482a3015202341288441008e01940a18e7c815302cc046c421030e2a1a03ec0f904920a8c0148071049a110c22280cf088201f4059808791f22a1c1408171068e0e141b98afd160a021c16382c501d21a7406f8b0f1626056424b84b8810f1ffc40088bf1146013c58b816300f22c6c588875709d647fa03ec17101f2092412282a3005201c4126848108fa110c2418445019e110403e8011016a27d400c81690cb620bc1b98b0480fb01c40b98039156a1da490f88ab10ca032201cc16300f214140a589e71d16104473d401182e2214c0b5835d0f72196c06f83850072236c4fd89f9058a1ffc40088bf1146013c502816300f2004450380a923fd00e64178b3511fe0ac416287ff1002228c01c8b61009f1da45f4403982c601e45b18b590d6e0eac08e90328053043c01c848108fa120c0148b9d16fa0734025ca0b0166030a014c039090211f42218483088a03e4067804b00fa030c04380b3013e00a4027824d054e09141248b7713fa2aa45c081c71f4a264c3cb83c324fe0e0c03c8b57068e2cec5ba82b307461a6416386bb023a3f3203ec039090211f42218483019e01f43c98087818602cc01482a716ee27f455481c7008e264a03ec48308fa120406a804b088a3e62025c039090211f4221848301f2033c0254079825201861958c6e80a702f402e404b8c8e030c0598029009e0934153824916ee27f455481c71326011c5c0804b078649fc5ab834707061b941d18b3b0d320b1c3ff87a5102222ec9068fbd02aa41f45b9404b93fa2ddc2828b830f2613bc7c7404790a60e2493f4039890211f42218483088a03e40678243009602cc02980c10072060c0b181510c560394023863901e100e603e8441019e03e42228483088611f4240804b0166014c121879500f2021c01c8d0d1cfe434c31c80610f6500e622080cf01f21114241847d0486012c22184810166014c03e879500f2021c2c68ea90c72023464a8038811b18e43ca85370baa18a47554087810e023468c81271cfa18a402b81511d19023632185a50c7618a475f4087810e190c75440879a32227473e407980961204059824308fa03e4067808700f21ea43d890d301c9013e043804f11ba07344864087826e013c0ea81c9141101f606780f9088a120c221847d0902012c0598053010e03bc7d2808d00fa2dda077c359018103561e680d50eae2e0a043c243019e03e42228483088611f4240804b0166014c04380c10e4603bc07c813700f21ea43d880cf0c8e434c6b4408781f2033c22086470c8618e47418d1f1d7a015c04340ef81960e2408040c18486120423e8483088a03e406780c10f2e03bc0c181511aca011e0109233008e3d32060c04b090611f4240809f088a110c0608fa4813f027c2bd40c181f20a141218443019e03046b940ef8096090c07740f1a1a61ecc84080471e9d03be07c8285019e0394060d0d300421edc3d987f12102438403b40879d8202f474940619d02420405e80471ce500e607c80cf0882343468c8d1d007202f46874053850a090c5ce8b7d1416073415487f70f62434c68a404b890211f42218483088a03e4067844100a62e745be80611582012c0e98187134d012e560837716920c241588b230736090c2f9808717661ad468a90d30f66420403b804b11424842043cb230486060c0b1862d02a22eb45db861b1d22347402b8e8080c32df4591839b173a01845d98183175a1ae41168ac104fe2ed404f8b7d03e6082c0ff8b4901820ac4184831f0ffe20048198823022a0b8409d839d03a6243c50589a701e2464a030cbb5173a2df43628ac100c208d40778165041e05f404340ef9582095c13f40618d8a2ed45be80610b1a021c0b384d1063603ba043c1f304162e645a4406182ca05b4105832701dd014e240847d0886120c22280f9019e11040308b7700a62dfc3b480870f2e2e045548fa50bee2de4107827e810f11f40308aa900c211f422080cf01f21114221848116ee014c5bf8b0d0ed2021c5bd812f16f2168c11a837716760a041a38389209a18644c981f301c61344480412f8b7e04ba043c617045a165c55483771676427c450886d244615cc5bc852b041e2fda029cb0d03062dec30b8aa900a62e040b18b830eae021c9118b79041e17340a9408790e223141d486e90502))) (q (q (ReplayFast.packedGroup 6 0x54200ec2fb05da05b200dc0f908fa003c24084830106060c0a884450052110401a809d01f211f400784810906020c0c18151048600a400d80cf0882016402a8d388037027407c844100c239e200ac2fb05da059a007c001002a003c00d84830105006e04e8747090214a200ac01b002a00dc000801d090e141200ec03700be02dc3a382c9001e02e40358049003a0142024c00f009201c4029875d0e962a0a029c00f1901012602489250ea22482024c75d0e96248a01bc05f000202dc007874707663f5c0248481006e014c033806f00e213da037c00f14d61d7453440678152245a01bc00f006e019c3b48763150201c44904067801e00dc07a875f14f601c448d405382062e72024c47d0001006e00084450002033c072809d0e8e0f6400a8049078202dc0008613019e1104029801b1e5e45cc3db90a500ce3d5c0a280bd050a3e7432582aa80cf027479783f3112a104403a401b813a3dfc04e8021088201cc86987b7214a3fe414287b310ea1fc484b805904921ebc32385e7056a3f3c29b801b00ca3c7a00dc09d016a006c0098019028a3b347188c0702d101961ef88330042104442680e11c65014e04e80210c2611047578eb3186639e42f38cf5012e191c1ef83971d621edc3d787b30dfa1be405e9097106621d474485f9082238cc06280e08093027407f8747044a000406780b7001e012424580c101d21d1c164806b01c6019c0388098809302743a38225001e148c071808a803b01c400e4015816e00542408000806b027404240158e8e416c191800f002a0124038803500be014c01bc4350ec61d7c5d940358e8e416c191804900e202cc1ec803517422cbc01b80c101be2b8a01bc2a3179900d63a3905b0646012403880b300ca2cb45708035054600da032c75d0e8e416c191804900e2017c5ce8adf08fa00d202fc483000101260248917122a1d243ae88f112320df44894049809224843b48753123a24941be88f680931d8c3a6875f1236248c1be88f4802b1d1c82d8323001e005447488e50ebe239a00ac00f01d200540248053807211f49304049801e29843658a58802b1d1c1d882c907b2000422080150266089481a80f3090620e407185690c8e299a00ac09d081606fc27f814b002900f604e80e51e3e015c7a3400f801e000201ac74724c2037c1ec4017864a416a00ac2971e3d003e07c874701860194241800f0d460054920806f01e10056007805f00ca120c061803d002a03e429b80cf08821d1c1e680e51b1a02f42e58445013e04240bb90d2802b1a8c29b8015019e03e402786bd0b7a172c222809f00e22acc483862d04fe085c103832b0246052200ac09d01f209440678747002a35b436c832b192a01c4483400f80be019400b84830186033c07c8441090200f41288035170e01240878053050a02cc31482ab140611f401487f7038e176466b800e80a7030c032805f002e120c240803d01e600d458a8229170e2e4c07c824d171e1a540678ab3050209fc02786bd00a6053403c80e302c2056a03cc09d068e07cc166832b1686241c6428c89058e04ec1448fcc80a7048407c404981f20944029403588fa03e401e825108821d1c04f82a1079a012431481510bb200d420880ba80932cac3b38b30807b0604533401780ca017c07c80810916122432c803d002e0944038804900f2052c04e80f9066e0052040c06501861204040406580be1d1c192834b01de416c047815d064a1af41d68659098219dc03240c380be1d1c31a80c3018f0eb407740c38062017a03ac09d1eae3cbc6b78eb3009a2134013915322e63bd402b8c950f5e1ecc122869b1066420442f919f00ea0fec22f9102810b3d5c2088f2e8063111401486470c960214018809d01f210447ab4085813a02f47ce405f80be027422280fe80bf1204241805f14ce034453e834b07e1017e04e80cf088a120c23e8481020a0a0407c874700be2e740388913065601e4061834b01de416c8f38365010a03dc0b5819b136d030e5c3806f879a043a02fc445090611f4240810501f21d1c02f83c10ece00a407a806f00f210e40a58bc5079a030a02fc0cf088a0a042418747018e017c5c98171064a416c1b2816b142620bc5b740c7813a033c222828108fa120c07c84410e8e1d3408a802900e2241c03c814b018d0456192834b20b6479c1b28a1502d627444178b70820b04045788adf0ece1d34559834b15e5040604e80ff8c8e18f47d140d194fe29f43a68a66818f041c068841101fa3512061c0f9019e039422087470186031c08440d1813a03f469c4017802e2e040688b82802f005c5d0875b1779005e3a7801681eb24745da807114f903c678a890700e22942077c32507b503b6143821c81d3041410940e3813a143c75140df84f6002206ac09d02e20f3a069cbfd01d9020606980810ece1d6c5f340d381022e543a68b9281a31d345bb40c983de0372003c5e1000d01ee1fb85e500f5028e2bb8150812b1784051407382ea025403940c39cfe00cc74140c189124982057c12518dd02a63ae8914811b0b241cc8cdb0169021e09e808880fb192c2664065809e055c31982fb0b0d01862088e88809f110c64340479dea039201cc0cf0001002606780088023004422280cf143a00e40c38938807300a4221844501f2033c220817105020d1c1c28a330072) (ReplayFast.packedGroup 6 0xac07c80cf01ca005404e8ef51e8d005606780e501f245cc3d988751cce01743db8021017a111400a92c11f2d005606780e5066a45ca003c007002a0a9c0598a0e802b02cc4ef4007800e0a9c1528a2c800f2cac1508a66800b02740898015019e001c07280f901122134008851d000a198c02783c1078e3bf47a384250146052c0a884c5099215f40554007813a044c07c8015004e001406780e5002e3e0c04b87b32102021c242809d1be232247bf8c851e8e05fc05e80071f09005e00a8005019e044c07c8011078e02742208df11dfa21340128f4700861094051814e800b001400ac09d0055001602e80cf022603e400a8017013a107407980051ae1005e04e879d007635ba00ac09d01f210740678113088200540bc80d900d1005608980f9078e009c0088015039e48cc60940158cc210747bc80691f5a14dc09e811b1bba1c643644011813a3e1c007c09d001e1d1c00880910e45004e04e8f848023027400a8091002607cc1a3800f0e8e005c1c28389000203e4008806d0032006c00e83cd12fa267403e8890803b027400d8019001e1d1c04880110e3e1aa43558017000211041c480df002a007469c8647079a266c2448994803b0274048801701be35ba00dc09d0122005c06f801b1ade02740488013002e037c007838506e61d1c008871f0d56006435483890dee191c81288830ffa029412180ad094e035200dc09d0032003c3a3809100221c7c3558013000203e437b80210066027409c925f07b9006604e80910032191c7594019802e024400080f901be039422085f3013a003c37b81311d65004604e8ea3013a0f34048801700020054007802908fa1204377801d01f211041c4838501be1d1c00c801b029600dc61c8db311fa032c086817b19f637fc00880fc8037027400786f7006a041c02c80cc8033027404880170002003c2418481002a1bbc00e83890e8e026c0598db30195005e04e80150122003c3a380190d5a1c7c37780170002120c00d4017813a0244009800f0e8e0064356871f0dde005c00f801501221d1c0168665003b120424180e68033004c00b9121001e1d1c00e802300321cf2011c1130122000407c8013002e087400a848300c2060c3158052803b00040098017043a0074027800f0e8e1204241806102be141401780d7065203ec12b9252803b027408980910002005400781630902120c1e68ab5232a2aba00cc11f220d005e000809d0122003c3a386a90e3e1bbc00a80550882029c240848300c216f4315801c802b02443a3800f00260e041bd837f06d2000400a801700321aa4240848302d61414136806b1b5a137c0464019a242087418180b4802f0274007837f06f6024400987470dde12340764015813a0004007837f06f602443a3801320b6005c190821d0d521c7c3778060802701140798015008a000400980cf001e006432c827f00360e04035895d12c61a843a8895e80371204018801a803302743a380010882003c33d8013019e02dc0b28c4900a200641c4893f12720f340114019801e00040678013016e059462480510882032200ac0450002004c06780b7001e1d1c00a862900de09fc00c81651892018c2708048803302dc05e8046802b0114079809d007a004c00080cf008a02dc007874702c600fc32c8019091a0054883805b0902036a02dc09d06ea051c0cc4019808a000401f8659001e00f400980b700320e041bf805b021e021c46740518702018a01fc09d016e31240b2874700021104007867b019e09fc0498a22807b0004241809d001e1d1c03781350002013c02a807f0dde1c7c356803f0026011405b80190486059405e80cf088200f405b403f801e1d1c1c083b31fae043200cc421071200fc028812a8027011407980a102e2011400c801300ce03cc04e80450002120c03080cf016e003c3a380550e3e026c3788029016204fc315838b03e2060c16f823300bd019e04e8013008a003c3a386ef01e61c7a028c2a70b1500fe5128a19054a2872009c01902e200040678045001e1d1c33a86ab0d5a1a8438e838b0026014401f903480a3033c22080b7005a122c32c816518920ce406e402d81a62ae457b876b15e5004e04e817106ba004c0164019813a05c400080cf008a003c1bd806706ba01bc03586ab021a0c8c02880138032004c088406f81e60112035c09d0e8e003c38f86ef0906031c03040678e8e003c1b4817100ce005c0b54067801e00041b4817102161b8c030c481090609b2022c045016d017e13f817300e2287451487591449011604e8001001e024406786f7008a03947c1805980420252023c09d019e11047a38f1f008e3b4a028c74700a1015604e800f0e8e03aa029c3cd02022aca028d05b011e02d2024c09d0882003c3a3867b02c6043c1e68a1d02de3122022c09d019e110400786f71f463b846b88f310c8e02fa00ec10100372b7c559875b15e5003e007801b06421d1c1d383d907b602dc00e8167008a114c384865f24c1011602487470036003c19083c120b602dc18181450486002493082ad08821fdc3fc80b50f624204022809d21a634e4066802700ed01263a3801b074e0f64007832120b602dc0b383db003a0c0c0a2848d048618d4323863d0e1200249308441009218c42e185c5006a02e2024cf651aee015c79c401b8036000201bc1830b72)) (q (ReplayFast.packedGroup 4 0xb402e40018002000c00540018056001401c80e50026001c2f08639003205442be814b0036434c16a83970f6e14dc37b90a5003e00841218285001a05140578017077e0ec40008792800b00e40018007003a003c01580270c7200a2001c003000a017400880150046001c2f8800901ca10440898015009a434c42691530f5e1ecc44e869b10664204242813b200a49cc1fd80130ad604b200ac0070be2002408980030822001c22f804d004a0394869884d22a61ebc3d9889d0d3620cc43a853b00f60192002c0070be200b40028009002900160268c65000d0006000800501e100b60028668801b0034000402b817a0002014c00501f9005e00b9252802b027400a8d38801f02740078d72804f003c04e8fa6804b02746424023813a3dfa010c0050555007e00282ac803b003c04e8f5a8037198c0004019884a0002001c0150005001e0488006802f013c000401588820002002c0050001002e04e8f46800b02742208f1f013a044c1e38efd013a033c07280f9088a00140a1805d112e001e04e8f82800b027400280cf01ca00540038445002e0b4402091730f6e3d1c7c180bd00163e1200bc09d1da5001e06780e501f2015c07c8411019e039400881130782090c12882a700ba45cc33187b3210212140ea81c9000e121c0254015813a) (ReplayFast.packedGroup 0 0x16e00e40728001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26234 : (runProg 6 (evenMask 217) (s26234,get4 s26234 0) p26234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h46 h72 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z911,Z5261,Z911,Z911⟩,⟨Z1811,(R Z6110 u80 80),Z1811,Z1811⟩,⟨(R u102 Z2791 102),(R Z7282 u46 46),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,⟨(R (R Z1145 u85 85) u88 88),Z5415,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u102 (R u72 Z2052 72) 102),(R (R Z6603 u44 44) u108 108),(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,⟨(R u121 Z2939 121),(R Z7451 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z499,Z5002,Z499,Z499⟩,⟨(R u91 Z1390 91),Z5518,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6924,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3180,(R (R Z7714 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z683,Z5120,Z683,Z683⟩,⟨Z1542,Z5715,Z1542,Z1542⟩,⟨Z2633,(R Z7062 u46 46),Z2633,Z2633⟩,⟨Z3303,(R (R (R Z7819 u44 44) u46 46) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z5320 u22 22),Z933,Z933⟩,⟨Z1847,Z6250,Z1847,Z1847⟩,⟨Z2830,Z7351,Z2830,Z2830⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3858,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u24 Z1206 24),(R Z5450 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2137,(R Z6659 u46 46),Z2137,Z2137⟩,⟨(R u121 Z2973 121),(R Z7467 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z534,Z5054,Z534,Z534⟩,⟨(R u91 Z1425 91),Z5546,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6949,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3207,(R (R Z7749 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R Z723 u80 80),Z5147,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1564 27),Z5772,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2657,(R (R Z7138 u44 44) u108 108),Z2657,Z2657⟩,⟨Z3326,(R Z7839 u46 46),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z5359,Z985,Z985⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6368,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2871,Z7375,Z2871,Z2871⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3882,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1307,(R Z5469 u22 22),Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z6830,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7488 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),Z5083,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1495 u85 85),Z5602,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2552,Z7001,Z2552,Z2552⟩,⟨Z3260,Z7773,Z3260,Z3260⟩⟩,⟨⟨(R Z775 u80 80),Z5179,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨Z2681,(R Z7161 u46 46),Z2681,Z2681⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,Z5379,Z1035,Z1035⟩,⟨(R u37 Z1970 37),Z6554,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2899,(R Z7407 u80 80),Z2899,Z2899⟩⟩,⟨⟨Z463,(R Z4937 u22 22),Z463,Z463⟩,⟨(R u27 Z1365 27),(R Z5491 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2374,(R (R Z6866 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3106 57),(R Z7555 u46 46),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z5100 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1526 u22 22),Z5660,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2589,(R (R Z7017 u44 44) u108 108),Z2589,Z2589⟩,⟨Z3277,Z7790,Z3277,Z3277⟩⟩,⟨⟨Z830,(R Z5211 u22 22),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5863,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),(R (R Z7250 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z918,Z5270,Z918,Z918⟩,⟨(R (R Z1817 u97 97) u103 103),Z6134,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u102 Z2795 102),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u72 Z184 72),Z3823,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5421 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u72 Z2056 72),(R (R (R Z6631 u44 44) u46 46) u108 108),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2944 121),(R (R Z7455 u46 46) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z506,Z5010,Z506,Z506⟩,⟨(R u27 Z1395 27),Z5529,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z6930,Z2435,Z2435⟩,⟨(R Z3184 u46 46),(R Z7718 u46 46),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z702,Z5127,Z702,Z702⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,⟨Z2645,(R (R Z7076 u46 46) u80 80),Z2645,Z2645⟩,⟨Z3309,(R (R Z7823 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),(R Z5326 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,(R Z6272 u46 46),Z1854,Z1854⟩,⟨Z2850,(R Z7356 u46 46),Z2850,Z2850⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3862,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5454 u22 22),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6676,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z5059,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z5550,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6982,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3211,(R (R Z7753 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z731,Z5154,Z731,Z731⟩,⟨(R u27 Z1571 27),Z5776,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2661,(R (R Z7145 u44 44) u108 108),Z2661,Z2661⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),Z5364,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6494,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u24 Z2875 24),(R (R Z7379 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z411 1),Z4455,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,(R Z5473 u22 22),Z1330,Z1330⟩,⟨Z2214,Z6840,Z2214,Z2214⟩,⟨Z3074,(R Z7525 u46 46),Z3074,Z3074⟩⟩,⟨⟨Z605,(R Z5088 u22 22),Z605,Z605⟩,⟨Z1501,Z5613,Z1501,Z1501⟩,⟨Z2558,Z7005,Z2558,Z2558⟩,⟨Z3265,(R (R Z7777 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z783,Z5183,Z783,Z783⟩,⟨(R u24 Z1621 24),Z5843,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2685,(R Z7182 u46 46),Z2685,Z2685⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),Z5400,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1974 37),Z6570,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z478,Z4950,Z478,Z478⟩,⟨(R u27 Z1377 27),(R Z5495 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2386,Z6892,Z2386,Z2386⟩,⟨(R u57 Z3118 57),Z7693,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5106,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1530,Z5691,Z1530,Z1530⟩,⟨Z2593,(R (R Z7021 u44 44) u108 108),Z2593,Z2593⟩,⟨Z3281,(R (R (R Z7797 u44 44) u46 46) u108 108),Z3281,Z3281⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5215 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1734 u38 38),Z5943,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z7258 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z5305,Z924,Z924⟩,⟨Z1822,(R Z6148 u46 46),Z1822,Z1822⟩,⟨(R Z2801 u117 117),(R Z7305 u80 80),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R u24 Z1156 24),(R Z5432 u22 22),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u57 Z2074 57),(R (R Z6639 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2949 57),(R Z7459 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z510,Z5020,Z510,Z510⟩,⟨(R u27 Z1400 27),Z5534,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2455,(R Z6938 u80 80),Z2455,Z2455⟩,⟨Z3193,(R (R Z7734 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z707,Z5136,Z707,Z707⟩,⟨Z1550,Z5747,Z1550,Z1550⟩,⟨Z2649,(R Z7089 u46 46),Z2649,Z2649⟩,⟨Z3313,(R (R Z7827 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z5340,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1867,(R Z6314 u80 80),Z1867,Z1867⟩,⟨(R Z2857 u103 103),(R Z7364 u46 46),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z3868,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5459 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2163,(R Z6733 u80 80),Z2163,Z2163⟩,⟨(R u121 Z2981 121),(R (R Z7475 u46 46) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z5072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z5582,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z6990,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3245,(R Z7757 u46 46),Z3245,Z3245⟩⟩,⟨⟨Z761,Z5165,Z761,Z761⟩,⟨(R u91 Z1585 91),Z5782,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2665,Z7150,Z2665,Z2665⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1008 24),Z5369,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z6541 u44 44) u108 108),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨Z2880,(R Z7384 u46 46),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5480 u22 22),Z1350,Z1350⟩,⟨Z2222,Z6848,Z2222,Z2222⟩,⟨Z3089,(R (R Z7539 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5092 u22 22),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1507,Z5636,Z1507,Z1507⟩,⟨Z2563,(R (R Z7009 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3269,(R (R Z7781 u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z790,Z5189,Z790,Z790⟩,⟨Z1636,Z5850,Z1636,Z1636⟩,⟨Z2691,(R (R (R Z7195 u44 44) u80 80) u108 108),Z2691,Z2691⟩,Z3446⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5404,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2032 u38 38),(R (R Z6576 u44 44) u108 108),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2929 57),(R Z7442 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,(R Z4959 u22 22),Z486,Z486⟩,⟨(R u91 Z1381 91),(R Z5504 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2394,Z6896,Z2394,Z2394⟩,⟨(R u121 Z3138 121),Z7700,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨Z1534,Z5704,Z1534,Z1534⟩,⟨Z2615,(R Z7025 u46 46),Z2615,Z2615⟩,⟨Z3291,(R (R Z7801 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R Z878 u85 85),(R Z5220 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1762 u97 97),Z5990,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2753,(R (R (R Z7272 u44 44) u46 46) u108 108),Z2753,Z2753⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z5313 u22 22),Z929,Z929⟩,⟨Z1830,(R (R Z6205 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2815,Z7343,Z2815,Z2815⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3839,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1193,(R Z5443 u22 22),Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R (R Z6645 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R Z7463 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),Z5041,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),Z5540,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2463,(R Z6942 u80 80),Z2463,Z2463⟩,⟨Z3199,(R (R Z7741 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z719 u80 80),Z5142,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1554 27),Z5751,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2653,Z7129,Z2653,Z2653⟩,⟨Z3318,(R (R Z7831 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z5349,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z6338 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u24 Z2863 24),(R (R Z7370 u44 44) u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u72 Z383 72),Z3876,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5463 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2168,(R (R (R Z6786 u44 44) u80 80) u108 108),Z2168,Z2168⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7483 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z566,Z5077,Z566,Z566⟩,⟨Z1470,Z5591,Z1470,Z1470⟩,⟨Z2542,(R Z6995 u46 46),Z2542,Z2542⟩,⟨Z3252,Z7766,Z3252,Z3252⟩⟩,⟨⟨Z768,Z5175,Z768,Z768⟩,⟨(R u91 Z1592 91),Z5786,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2673,(R (R Z7155 u44 44) u108 108),Z2673,Z2673⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5375,Z1025,Z1025⟩,⟨(R u37 Z1960 37),(R Z6545 u46 46),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2891,Z7392,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z447 65),(R Z4922 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R Z5487 u22 22),Z1354,Z1354⟩,⟨(R u37 Z2294 37),(R (R Z6856 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3100,(R (R Z7549 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z628,(R Z5096 u22 22),Z628,Z628⟩,⟨Z1516,Z5655,Z1516,Z1516⟩,⟨Z2583,Z7013,Z2583,Z2583⟩,⟨Z3273,(R Z7785 u46 46),Z3273,Z3273⟩⟩,⟨⟨(R Z799 u8 8),(R Z5193 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5854,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2696,Z7238,Z2696,Z2696⟩,Z3475⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3810,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1140,Z5409,Z1140,Z1140⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6580 u46 46),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7447 u46 46) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z495,Z4968,Z495,Z495⟩,⟨(R u91 Z1385 91),(R Z5508 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R (R Z6910 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3160,Z7704,Z3160,Z3160⟩⟩,⟨⟨Z676,Z5114,Z676,Z676⟩,⟨Z1538,Z5711,Z1538,Z1538⟩,⟨Z2626,Z7044,Z2626,Z2626⟩,⟨Z3297,Z7811,Z3297,Z3297⟩⟩,⟨⟨(R Z906 u22 22),Z5236,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1788,(R (R Z6074 u44 44) u108 108),Z1788,Z1788⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7277 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z5264,Z913,Z913⟩,⟨(R (R Z1813 u97 97) u103 103),Z6114,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2792,(R Z7297 u80 80),Z2792,Z2792⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨(R Z1147 u88 88),Z5416,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 (R u72 Z2053 72) 102),(R (R Z6604 u44 44) u108 108),(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,⟨(R u121 Z2940 121),(R Z7452 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z500,Z5003,Z500,Z500⟩,⟨(R u91 Z1391 91),Z5519,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6925 u44 44) u108 108),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨(R Z3181 u46 46),(R (R Z7715 u44 44) u108 108),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z685,Z5123,Z685,Z685⟩,⟨Z1543,Z5716,Z1543,Z1543⟩,⟨Z2639,(R Z7073 u80 80),Z2639,Z2639⟩,⟨Z3305,(R (R (R Z7820 u44 44) u46 46) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R Z5321 u22 22),Z934,Z934⟩,⟨Z1848,Z6254,Z1848,Z1848⟩,⟨Z2837,Z7353,Z2837,Z2837⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨(R u24 Z1208 24),(R Z5451 u22 22),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6660 u46 46),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7468 u44 44) u46 46) u80 80) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z5055,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z5547,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6950,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3208,(R (R Z7750 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z724,Z5151,Z724,Z724⟩,⟨(R u27 Z1565 27),Z5773,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2658,(R Z7139 u46 46),Z2658,Z2658⟩,⟨Z3337,(R Z7840 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨Z989,Z5360,Z989,Z989⟩,⟨(R u102 (R u101 Z1933 101) 102),(R Z6380 u46 46),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R u24 Z2872 24),Z7376,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3883,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1324,(R Z5470 u22 22),Z1324,Z1324⟩,⟨(R Z2195 u44 44),(R Z6833 u46 46),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7512,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),Z5084,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5604,Z1496,Z1496⟩,⟨Z2553,(R (R Z7002 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3262,Z7774,Z3262,Z3262⟩⟩,⟨⟨Z778,Z5180,Z778,Z778⟩,⟨(R u24 Z1608 24),Z5800,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2682,(R Z7162 u46 46),Z2682,Z2682⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z5380,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1971 37),Z6556,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2902,(R Z7408 u80 80),Z2902,Z2902⟩⟩,⟨⟨Z471,Z4941,Z471,Z471⟩,⟨(R u27 Z1371 27),(R Z5492 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2378 u109 109),(R (R Z6867 u44 44) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R u57 Z3111 57),Z7688,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z647,(R Z5101 u22 22),Z647,Z647⟩,⟨Z1527,Z5662,Z1527,Z1527⟩,⟨Z2590,(R (R Z7018 u44 44) u108 108),Z2590,Z2590⟩,⟨Z3278,Z7793,Z3278,Z3278⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5212 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨(R u37 Z2706 37),(R Z7251 u46 46),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,Z5273,Z920,Z920⟩,⟨Z1818,(R Z6145 u46 46),Z1818,Z1818⟩,⟨(R u102 Z2796 102),(R (R Z7301 u46 46) u80 80),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u72 Z185 72),Z3824,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5427 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u72 Z2057 72),(R (R (R Z6632 u44 44) u46 46) u108 108),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2945 121),(R Z7456 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z507,Z5011,Z507,Z507⟩,⟨(R u27 Z1397 27),Z5530,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,(R Z6935 u80 80),Z2443,Z2443⟩,⟨Z3186,(R Z7719 u46 46),Z3186,Z3186⟩⟩,⟨⟨Z703,Z5128,Z703,Z703⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨Z2646,(R Z7078 u80 80),Z2646,Z2646⟩,⟨Z3310,(R (R Z7824 u44 44) u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z5330,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1860,(R Z6294 u80 80),Z1860,Z1860⟩,⟨(R (R Z2853 u103 103) u117 117),Z7358,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3863,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R Z5455 u22 22),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨Z2150,Z6722,Z2150,Z2150⟩,⟨(R u121 Z2978 121),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z5062,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z5568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,Z6983,Z2488,Z2488⟩,⟨Z3233,(R Z7754 u46 46),Z3233,Z3233⟩⟩,⟨⟨Z733,Z5155,Z733,Z733⟩,⟨(R u27 Z1572 27),Z5778,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2662,Z7147,Z2662,Z2662⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),Z5365,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6498,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨(R u24 Z2877 24),(R (R Z7380 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z415 1),Z4587,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1331,(R Z5477 u22 22),Z1331,Z1331⟩,⟨(R Z2219 u108 108),(R (R Z6841 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7532 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z612 u80 80),(R Z5089 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1503,Z5615,Z1503,Z1503⟩,⟨Z2559,Z7006,Z2559,Z2559⟩,⟨Z3266,(R (R Z7778 u44 44) u108 108),Z3266,Z3266⟩⟩,⟨⟨Z784,Z5184,Z784,Z784⟩,⟨(R u24 Z1623 24),Z5847,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2687,(R Z7192 u80 80),Z2687,Z2687⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨(R Z1041 u88 88),Z5401,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2011,(R (R Z6573 u44 44) u108 108),Z2011,Z2011⟩,⟨(R u57 Z2917 57),(R (R Z7438 u46 46) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z481,(R Z4952 u22 22),Z481,Z481⟩,⟨(R u91 Z1378 91),(R Z5496 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z6893,Z2388,Z2388⟩,⟨(R u57 Z3123 57),Z7697,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5107,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1531,Z5694,Z1531,Z1531⟩,⟨Z2594,(R Z7022 u46 46),Z2594,Z2594⟩,⟨Z3282,(R (R Z7798 u44 44) u108 108),Z3282,Z3282⟩⟩,⟨⟨(R u65 Z859 65),(R Z5216 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1735 u38 38),Z5966,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7259 u46 46),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5308,Z926,Z926⟩,⟨Z1824,Z6158,Z1824,Z1824⟩,⟨Z2806,(R Z7306 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u24 Z1157 24),(R Z5434 u22 22),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u57 Z2076 57),(R (R Z6640 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2950 57),(R Z7460 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,Z5038,Z511,Z511⟩,⟨(R u27 Z1401 27),Z5536,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3195,Z7737,Z3195,Z3195⟩⟩,⟨⟨Z714,Z5138,Z714,Z714⟩,⟨Z1551,Z5748,Z1551,Z1551⟩,⟨Z2650,Z7119,Z2650,Z2650⟩,⟨Z3314,(R (R Z7828 u44 44) u108 108),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),Z5341,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1869 u108 108),(R (R Z6325 u46 46) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7366,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u72 Z334 72),Z3873,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5460 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2164 u108 108),(R Z6742 u46 46),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z7476 u46 46) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z5073 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1457,Z5584,Z1457,Z1457⟩,⟨(R u121 Z2529 121),Z6992,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3246,(R Z7758 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z763,Z5171,Z763,Z763⟩,⟨(R u91 Z1586 91),Z5783,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2666,Z7151,Z2666,Z2666⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1013,Z5370,Z1013,Z1013⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z6542 u44 44) u108 108),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨Z2886,(R Z7385 u46 46),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z4910,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R Z5481 u22 22),Z1351,Z1351⟩,⟨(R u37 Z2287 37),(R (R Z6849 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3093,(R (R (R Z7546 u44 44) u46 46) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5093 u22 22),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1510,Z5639,Z1510,Z1510⟩,⟨Z2565,(R Z7010 u46 46),Z2565,Z2565⟩,⟨Z3270,(R Z7782 u46 46),Z3270,Z3270⟩⟩,⟨⟨Z793,Z5190,Z793,Z793⟩,⟨Z1645,Z5851,Z1645,Z1645⟩,⟨Z2693,(R (R Z7196 u46 46) u80 80),Z2693,Z2693⟩,Z3452⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3791,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5405,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6577 u46 46),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),(R Z7444 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z488,(R Z4962 u22 22),Z488,Z488⟩,⟨(R u91 Z1382 91),(R Z5505 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,Z6907,Z2398,Z2398⟩,⟨(R u121 Z3144 121),Z7701,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z672,Z5111,Z672,Z672⟩,⟨Z1535,Z5708,Z1535,Z1535⟩,⟨Z2616,(R Z7026 u46 46),Z2616,Z2616⟩,⟨Z3293,(R (R Z7802 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z883,(R Z5221 u22 22),Z883,Z883⟩,⟨Z1765,Z6061,Z1765,Z1765⟩,⟨Z2754,(R (R Z7274 u44 44) u108 108),Z2754,Z2754⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z5315 u22 22),Z930,Z930⟩,⟨Z1831,(R (R Z6207 u44 44) u108 108),Z1831,Z1831⟩,⟨Z2824,Z7344,Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3840,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1194,(R Z5445 u22 22),Z1194,Z1194⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6646 u44 44) u108 108),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2954 57),(R Z7464 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z528 27),Z5051,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1422 91),Z5541,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2464,(R Z6943 u80 80),Z2464,Z2464⟩,⟨Z3200,(R Z7742 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R Z720 u80 80),Z5144,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1558 27),Z5760,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2654,(R (R Z7130 u44 44) u108 108),Z2654,Z2654⟩,⟨Z3319,(R (R Z7832 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z979 91),Z5350,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z6358,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u24 Z2866 24),(R Z7371 u46 46),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u72 Z386 72),Z3879,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5465 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2169 u108 108),(R (R Z6787 u46 46) u80 80),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7484 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z570,Z5078,Z570,Z570⟩,⟨Z1477,Z5598,Z1477,Z1477⟩,⟨Z2547,Z6996,Z2547,Z2547⟩,⟨Z3257,(R (R Z7769 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z770,Z5176,Z770,Z770⟩,⟨(R u91 Z1596 91),Z5787,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2674,(R (R Z7156 u44 44) u108 108),Z2674,Z2674⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,Z5376,Z1029,Z1029⟩,⟨(R u37 Z1961 37),(R Z6546 u46 46),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2893,Z7394,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z450 65),Z4926,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R Z5488 u22 22),Z1355,Z1355⟩,⟨(R u37 Z2296 37),Z6859,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),(R (R Z7550 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),(R Z5097 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1519,Z5656,Z1519,Z1519⟩,⟨Z2585,Z7014,Z2585,Z2585⟩,⟨Z3274,(R Z7786 u46 46),Z3274,Z3274⟩⟩,⟨⟨(R Z801 u8 8),Z5197,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5857,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2697,Z7239,Z2697,Z2697⟩,Z3489⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3811,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1141,Z5412,Z1141,Z1141⟩,⟨(R u102 Z2048 102),Z6590,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨(R u121 Z2934 121),(R Z7448 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z496,Z4969,Z496,Z496⟩,⟨(R u91 Z1387 91),Z5509,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z6911 u46 46),Z2414,Z2414⟩,⟨Z3167,(R (R Z7705 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z677,Z5115,Z677,Z677⟩,⟨Z1539,Z5712,Z1539,Z1539⟩,⟨Z2627,(R Z7047 u46 46),Z2627,Z2627⟩,⟨Z3299,Z7815,Z3299,Z3299⟩⟩,⟨⟨(R Z908 u22 22),Z5247,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1789,(R (R Z6075 u44 44) u108 108),Z1789,Z1789⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7279 u46 46),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z914,Z5265,Z914,Z914⟩,⟨(R (R Z1814 u97 97) u103 103),Z6126,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u102 Z2793 102),(R Z7298 u80 80),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u72 Z178 72),Z3818,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1148,Z5417,Z1148,Z1148⟩,⟨Z2054,(R (R (R Z6629 u44 44) u46 46) u108 108),Z2054,Z2054⟩,⟨(R u121 Z2942 121),(R Z7453 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z501,Z5005,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5521,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6926 u46 46),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨(R Z3182 u46 46),(R (R Z7716 u44 44) u108 108),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z688,Z5124,Z688,Z688⟩,⟨Z1544,Z5733,Z1544,Z1544⟩,⟨Z2642,(R Z7074 u80 80),Z2642,Z2642⟩,⟨Z3306,(R (R (R Z7821 u44 44) u46 46) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5323 u22 22),Z935,Z935⟩,⟨Z1850,Z6255,Z1850,Z1850⟩,⟨Z2839,Z7354,Z2839,Z2839⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3860,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1210 24),(R Z5452 u22 22),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z6664 u46 46),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2975 121),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z5056,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5548,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2485 u80 80),(R (R Z6952 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3209,(R (R Z7751 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z726,Z5152,Z726,Z726⟩,⟨(R u27 Z1566 27),Z5774,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2659,Z7140,Z2659,Z2659⟩,⟨Z3339,(R Z7841 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R u24 Z995 24),Z5361,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6388,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2873,(R (R (R Z7377 u44 44) u46 46) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3884,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1328,(R Z5471 u22 22),Z1328,Z1328⟩,⟨Z2207,Z6835,Z2207,Z2207⟩,⟨Z3052,(R Z7516 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u44 44),Z5085,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u85 85),Z5606,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2554,(R Z7003 u46 46),Z2554,Z2554⟩,⟨Z3263,Z7775,Z3263,Z3263⟩⟩,⟨⟨Z780,Z5181,Z780,Z780⟩,⟨(R u24 Z1614 24),Z5812,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2683,Z7167,Z2683,Z2683⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z5381,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1972 37),Z6558,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2909 u88 88),(R Z7434 u80 80),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z472,Z4945,Z472,Z472⟩,⟨(R u27 Z1372 27),(R Z5493 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2382,(R Z6872 u46 46),Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R (R Z7690 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z5104,Z656,Z656⟩,⟨Z1528,Z5670,Z1528,Z1528⟩,⟨Z2591,(R (R Z7019 u44 44) u108 108),Z2591,Z2591⟩,⟨Z3279,Z7794,Z3279,Z3279⟩⟩,⟨⟨(R u1 Z840 1),(R Z5213 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1726,Z5870,Z1726,Z1726⟩,⟨(R u37 Z2708 37),Z7253,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z5276,Z921,Z921⟩,⟨Z1819,(R Z6146 u46 46),Z1819,Z1819⟩,⟨(R u102 Z2798 102),(R Z7303 u80 80),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u72 Z186 72),Z3825,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5428 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u57 Z2067 57),(R (R Z6637 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R Z7457 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z508,Z5014,Z508,Z508⟩,⟨(R u27 Z1398 27),Z5532,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,(R Z6936 u80 80),Z2444,Z2444⟩,⟨Z3187,(R Z7721 u46 46),Z3187,Z3187⟩⟩,⟨⟨Z704,Z5131,Z704,Z704⟩,⟨Z1548,Z5737,Z1548,Z1548⟩,⟨Z2647,(R Z7079 u80 80),Z2647,Z2647⟩,⟨Z3311,(R (R Z7825 u44 44) u108 108),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z5333,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1865 u108 108),(R Z6306 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7362,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R Z326 u5 5),Z3864,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5456 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨Z2152,(R (R Z6724 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2979 121),(R (R (R Z7473 u44 44) u80 80) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),Z5065,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5569,Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R (R Z6985 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,(R Z7755 u46 46),Z3234,Z3234⟩⟩,⟨⟨Z734,Z5156,Z734,Z734⟩,⟨(R u91 Z1580 91),Z5779,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2663,Z7148,Z2663,Z2663⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1006 24),Z5366,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6534,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R u24 Z2878 24),(R (R Z7381 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z417 1),Z4904,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1344,(R Z5478 u22 22),Z1344,Z1344⟩,⟨(R Z2220 u108 108),(R Z6842 u46 46),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3076 u44 44),(R Z7533 u46 46),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5090 u22 22),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1504,Z5616,Z1504,Z1504⟩,⟨Z2560,Z7007,Z2560,Z2560⟩,⟨Z3267,(R (R Z7779 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z787,Z5187,Z787,Z787⟩,⟨(R u24 Z1626 24),Z5848,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2688,(R Z7193 u80 80),Z2688,Z2688⟩,Z3441⟩⟩,⟨⟨⟨Z149,Z3784,Z149,Z149⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5402,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2016,(R (R Z6574 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u57 Z2924 57),(R Z7440 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z484,(R Z4955 u22 22),Z484,Z484⟩,⟨(R u91 Z1379 91),(R Z5500 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R (R Z6894 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u57 Z3124 57),(R (R Z7698 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5108,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1532,Z5702,Z1532,Z1532⟩,⟨Z2597,(R Z7023 u46 46),Z2597,Z2597⟩,⟨Z3283,(R (R Z7799 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),(R Z5218 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1737 u38 38),(R Z5970 u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7262,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5309,Z927,Z927⟩,⟨Z1825,Z6190,Z1825,Z1825⟩,⟨Z2811,Z7310,Z2811,Z2811⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3835,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1158 24),(R Z5439 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2093 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z5039,Z512,Z512⟩,⟨(R u27 Z1402 27),Z5538,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z6940 u46 46) u80 80),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3197,Z7738,Z3197,Z3197⟩⟩,⟨⟨Z716,Z5139,Z716,Z716⟩,⟨Z1552,Z5749,Z1552,Z1552⟩,⟨Z2651,(R (R Z7121 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3315,(R (R Z7829 u44 44) u108 108),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z5346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1870 u108 108),(R (R Z6328 u46 46) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2859,Z7367,Z2859,Z2859⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3874,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5461 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2165 u108 108),Z6770,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7477 u46 46) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z560,Z5074,Z560,Z560⟩,⟨(R u21 Z1461 21),Z5587,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6993,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3247,Z7763,Z3247,Z3247⟩⟩,⟨⟨Z764,Z5172,Z764,Z764⟩,⟨(R u91 Z1590 91),Z5784,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2667,(R (R (R Z7152 u44 44) u46 46) u108 108),Z2667,Z2667⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1018,Z5371,Z1018,Z1018⟩,⟨(R u102 Z1957 102),(R (R Z6543 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2887,(R Z7386 u46 46),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z441 65),Z4914,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R Z5484 u22 22),Z1352,Z1352⟩,⟨(R u37 Z2290 37),Z6852,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3096,(R (R Z7547 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z618,(R Z5094 u22 22),Z618,Z618⟩,⟨Z1512,Z5647,Z1512,Z1512⟩,⟨Z2574,Z7011,Z2574,Z2574⟩,⟨Z3271,(R Z7783 u46 46),Z3271,Z3271⟩⟩,⟨⟨Z796,Z5191,Z796,Z796⟩,⟨(R (R Z1653 u80 80) u88 88),Z5852,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2694,Z7205,Z2694,Z2694⟩,Z3470⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3794,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1138,Z5406,Z1138,Z1138⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6578 u46 46),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R Z7445 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z489,(R Z4963 u22 22),Z489,Z489⟩,⟨(R u91 Z1383 91),(R Z5506 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,⟨(R (R Z3155 u109 109) u117 117),Z7702,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z673,Z5112,Z673,Z673⟩,⟨Z1536,Z5709,Z1536,Z1536⟩,⟨Z2618,Z7027,Z2618,Z2618⟩,⟨Z3294,(R Z7807 u46 46),Z3294,Z3294⟩⟩,⟨⟨Z898,Z5224,Z898,Z898⟩,⟨Z1786,Z6063,Z1786,Z1786⟩,⟨Z2758,(R (R Z7275 u44 44) u108 108),Z2758,Z2758⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R Z5316 u22 22),Z931,Z931⟩,⟨Z1834,(R Z6234 u80 80),Z1834,Z1834⟩,⟨Z2827,(R Z7347 u46 46),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z285 72),Z3841,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5447 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2117,(R (R Z6647 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R Z7465 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),Z5052,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z5544,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,(R Z6944 u80 80),Z2469,Z2469⟩,⟨Z3202,Z7744,Z3202,Z3202⟩⟩,⟨⟨(R Z721 u80 80),Z5145,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),Z5770,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2655,(R Z7131 u46 46),Z2655,Z2655⟩,⟨Z3322,(R Z7837 u46 46),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z5352,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6362,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u24 Z2868 24),Z7373,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u72 Z392 72),Z3880,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5466 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R Z6800 u46 46),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7485 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z576,Z5081,Z576,Z576⟩,⟨Z1483,Z5599,Z1483,Z1483⟩,⟨Z2548,Z6997,Z2548,Z2548⟩,⟨Z3258,(R Z7770 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R Z771 u80 80),Z5177,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1597 91),Z5788,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2675,(R Z7159 u46 46),Z2675,Z2675⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,Z5377,Z1030,Z1030⟩,⟨(R u37 Z1962 37),(R Z6547 u46 46),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2896,(R Z7401 u80 80),Z2896,Z2896⟩⟩,⟨⟨Z455,Z4927,Z455,Z455⟩,⟨Z1356,(R Z5489 u22 22),Z1356,Z1356⟩,⟨(R Z2299 u46 46),(R (R (R Z6863 u44 44) u46 46) u108 108),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3102 u108 108),(R (R Z7551 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z640 u5 5),(R Z5098 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1521 u22 22),Z5657,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2586,Z7015,Z2586,Z2586⟩,⟨Z3275,Z7787,Z3275,Z3275⟩⟩,⟨⟨(R Z802 u8 8),Z5198,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5858,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2698,(R (R Z7241 u44 44) u108 108),Z2698,Z2698⟩,Z3491⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3813,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5413,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u102 (R u72 Z2050 72) 102),(R (R Z6601 u44 44) u108 108),(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,⟨(R u121 Z2936 121),(R Z7449 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z497,Z4980,Z497,Z497⟩,⟨(R u91 Z1388 91),Z5510,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6922,Z2415,Z2415⟩,⟨Z3169,(R (R (R Z7712 u44 44) u46 46) u108 108),Z3169,Z3169⟩⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨Z1540,Z5713,Z1540,Z1540⟩,⟨Z2630,Z7059,Z2630,Z2630⟩,⟨Z3300,Z7817,Z3300,Z3300⟩⟩,⟨⟨(R Z909 u22 22),Z5258,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1799,(R (R Z6076 u44 44) u108 108),Z1799,Z1799⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7280 u46 46),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,Z5267,Z916,Z916⟩,⟨(R Z1815 u97 97),Z6130,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2794,(R Z7299 u80 80),Z2794,Z2794⟩⟩,⟨⟨Z181,Z3820,Z181,Z181⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5420 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u72 Z2055 72),(R (R (R Z6630 u44 44) u46 46) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2943 121),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z505,Z5008,Z505,Z505⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨(R (R Z2434 u103 103) u109 109),Z6929,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨(R Z3183 u46 46),(R (R Z7717 u44 44) u108 108),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),Z5125,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1545,Z5734,Z1545,Z1545⟩,⟨Z2644,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2644,Z2644⟩,⟨Z3308,(R (R (R Z7822 u44 44) u46 46) u108 108),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R Z5325 u22 22),Z936,Z936⟩,⟨Z1851,Z6258,Z1851,Z1851⟩,⟨Z2841,(R (R Z7355 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3861,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1219 24),(R Z5453 u22 22),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6665 u46 46),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z5058 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z5549,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6953 u46 46),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3210,(R (R Z7752 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z728,Z5153,Z728,Z728⟩,⟨(R u27 Z1570 27),Z5775,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2660,Z7142,Z2660,Z2660⟩,⟨Z3341,(R Z7842 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),Z5363,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6390,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R u24 Z2874 24),(R (R Z7378 u44 44) u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4355 u22 22),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1329,(R Z5472 u22 22),Z1329,Z1329⟩,⟨Z2211,Z6839,Z2211,Z2211⟩,⟨(R Z3073 u44 44),(R (R Z7524 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z593,Z5087,Z593,Z593⟩,⟨Z1500,Z5610,Z1500,Z1500⟩,⟨Z2557,Z7004,Z2557,Z2557⟩,⟨Z3264,(R (R (R Z7776 u44 44) u46 46) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z781,Z5182,Z781,Z781⟩,⟨(R u24 Z1620 24),Z5819,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2684,(R (R Z7181 u44 44) u108 108),Z2684,Z2684⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z5399,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1973 37),Z6562,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2911 u88 88),(R Z7435 u80 80),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z475,Z4949,Z475,Z475⟩,⟨(R u27 Z1374 27),(R Z5494 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2385,(R Z6873 u46 46),Z2385,Z2385⟩,⟨(R u57 Z3117 57),(R Z7691 u46 46),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z665 u69 69),Z5105,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z5671,Z1529,Z1529⟩,⟨Z2592,(R (R Z7020 u44 44) u108 108),Z2592,Z2592⟩,⟨Z3280,Z7795,Z3280,Z3280⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5214 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1733 u38 38),Z5871,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7257,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,Z5294,Z922,Z922⟩,⟨Z1821,(R Z6147 u46 46),Z1821,Z1821⟩,⟨(R u102 Z2799 102),(R Z7304 u80 80),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z187,Z3829,Z187,Z187⟩,⟨(R u24 Z1155 24),(R Z5431 u22 22),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u57 Z2070 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R Z7458 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z509,Z5017,Z509,Z509⟩,⟨(R u27 Z1399 27),Z5533,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,(R Z6937 u80 80),Z2445,Z2445⟩,⟨Z3188,Z7733,Z3188,Z3188⟩⟩,⟨⟨Z706,Z5134,Z706,Z706⟩,⟨Z1549,Z5739,Z1549,Z1549⟩,⟨Z2648,(R Z7081 u80 80),Z2648,Z2648⟩,⟨Z3312,(R (R Z7826 u44 44) u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z964 91),Z5334,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1866 u108 108),(R Z6310 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R Z7363 u44 44) u108 108),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u72 Z331 72),Z3866,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1254,(R Z5457 u22 22),Z1254,Z1254⟩,⟨Z2162,(R Z6725 u46 46),Z2162,Z2162⟩,⟨(R u121 Z2980 121),(R (R Z7474 u46 46) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5066,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R Z6986 u46 46),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,(R Z7756 u46 46),Z3239,Z3239⟩⟩,⟨⟨Z739,Z5159,Z739,Z739⟩,⟨(R u91 Z1584 91),Z5780,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2664,Z7149,Z2664,Z2664⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1007 24),Z5367,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6536,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R u24 Z2879 24),(R Z7383 u46 46),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4906 u22 22),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1347,(R Z5479 u22 22),Z1347,Z1347⟩,⟨(R Z2221 u108 108),Z6844,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3077 u44 44),Z7536,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5091 u22 22),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1506,Z5634,Z1506,Z1506⟩,⟨Z2561,Z7008,Z2561,Z2561⟩,⟨Z3268,(R (R Z7780 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z789,Z5188,Z789,Z789⟩,⟨Z1629,Z5849,Z1629,Z1629⟩,⟨Z2690,(R Z7194 u80 80),Z2690,Z2690⟩,Z3443⟩⟩,⟨⟨⟨Z157,Z3786,Z157,Z157⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5403,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2019,(R (R Z6575 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u57 Z2926 57),(R Z7441 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z485,(R Z4956 u22 22),Z485,Z485⟩,⟨(R u91 Z1380 91),(R Z5503 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R Z6895 u46 46),Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R Z7699 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5109,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1533,Z5703,Z1533,Z1533⟩,⟨Z2604,(R Z7024 u46 46),Z2604,Z2604⟩,⟨Z3284,(R (R Z7800 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z872 65),(R Z5219 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1752,Z5986,Z1752,Z1752⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7265 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z5312,Z928,Z928⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨Z2813,(R Z7314 u46 46),Z2813,Z2813⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3837,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),(R Z5441 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2100 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z7462 u46 46) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z5040,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5539,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2461 u44 44) u46 46),(R Z6941 u80 80),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3198,Z7740,Z3198,Z3198⟩⟩,⟨⟨(R Z718 u80 80),Z5141,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨Z2652,(R Z7122 u46 46),Z2652,Z2652⟩,⟨Z3316,(R (R Z7830 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z5348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1878 37),(R Z6333 u80 80),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2862,Z7368,Z2862,Z2862⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5462 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2167 u108 108),(R Z6784 u80 80),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7478 u46 46) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z565,Z5076,Z565,Z565⟩,⟨(R u21 Z1467 21),Z5588,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2541,(R (R Z6994 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3251,Z7765,Z3251,Z3251⟩⟩,⟨⟨Z765,Z5174,Z765,Z765⟩,⟨(R u91 Z1591 91),Z5785,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2670,(R (R Z7153 u44 44) u108 108),Z2670,Z2670⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1019,Z5372,Z1019,Z1019⟩,⟨(R u37 Z1959 37),(R (R Z6544 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2890,(R Z7387 u46 46),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z443 65),Z4917,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,(R Z5485 u22 22),Z1353,Z1353⟩,⟨(R u37 Z2291 37),Z6853,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),(R (R Z7548 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z621,(R Z5095 u22 22),Z621,Z621⟩,⟨Z1513,Z5653,Z1513,Z1513⟩,⟨Z2580,Z7012,Z2580,Z2580⟩,⟨Z3272,(R Z7784 u46 46),Z3272,Z3272⟩⟩,⟨⟨(R Z798 u8 8),Z5192,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1654 u88 88),Z5853,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2695,(R (R Z7208 u44 44) u108 108),Z2695,Z2695⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1139,Z5408,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6579 u46 46),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,(R Z4964 u22 22),Z491,Z491⟩,⟨(R u91 Z1384 91),(R Z5507 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z6909,Z2404,Z2404⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩,⟨⟨Z674,Z5113,Z674,Z674⟩,⟨Z1537,Z5710,Z1537,Z1537⟩,⟨Z2623,Z7034,Z2623,Z2623⟩,⟨Z3296,Z7809,Z3296,Z3296⟩⟩,⟨⟨(R Z905 u22 22),Z5233,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1787,(R (R Z6073 u44 44) u108 108),Z1787,Z1787⟩,⟨Z2764,(R (R Z7276 u44 44) u108 108),Z2764,Z2764⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3603,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z932,(R Z5318 u22 22),Z932,Z932⟩,⟨Z1837,Z6238,Z1837,Z1837⟩,⟨Z2829,Z7350,Z2829,Z2829⟩⟩,⟨⟨(R u72 Z287 72),Z3854,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5448 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2126,(R Z6657 u46 46),Z2126,Z2126⟩,⟨(R u57 Z2956 57),(R Z7466 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z532 27),Z5053,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1424 91),Z5545,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2482 u108 108),(R Z6945 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3205,(R (R (R Z7748 u44 44) u46 46) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z722,Z5146,Z722,Z722⟩,⟨(R u27 Z1560 27),Z5771,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,Z7133,Z2656,Z2656⟩,⟨Z3325,(R Z7838 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z5357,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6366,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u24 Z2869 24),Z7374,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3881,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5467 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6829,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7486 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z577,Z5082,Z577,Z577⟩,⟨(R Z1494 u85 85),Z5601,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2551,Z6999,Z2551,Z2551⟩,⟨Z3259,Z7772,Z3259,Z3259⟩⟩,⟨⟨(R Z773 u80 80),Z5178,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z5798,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2677,(R Z7160 u46 46),Z2677,Z2677⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z5378,Z1031,Z1031⟩,⟨(R u37 Z1969 37),Z6550,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2897,(R (R Z7405 u46 46) u80 80),Z2897,Z2897⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1357,(R Z5490 u22 22),Z1357,Z1357⟩,⟨(R u102 Z2370 102),(R (R Z6865 u44 44) u108 108),(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨(R Z3103 u108 108),(R Z7554 u46 46),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),(R Z5099 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1524 u22 22),Z5659,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2588,(R (R (R Z7016 u44 44) u46 46) u108 108),Z2588,Z2588⟩,⟨Z3276,Z7788,Z3276,Z3276⟩⟩,⟨⟨(R Z803 u8 8),Z5201,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5862,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2699,(R Z7242 u46 46),Z2699,Z2699⟩,Z3495⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3814,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5414,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u102 Z2051 102),(R (R Z6602 u44 44) u108 108),(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨(R u121 Z2937 121),(R Z7450 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z498,Z4991,Z498,Z498⟩,⟨(R u91 Z1389 91),Z5511,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z6923,Z2427,Z2427⟩,⟨Z3173,(R (R Z7713 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z682,Z5117,Z682,Z682⟩,⟨Z1541,Z5714,Z1541,Z1541⟩,⟨Z2632,(R (R Z7061 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3301,(R (R (R Z7818 u44 44) u46 46) u108 108),Z3301,Z3301⟩⟩,⟨⟨Z910,Z5260,Z910,Z910⟩,⟨Z1801,(R Z6080 u46 46),Z1801,Z1801⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7281 u46 46),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26234 ok26234)
