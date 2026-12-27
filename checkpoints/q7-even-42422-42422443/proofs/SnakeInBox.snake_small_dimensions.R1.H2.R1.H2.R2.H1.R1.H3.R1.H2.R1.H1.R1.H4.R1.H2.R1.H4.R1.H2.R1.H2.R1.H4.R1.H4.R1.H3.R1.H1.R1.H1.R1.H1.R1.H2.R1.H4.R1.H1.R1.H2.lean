import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s39756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1693419988130267192) (lf 114362497499206) (lf 57349)) (node (lf 811043) (lf 3219847) (lf 811043) (lf 811043)) (node (lf 4228243487) (lf 8855148809891132719132) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161194654) (lf 122054918258696) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 13355901063) (lf 1148555359906676926) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1134992877333479452) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 9150539909450900865052) (lf 57729796874311) (lf 57729796874311)) (node (lf 13208364209916567371846) (lf 107761669537806) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 46732801122323) (lf 3326235) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583834159) (lf 1116987274916986924) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078771784) (lf 9298113868637915480104) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9150666052579047833768) (lf 8781641052375011262484) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341787) (lf 1144024269602144328) (lf 4228341787) (lf 4228341787)) (node (lf 6376087579) (lf 9298239979323086733370) (lf 6376087579) (lf 6376087579)) (node (lf 8855513644349823500462) (lf 129756331606096) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1138823) (lf 16980599003) (lf 8781695123058330501190) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 702645114081869848) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575929) (lf 9371702679952213475356) (lf 4362575929) (lf 4362575929)) (node (lf 15504023779) (lf 103363488743436) (lf 15504023779) (lf 15504023779))) (node (node (lf 11342651529) (lf 16980385985) (lf 11342651529) (lf 11342651529)) (node (lf 892973) (lf 1008913529518686238) (lf 892973) (lf 892973)) (node (lf 128107132035209) (lf 9150666010240467468316) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071983720075411622) (lf 8191237152325639897102) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190661) (lf 3326251) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 1116999921649516590) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698586323) (lf 7084360466799689891884) (lf 14698586323) (lf 14698586323)) (node (lf 16846282987) (lf 107762474844186) (lf 16846282987) (lf 16846282987))) (node (node (lf 51129237069845) (lf 3277149) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 1026943869671735392) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 9298185950421209350228) (lf 53332555816989) (lf 53332555816989)) (node (lf 132507192107241) (lf 7231970443788607258660) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409392645) (lf 14020088513050138345532) (lf 129757271130206) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1135014318682636312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 7822203199355556839452) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 64328745918533) (lf 7305757406889440149516) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 900827139132686376) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 9298113863140357341214) (lf 1925327) (lf 1925327)) (node (lf 66527500738601) (lf 8117261028144852451348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2080563207) (lf 3506487) (lf 2080563207) (lf 2080563207)) (node (lf 1564857) (lf 1144021519816441908) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 8412670155297269645356) (lf 121510330785989) (lf 121510330785989)) (node (lf 130307900350637) (lf 120957285662756) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 103914386137229) (lf 3457383) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 1144039659006836836) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766813) (lf 78074452492296) (lf 139103053766813) (lf 139103053766813)) (node (lf 1666398940121808978) (lf 127554355527716) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 1105927) (lf 139104664395965) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 878307490923020316) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 8486340029205837201436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134705812644005) (lf 122055186694156) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13959807116) (lf 3211535) (lf 13959807116) (lf 13959807116)) (node (lf 3154436111) (lf 837764098019508268) (lf 3154436111) (lf 3154436111)) (node (lf 7449862223) (lf 7822257249148155150376) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915945) (lf 103364025614356) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1261038683667218452) (lf 3195205) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639529) (lf 1008913531800387648) (lf 8120639529) (lf 8120639529)) (node (lf 1540282755446259734) (lf 8855392014166615818286) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 69826438291535) (lf 120959433146436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10551960982613777399822) (lf 3457393) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139100905971885) (lf 6641602569237720039448) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451359) (lf 90169080578056) (lf 69825364451359) (lf 69825364451359)) (node (lf 7852564565) (lf 8781641074365243818044) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 155655) (lf 16712114409) (lf 8707800060372300988486) (lf 155655)) (node (lf 124255955353763) (lf 3441021) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575599) (lf 6346436651858344083484) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8781695088973470040072) (lf 1843297) (lf 1843297))) (node (node (lf 40133852209159) (lf 17114833089) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279962468488) (lf 774706006654812190) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120437257) (lf 8412724189696705167388) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208364209366475784230) (lf 122055320911886) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 46732801187861) (lf 3440927) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583834153) (lf 1144008872681259052) (lf 7583834153) (lf 7583834153)) (node (lf 1513271053890756680) (lf 8486529186987256873000) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7315742819) (lf 107762474844186) (lf 7315742819) (lf 7315742819))) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 1035944475614822484) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853203) (lf 9298113886230101524552) (lf 14832853203) (lf 14832853203)) (node (lf 1974385) (lf 1900648) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 17114816699) (lf 127557308317776) (lf 1204363)) (node (lf 125905692565667) (lf 878296495538143256) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624304824) (lf 7084324429206577840156) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007331) (lf 1146892) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793297612932) (lf 16175079617) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009357) (lf 1080971123556745246) (lf 4094009357) (lf 4094009357)) (node (lf 1044945627757707400) (lf 9372062967922403770396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 57731273498697) (lf 114358739402766) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670533) (lf 3309873) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 878307492533633076) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 7084387488397454164012) (lf 14698569875) (lf 14698569875)) (node (lf 62129722662957) (lf 108861986488346) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 33537050976269) (lf 3318163) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1080987068958376032) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 9372026969911710318676) (lf 53332555767837) (lf 53332555767837)) (node (lf 132507192074449) (lf 7674737337554715590692) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630683653) (lf 16980598973) (lf 130857722298476) (lf 4630683653)) (node (lf 3154452519) (lf 756690503801831452) (lf 3154452519) (lf 3154452519)) (node (lf 117111478853765) (lf 8486285986010308657180) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280612) (lf 8781496932788888633356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1216014783430647814) (lf 3383707) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103365704188044) (lf 1026913083346157608) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925339) (lf 6641602578033813061672) (lf 1925339) (lf 1925339)) (node (lf 62129453998121) (lf 108861583835156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893319) (lf 3440955) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 121510330671253) (lf 9371900847131911159852) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 846763051944411276) (lf 3195245) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399665309) (lf 1135033563021803622) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053717661) (lf 84671522357256) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056419) (lf 107764756545596) (lf 2056419) (lf 2056419)))) (node (node (node (lf 4764803079) (lf 1720444884832075870) (lf 4764803079) (lf 4764803079)) (node (lf 2751766537) (lf 954870333855924252) (lf 2751766537) (lf 2751766537)) (node (lf 127008023060679) (lf 9371783744745506291740) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 8707854071681992327180) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 131404458745999) (lf 900827139401121836) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 8855301938875533361192) (lf 14966989007) (lf 14966989007)) (node (lf 132506789388457) (lf 8560172037099036901396) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84122774184073) (lf 3342661) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1080971125838446656) (lf 12416622745) (lf 12416622745)) (node (lf 122060220809414) (lf 9298194936729743179822) (lf 122060220809414) (lf 122060220809414)) (node (lf 110620845065368920025317422) (lf 130855037943876) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122606218076303) (lf 3473779) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 9150359763266782461976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664186910) (lf 103363220307976) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16712114405) (lf 108864805060676) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 548883) (lf 8523849851) (lf 127556637229126) (lf 548883)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 7379454319987958022172) (lf 12819325087) (lf 12819325087)) (node (lf 193520556818512) (lf 81373255860236) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205152082650513412) (lf 17114734817) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1342130966160048162) (lf 878300893987373086) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128106595147973) (lf 8486529180390187106332) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777063) (lf 6936714440123032567822) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980840616371656237060) (lf 3309861) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369155863667114024) (lf 900827139535339566) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16174948553) (lf 9150620980841263448104) (lf 16174948553) (lf 16174948553)) (node (lf 8255299691) (lf 127553684439066) (lf 8255299691) (lf 8255299691))) (node (node (lf 6862900449933387776138) (lf 3408215) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451571470490) (lf 1135023667417153620) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846151899) (lf 8855464086054305038408) (lf 16846151899) (lf 16846151899)) (node (lf 62129856913489) (lf 129757136912476) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597587) (lf 2072701) (lf 8707908152260916215888) (lf 1597587)) (node (lf 125906229469349) (lf 878307490654584856) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 8412490002516081475612) (lf 1614019) (lf 1614019)) (node (lf 57731139264581) (lf 129751768203276) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1155085) (lf 1144052859925168320) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 1144021518340046878) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 7822194193255813709854) (lf 745551) (lf 745551)) (node (lf 62129454243881) (lf 129751902421006) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296204436) (lf 963877534721294388) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 46734814781461) (lf 9150422824656682041388) (lf 46734814781461) (lf 46734814781461)) (node (lf 13429734148749317144620) (lf 129752707727386) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10478164998020038606868) (lf 3514795) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221912093) (lf 1035953267949748324) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839366271999406669852) (lf 9150666049822886068324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16175177937) (lf 8781541981979301953572) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 11074084997) (lf 16980549869) (lf 8781713149551467921500) (lf 11074084997)) (node (lf 11342766243) (lf 878296495806578716) (lf 11342766243) (lf 11342766243)) (node (lf 8412670170696942895236) (lf 9371729701549977747484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 7674737324360576057356) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11745353871) (lf 3326217) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763625100) (lf 1080956277062393896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 8855211866882985787432) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205353373736) (lf 129752305074196) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10671546503) (lf 3350935) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 1035935129162006586) (lf 4362543157) (lf 4362543157)) (node (lf 990909030104334484) (lf 8855464070661142249516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135039063399415980) (lf 120958896275516) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 990895282651824268) (lf 3162479) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100906021021) (lf 1144046259834699888) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 108860778528776) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2007157) (lf 108864268189756) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 17114816751) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 1026906486276390940) (lf 7046766601) (lf 7046766601)) (node (lf 7896134315035445444742) (lf 8412616103305648078876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 8781650055176219508748) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 130854635823246) (lf 963877534184423468) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040714439) (lf 8486403086197690269736) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803273) (lf 114359142055956) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 101165338640532) (lf 3342663) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711688377) (lf 954873085252239432) (lf 16711688377) (lf 16711688377)) (node (lf 999917328870719638) (lf 7084387492795500675124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 132507192058031) (lf 122059079008326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 855771350710796430) (lf 3375481) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 6198817663272125448220) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 107761266884616) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549845) (lf 120959433146436) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1138821) (lf 8523833435) (lf 8781641079862801956934) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 8486258964412544385052) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 84671790792716) (lf 15101321425) (lf 15101321425))) (node (node (lf 92919001325703) (lf 16980582625) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 878307491057238046) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9371972895929856196636) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166999238) (lf 103363622961166) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716799950966136852) (lf 1026916381881040942) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5839167571) (lf 6862972516317008347180) (lf 5839167571) (lf 5839167571)) (node (lf 16040960235) (lf 7674584209669826576410) (lf 16040960235) (lf 16040960235))) (node (node (lf 8043618172539877081226) (lf 3539287) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 1080981571400237142) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 9150666034429723279432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584194665) (lf 130856782774366) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 872488965) (lf 68726792364093) (lf 127558113624156) (lf 872488965)) (node (lf 125906229436549) (lf 1008913529116033048) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 9297933718055750565916) (lf 1613893) (lf 1613893)) (node (lf 64328745951333) (lf 90169349013516) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 1206988891270258692) (lf 3187075) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234829) (lf 878297596123529256) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 9371720695450234617886) (lf 876635) (lf 876635)) (node (lf 66528037642341) (lf 8781650056275731136526) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466967) (lf 1035935128759353396) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 9298023798844391161900) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057873125) (lf 107763145932836) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 121506572230805) (lf 3539301) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 1117018061242564708) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890978005) (lf 9298276037806919712880) (lf 123709890978005) (lf 123709890978005)) (node (lf 958547) (lf 8707800041680603316260) (lf 958547) (lf 958547)))) (node (node (node (lf 13221601413) (lf 16980484285) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 878300893853155356) (lf 11745419427) (lf 11745419427)) (node (lf 56630151028807) (lf 7379535384781250838556) (lf 56630151028807) (lf 56630151028807)) (node (lf 134706081112293) (lf 8781541968785162420236) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14026924173) (lf 3260685) (lf 14026924173) (lf 14026924173)) (node (lf 385039) (lf 1144021519011135528) (lf 385039) (lf 385039)) (node (lf 5436465167) (lf 9150368779262130241576) (lf 5436465167) (lf 5436465167)) (node (lf 128108608659625) (lf 7674584206371291693076) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1253401) (lf 3506497) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 1135014320964337722) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269653250196) (lf 9298239971626505338924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826572574823) (lf 130854501072956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52228882915343) (lf 3309935) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557073053) (lf 1144052856904466556) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 122054918258696) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131061) (lf 122058407919676) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13355786375) (lf 17114718399) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 1080949681804935196) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 9298059818845317169180) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8117234003248553295886) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3162395) (lf 14161240211) (lf 14161240211)) (node (lf 4362461229) (lf 1035922481624170540) (lf 4362461229) (lf 4362461229)) (node (lf 16040714383) (lf 8265096200508301541416) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052579048063176) (lf 129752305074196) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 32437673631771) (lf 3260747) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150449853405299277976) (lf 1035937878545055816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255152219) (lf 9298023806540972556346) (lf 8255152219) (lf 8255152219)) (node (lf 140203773452463) (lf 1704016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552427150) (lf 3473785) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523358271) (lf 6862900449926877265948) (lf 8523358271) (lf 8523358271)) (node (lf 122610245099679) (lf 8560181037701221892104) (lf 122610245099679) (lf 122610245099679)) (node (lf 16443416757) (lf 130855037943876) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 155653) (lf 206716307144760) (lf 8117504250012521594950) (lf 155653)) (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 9150296715071022415900) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161129118) (lf 127552476479496) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 13356032135) (lf 17114833145) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 1135014318951071772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 9298113862040845713436) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208364209916567371814) (lf 108861181181966) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 29139004497941) (lf 3391773) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444841) (lf 1116999921515298860) (lf 4362444841) (lf 4362444841)) (node (lf 1513262256791076936) (lf 9371900844932887904296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9150666052578913616040) (lf 8560289130689348747284) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10404369013426501156891) (lf 3244369) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11585104751533025091610) (lf 963886881576763476) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8255135771) (lf 8855337980866691924032) (lf 8255135771) (lf 8255135771)) (node (lf 9372026984762365821102) (lf 130855843250256) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1204359) (lf 16980598971) (lf 8781713137456840015942) (lf 1204359)) (node (lf 99517145063587) (lf 878287699444989976) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441187619047702584) (lf 6420241642551826022428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15772459235) (lf 107761535320076) (lf 15772459235) (lf 15772459235))) (node (node (lf 13490135177) (lf 16712081633) (lf 13490135177) (lf 13490135177)) (node (lf 4094009381) (lf 1026907585788018718) (lf 4094009381) (lf 4094009381)) (node (lf 1044949476249747652) (lf 9298239962830412316700) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 8560172033800502018062) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 3178801) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 1135014320159031342) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 7822230229749414133804) (lf 14295916691) (lf 14295916691)) (node (lf 1126030764565946594) (lf 8117450182627737239578) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 33537051025421) (lf 3293533) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1026943873429831776) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 8855473099850629562452) (lf 68725718605909) (lf 68725718605909)) (node (lf 16175194349) (lf 103365099356196) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2483134469) (lf 14020088509751603462204) (lf 130856782774366) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 711654512359882780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 7895990175650529263644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 64328745918501) (lf 103363488743436) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 25840603750407) (lf 3326211) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304812884133) (lf 954870334661230632) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 9298194927933650157598) (lf 1695883) (lf 1695883)) (node (lf 57731139051561) (lf 90169885884436) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5838725143) (lf 3522871) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 878307492936286266) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 8855392013067104190508) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127639725) (lf 122056797306916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121506572181645) (lf 3539303) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 1144039662764933220) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218709) (lf 6051171642093026263048) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056437) (lf 129753378816036) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1006706695) (lf 139104127525053) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 900805696709787676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 8855274910680699322396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 127552744914956) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13959807112) (lf 3244303) (lf 13959807112) (lf 13959807112)) (node (lf 4228243471) (lf 878304193461829676) (lf 4228243471) (lf 4228243471)) (node (lf 6375989263) (lf 8855274917277769089064) (lf 6375989263) (lf 6375989263)) (node (lf 128108608430249) (lf 8117414150532183326740) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330428896601853558792) (lf 3227973) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 1026926277485690944) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 9298113871936450363438) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438291503) (lf 122058944790596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960982613777367054) (lf 3482023) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971869) (lf 6862963498122637312024) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364418591) (lf 8117306057544056471560) (lf 69825364418591) (lf 69825364418591)) (node (lf 7852564533) (lf 8707908141265799938108) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 286727) (lf 16712016057) (lf 8781587036667273412678) (lf 286727)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 6420223628153316507676) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051153) (lf 8781713103371979554824) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 40134926082057) (lf 17114800369) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962452104) (lf 878296495940796446) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 8855446047466539712540) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 127552879132686) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83417800140907063963435012) (lf 3490079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369155862459154472) (lf 1144021519279570988) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14027448521) (lf 8855464068462118993960) (lf 14027448521) (lf 14027448521)) (node (lf 8255283307) (lf 114359544709146) (lf 8255283307) (lf 8255283307))) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222637210) (lf 1080980471888609364) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846135515) (lf 8855446071655795523656) (lf 16846135515) (lf 16846135515)) (node (lf 62129856946281) (lf 1933420) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1335435) (lf 16846250171) (lf 129756331606096) (lf 1335435)) (node (lf 125906229436579) (lf 878297595049787416) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 7379472334386467536924) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 120955675049996) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 1144052860462170336) (lf 1155211) (lf 1155211)) (node (lf 7315365933) (lf 1116999920575774750) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249747592) (lf 9372080982320913285148) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 57731273498665) (lf 120955809267726) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3326257) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163456660) (lf 900827139937992756) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8043744303020015894674) (lf 7822257251347178405932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727060930605) (lf 114359544709146) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129237020685) (lf 3375457) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 1117015865977405536) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057693) (lf 9298185957018279116896) (lf 68725987057693) (lf 68725987057693)) (node (lf 16175194321) (lf 108862657576996) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630814725) (lf 139105067180253) (lf 8781650099156684619868) (lf 4630814725)) (node (lf 6912548903) (lf 878294296783290396) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276696404162) (lf 8855220867485170778140) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 107598678058756990325784612) (lf 107761535320076) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1216014783430770703) (lf 3178761) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754989961380) (lf 1026927928699289640) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794187) (lf 6862963506918730334248) (lf 1794187) (lf 1794187)) (node (lf 66527500509225) (lf 1212436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429659287) (lf 3506491) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 1008913531397734458) (lf 1368215) (lf 1368215)) (node (lf 134705007206549) (lf 9371909854331165917228) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127590573) (lf 107764756545596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990878240020267148) (lf 3244397) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100906021045) (lf 1144040762276560998) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135030266232520916) (lf 90169080578056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056403) (lf 8117450201319434911804) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1543626759) (lf 1720444884832075838) (lf 1543626759) (lf 1543626759)) (node (lf 7046766629) (lf 963877533110681628) (lf 7046766629) (lf 7046766629)) (node (lf 127007083520135) (lf 8265006121918684200988) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705543946405) (lf 8781641047976964751372) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 104465350049934) (lf 954857688331354156) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040730831) (lf 9371810772940340330536) (lf 16040730831) (lf 16040730831)) (node (lf 136904835899593) (lf 108861583835156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715094446217) (lf 3162439) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1116999922857476160) (lf 16711622837) (lf 16711622837)) (node (lf 122060220809366) (lf 9298239972726016966702) (lf 122060220809366) (lf 122060220809366)) (node (lf 110621361578709332567638062) (lf 114362497499206) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122608365592731) (lf 3506547) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 9297933715856727310360) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424664121374) (lf 8781496930589865377800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712114389) (lf 8560181070686570725444) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 548899) (lf 8389615723) (lf 129755660517446) (lf 548899)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 7822176177757792567324) (lf 17114325179) (lf 17114325179)) (node (lf 193520556802128) (lf 6936642381429482881036) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9740205152083657170950) (lf 17114734785) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965370924) (lf 837756401438113822) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 8855464061865049227292) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608413863) (lf 7674584203072756809742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 99516071190675) (lf 3326245) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 954870335063883822) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 9298194933431208296488) (lf 16175079633) (lf 16175079633)) (node (lf 909419) (lf 129752707727386) (lf 909419) (lf 909419))) (node (node (lf 8043492070650799079562) (lf 3424599) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451705688218) (lf 1144030866671910996) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967070875) (lf 9150611991234194735176) (lf 14967070875) (lf 14967070875)) (node (lf 7584211049) (lf 130856648556636) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1597603) (lf 68727732019293) (lf 8781695128555888640080) (lf 1597603)) (node (lf 125905424130181) (lf 900827138058944536) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 8486276978811053899804) (lf 1630403) (lf 1630403)) (node (lf 59930162520133) (lf 130851279847436) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 147336437276676) (lf 1144050660901912768) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234853) (lf 774711504212951080) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 7895981169550786134046) (lf 876623) (lf 876623)) (node (lf 66527500755017) (lf 130851414065166) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230220957885309074) (lf 3473717) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 1008913530995081268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327672045637) (lf 9297996777246626889772) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788193594314407980) (lf 130852219371546) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10478164998020038606860) (lf 3375461) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311917) (lf 1035953271707844708) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441861148) (lf 9150666050922397696102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16175145169) (lf 114360215797796) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 13221568645) (lf 16980549853) (lf 8707908159957497610334) (lf 13221568645)) (node (lf 11745435815) (lf 783712106397941788) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276495052932) (lf 6862999529118679597084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497681093) (lf 108861046964236) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 13892837519) (lf 3178765) (lf 13892837519) (lf 13892837519)) (node (lf 1062952877763625100) (lf 1080971124227833896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465223) (lf 9297933724652820332584) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404901) (lf 130851816718356) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429708439) (lf 3375425) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1080971125435793466) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364884) (lf 9150611975841031946284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135037413930598572) (lf 122058407919676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302559) (lf 3211631) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 1135043458626453624) (lf 106115557138605) (lf 106115557138605)) (node (lf 1135030266232471708) (lf 114358336749576) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389599349) (lf 8781541995173441486908) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9597689991) (lf 17114816735) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 1026927927893983260) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486430125394151096454) (lf 8486403079600620503068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 8707908114877520871436) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 1008913530458210348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 8855337967672552390696) (lf 13893165199) (lf 13893165199)) (node (lf 136905372803241) (lf 8117504222524730900500) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 101165338640520) (lf 3162443) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 963880284506996808) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 9297996781644673400884) (lf 1794139) (lf 1794139)) (node (lf 140203907735727) (lf 127556637229126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 999886538786652302) (lf 3408249) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592315) (lf 6346391615862070296604) (lf 4362592315) (lf 4362592315)) (node (lf 123710025097375) (lf 8560172030501967134728) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980549813) (lf 122058944790596) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204357) (lf 8523833403) (lf 8560289158177139441734) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 3539327) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9371810785588751483038) (lf 8855193845887406506012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305041) (lf 6936669403027247153164) (lf 15101305041) (lf 15101305041))) (node (node (lf 110511187370119) (lf 16980582593) (lf 110511187370119) (lf 110511187370119)) (node (lf 368677) (lf 900827138461597726) (lf 368677) (lf 368677)) (node (lf 128107132035269) (lf 8855473069064303984668) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166999206) (lf 8117414147233648443406) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741415444) (lf 1026927929101942830) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6107603027) (lf 7822203208151649861676) (lf 6107603027) (lf 6107603027)) (node (lf 15906726115) (lf 90170288537626) (lf 15906726115) (lf 15906726115))) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1117010368419266646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 7584194641) (lf 129757942218856) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 129757136912476) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1026927927625547800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9371720694350722990108) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 8117306059743079727116) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11610988677) (lf 3195139) (lf 11610988677) (lf 11610988677)) (node (lf 33538124849165) (lf 878300894658461736) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486246157188972610) (lf 9297942726354516951070) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129454227529) (lf 84672327663636) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080579607) (lf 3408183) (lf 2080579607) (lf 2080579607)) (node (lf 516135) (lf 1080971125033140276) (lf 516135) (lf 516135)) (node (lf 12544200348022960848916) (lf 8855337969871575646252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104396091627) (lf 108862657576996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 103914386186381) (lf 3359079) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 1117018065000661092) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 9372081028500401651824) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007715) (lf 8781587017975575740452) (lf 1007715) (lf 1007715)))) (node (node (node (lf 11074183301) (lf 16980353213) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 837755301926486044) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 7822257242551085383708) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 114358605185036) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14026924169) (lf 3293453) (lf 14026924169) (lf 14026924169)) (node (lf 909359) (lf 783720902490964012) (lf 909359) (lf 909359)) (node (lf 6375989319) (lf 9297942731852075089960) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13745439023113) (lf 3522881) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 900827140743299136) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 9298276000423524368428) (lf 1761367) (lf 1761367)) (node (lf 62129856897071) (lf 108864805060676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52228882882575) (lf 3342703) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472877) (lf 6346382606463792283672) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 127552476479496) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389566565) (lf 127555966140476) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10134610055) (lf 17114587327) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 1080971123422527516) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 8265096193911231774748) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616163) (lf 8191020979543525720078) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 945840594210685075) (lf 3195163) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7583686701) (lf 1035935128222482476) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8486457129393218813992) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063144) (lf 130851816718356) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 50031738724379) (lf 3293515) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1080973874818842696) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 8265096210403906191418) (lf 6241869851) (lf 6241869851)) (node (lf 140203773255855) (lf 120960238452816) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 7822131141761518780444) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 114358336749576) (lf 140202699579551) (lf 140202699579551)) (node (lf 9298276040562678857908) (lf 8560280149878373056580) (lf 9298276040562678857908) (lf 9298276040562678857908)))))) (node (node (node (node (node (lf 286725) (lf 1693419988130267192) (lf 8191291226307494019142) (lf 286725)) (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 9297870667660967264284) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918370892693662) (lf 129751499767816) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7305658333200028598407) (lf 17114833137) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 1144021518205829148) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 8265105201110486532124) (lf 57729259986953) (lf 57729259986953)) (node (lf 13208337187768711561254) (lf 1163278) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 46731190542357) (lf 3490077) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583670313) (lf 1135001673426501676) (lf 7583670313) (lf 7583670313)) (node (lf 1513271052884099144) (lf 8855446054063609479208) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1925227) (lf 90170288537626) (lf 1925227) (lf 1925227))) (node (node (lf 10404369013426366930962) (lf 3260753) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001528627387) (lf 1008922877850550356) (lf 138001528627387) (lf 138001528627387)) (node (lf 104576584825608357357961242) (lf 8265096218100487585864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372026984762097385646) (lf 1802332) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1335431) (lf 17114816747) (lf 120960238452816) (lf 1335431)) (node (lf 125905424130211) (lf 878294296514854936) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575613) (lf 6641602571436743295004) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 108861046964236) (lf 15369789603) (lf 15369789603))) (node (node (lf 13490266249) (lf 16712081601) (lf 13490266249) (lf 13490266249)) (node (lf 3020201997) (lf 1026927928028200990) (lf 3020201997) (lf 3020201997)) (node (lf 936859236700815496) (lf 9372026939125384740892) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243941) (lf 108861181181966) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1144021519413788718) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 8855247897879028072492) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 8707745992987516633114) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069837) (lf 3342685) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 1035951072684589152) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 9150666041026793046100) (lf 68725718605853) (lf 68725718605853)) (node (lf 132507192107217) (lf 107763145932836) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630618117) (lf 16980599021) (lf 129757942218856) (lf 4630618117)) (node (lf 8412526040113757855876) (lf 878288799225069596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 8264925057125391384604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930162274341) (lf 8117414146134136815628) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1215997190170861574) (lf 3514795) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130303739076749) (lf 963877533915988008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 9298239963929923944478) (lf 1794243) (lf 1794243)) (node (lf 66528037642313) (lf 103364025614356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268893331) (lf 3359035) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 900827140340645946) (lf 1515671) (lf 1515671)) (node (lf 117112149942421) (lf 9150539918246993887276) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091621) (lf 127554355527716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121508719730837) (lf 3309929) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 1080990367493259366) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 8559928836122088685576) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007267) (lf 130852890460196) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1543577607) (lf 9335178535360133824700) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 900827138327379996) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9150422815860589019164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134706081079493) (lf 129751768203276) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13959790728) (lf 3293455) (lf 13959790728) (lf 13959790728)) (node (lf 7449468943) (lf 864785695783780396) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 9297996775047603634216) (lf 7449731087) (lf 7449731087)) (node (lf 136905372803301) (lf 8781496937186935144468) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1261038683667218440) (lf 3260741) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 1026927930309902400) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 8855446057362144362542) (lf 118211661586583) (lf 118211661586583)) (node (lf 61029808201775) (lf 127556503011396) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 87421577519247) (lf 3359091) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 7084324427007554584600) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664186958) (lf 8191093033839028895752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 7852433461) (lf 8781713131959281877052) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548871) (lf 136905574121656) (lf 120959567364166) (lf 548871)) (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114341567) (lf 6641584557038233780252) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 78074720927756) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740061028098481635332) (lf 17114800353) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3959808045) (lf 783713205909569566) (lf 3959808045) (lf 3959808045)) (node (lf 57729796874249) (lf 9150593952646429409308) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643271) (lf 129751902421006) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980732527781374738436) (lf 3195173) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155863667130412) (lf 878300895061114926) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 132506252353737) (lf 9150611973642008690728) (lf 132506252353737) (lf 132506252353737)) (node (lf 893035) (lf 1261594) (lf 893035) (lf 893035))) (node (node (lf 120407194837147) (lf 3490133) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451705696443) (lf 1117009268907638868) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853147) (lf 9298167929425630068808) (lf 14832853147) (lf 14832853147)) (node (lf 62129856946257) (lf 1949806) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 16846119099) (lf 130855843250256) (lf 1597579)) (node (lf 99517413531813) (lf 878300893584719896) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 7822194192156302082076) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 122055186694156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171595) (lf 1144052860462170304) (lf 1171595) (lf 1171595)) (node (lf 7315234829) (lf 1134993976845107230) (lf 7315234829) (lf 7315234829)) (node (lf 1044949476249731208) (lf 7084306415907579953182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642343) (lf 122055320911886) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 3375413) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675520925860) (lf 954862086377865268) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 8412553061706957799468) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 122056126218266) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51131384569877) (lf 3440993) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 1135030264486920288) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 8855473108646722584676) (lf 68725718556701) (lf 68725718556701)) (node (lf 16175177961) (lf 8117459195324550135844) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 9463472261) (lf 139105067180221) (lf 8707908158857985982556) (lf 9463472261)) (node (lf 6912598055) (lf 774704907143184412) (lf 6912598055) (lf 6912598055)) (node (lf 954873085387358340) (lf 9150368772665060474908) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307766132963) (lf 8560172032700990390284) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10671480967) (lf 3211529) (lf 10671480967) (lf 10671480967)) (node (lf 129753983254668) (lf 1035935127954047016) (lf 129753983254668) (lf 129753983254668)) (node (lf 1925259) (lf 7822194198753371848744) (lf 1925259) (lf 1925259)) (node (lf 108807456308923179341512744) (lf 120956211920916) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 104465954029718) (lf 1026922978950807610) (lf 104465954029718) (lf 104465954029718)) (node (lf 134704470204565) (lf 8855446056262632734764) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135039063399416036) (lf 108864268189756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 990895282651873428) (lf 3309933) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103916399599773) (lf 1117024662070427760) (lf 103916399599773) (lf 103916399599773)) (node (lf 1008927827197329564) (lf 103363220307976) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1859795) (lf 8560172059089269456956) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2617368583) (lf 1720444884831944766) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 1008892087766876188) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 7822320292945868685340) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041039229124) (lf 8560289126291302236172) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812127763) (lf 3277077) (lf 1812127763) (lf 1812127763)) (node (lf 130854635823270) (lf 954870334929666092) (lf 130854635823270) (lf 130854635823270)) (node (lf 14027448463) (lf 7822320299542938452008) (lf 14027448463) (lf 14027448463)) (node (lf 136904835899561) (lf 8117459186528457113620) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828746454143238280) (lf 3211591) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526441) (lf 1135014321366990912) (lf 12953526441) (lf 12953526441)) (node (lf 118211594469526) (lf 9298276001523035996206) (lf 118211594469526) (lf 118211594469526)) (node (lf 132507192090855) (lf 1622086) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 122606218043535) (lf 3539315) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 9371756720948718764056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025195735) (lf 7305793433487435923464) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712114357) (lf 114362363281476) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615707) (lf 130855172161606) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8264898035527627112476) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212113) (lf 81373255860236) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9740205152083657170948) (lf 17114603713) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342130966965354530) (lf 878304192522305566) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128107132035271) (lf 9150611967044938924060) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526599) (lf 90169483231246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108257235091) (lf 3457321) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 963877534318641198) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898670280) (lf 9150666016837537234984) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 876643) (lf 130852219371546) (lf 876643) (lf 876643))) (node (node (lf 8043618172539944263818) (lf 3473751) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 1008923977362178134) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 8855473093253559795784) (lf 14698569883) (lf 14698569883)) (node (lf 7584211025) (lf 127558247841886) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 7158066364012550996100) (lf 68727732019261) (lf 8781713142954398154832) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 954870333587488792) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8855211860285916020764) (lf 1728707) (lf 1728707)) (node (lf 59930162520101) (lf 6936714439023520940044) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 147337511018500) (lf 1135043461647171776) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094009357) (lf 878296496611885096) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 8855211861385427648542) (lf 745539) (lf 745539)) (node (lf 66527500754985) (lf 8781641049076476379150) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230218758660702340) (lf 3506485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 1026919680415924276) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 7822284272944942678060) (lf 51132995510293) (lf 51132995510293)) (node (lf 13429788191944845590572) (lf 8781641055673546145818) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86322065875085) (lf 3391845) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 1080989264223535204) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043740) (lf 9298240003512342544486) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1085498367919587536) (lf 8117504231320823922724) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 10000375941) (lf 16980549821) (lf 8781695136252470034526) (lf 10000375941)) (node (lf 11342766215) (lf 878297595318222876) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 8264952078723155656732) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 8560181039900245147660) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7600842271574514024582) (lf 3195149) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 1116999921246863400) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 6862972514117985091624) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 6936714443421567451156) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642887) (lf 3408193) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 1116999922454822970) (lf 3825639449) (lf 3825639449)) (node (lf 1098995421161226388) (lf 9298185928430976794668) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135039063399366828) (lf 127555966140476) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 52228882915351) (lf 3244399) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557138589) (lf 1144050657881211000) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 1114120) (lf 1826911) (lf 1826911)) (node (lf 8121131109) (lf 114361826410556) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 10134560903) (lf 17114816703) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 1035913685531148316) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 8855337961075482624028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 81373390077966) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3490073) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664227982) (lf 1026915282369413164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 9150485872852442087464) (lf 16040845519) (lf 16040845519)) (node (lf 132506789159081) (lf 120956211920916) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101165338624136) (lf 3195211) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711622825) (lf 1008916280780783688) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 8412580087702768582708) (lf 6376104027) (lf 6376104027)) (node (lf 131407411994799) (lf 129755660517446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 999903581552459926) (lf 3424633) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 6420178592157042720796) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862815) (lf 7674737322161552801800) (lf 140202833862815) (lf 140202833862815)) (node (lf 16443547861) (lf 127556503011396) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335429) (lf 17114833147) (lf 8781650087062056714310) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 85771235647516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9150341751067296202780) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 8117261023746805940236) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10268778629) (lf 16980517089) (lf 10268778629) (lf 10268778629)) (node (lf 499757) (lf 954870333990141982) (lf 499757) (lf 499757)) (node (lf 114912455598217) (lf 9150620974244193681436) (lf 114912455598217) (lf 114912455598217)) (node (lf 1044962122311188646) (lf 107761669537806) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 1080959577409585198) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 8855220876281263800364) (lf 6107619411) (lf 6107619411)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944730714125) (lf 3178845) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 1135024766928781398) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 8412724220483030745172) (lf 53332555817045) (lf 53332555817045)) (node (lf 7584161873) (lf 130857453863016) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2483101701) (lf 14020088513050675347516) (lf 130856648556636) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1080971123154092056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734143692805) (lf 6862972507520915324956) (lf 46734143692805) (lf 46734143692805)) (node (lf 59930430971941) (lf 8560027917512914272268) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11611119757) (lf 3227907) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 878304193193394216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695939) (lf 8265096195010743402526) (lf 1695939) (lf 1695939)) (node (lf 62129454227497) (lf 6936669407425293664276) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1677910023) (lf 3424567) (lf 1677910023) (lf 1677910023)) (node (lf 516119) (lf 1116999922052169780) (lf 516119) (lf 516119)) (node (lf 12544308438262509879316) (lf 9298059827641410191404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057873069) (lf 114360215797796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 121506572230797) (lf 3408231) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 1135032459752079460) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 76974940848136) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007699) (lf 120957285662756) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221666949) (lf 139104664527069) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 878304192388087836) (lf 11745419399) (lf 11745419399)) (node (lf 56629748359175) (lf 8264979100320919928860) (lf 56629748359175) (lf 56629748359175)) (node (lf 130307766132901) (lf 8560226075896518934540) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026907785) (lf 3326221) (lf 14026907785) (lf 14026907785)) (node (lf 4228243471) (lf 878297596391964716) (lf 4228243471) (lf 4228243471)) (node (lf 7449731143) (lf 7084360464600666636328) (lf 7449731143) (lf 7449731143)) (node (lf 132506789404841) (lf 8117306064141126238228) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 31337759285257) (lf 3547567) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 954870336271843392) (lf 8120705081) (lf 8120705081)) (node (lf 52232641470535) (lf 9372080991117006307372) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826572574767) (lf 114362363281476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551816850382935736334) (lf 3408241) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139101174472861) (lf 8855193843688383250456) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701855) (lf 129751499767816) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389566549) (lf 129754989428796) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11208351879) (lf 140204578824415) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 1116978478823964700) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 8412670146501176623132) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 90169483231246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 4362461225) (lf 1080958477897957420) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412361) (lf 8855392010868080934952) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855486620552901755048) (lf 8560280123490093989908) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 32437673615379) (lf 3342667) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094124059) (lf 1117002671837872200) (lf 4094124059) (lf 4094124059)) (node (lf 6376087635) (lf 8855392020763685584954) (lf 6376087635) (lf 6376087635)) (node (lf 9372026984762366017742) (lf 122059750096976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 303139) (lf 3539321) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 7895918118056491204636) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 8560226073697495678984) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2039929) (lf 8560289157077627813956) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 548869) (lf 206716307046456) (lf 8560226107782356140102) (lf 548869)) (node (lf 15235080355) (lf 3416479) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 9371657643955939688476) (lf 12953575611) (lf 12953575611)) (node (lf 9371950412022486253726) (lf 8560280116893024223240) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1122313) (lf 17114833121) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 878294296917508126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 9371909845535072895004) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208364209916567142438) (lf 120955809267726) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 46732801155093) (lf 3359007) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834157) (lf 1135014320024813612) (lf 7583834157) (lf 7583834157)) (node (lf 1513271053890756686) (lf 9298167911833444024360) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449976939) (lf 103364428267546) (lf 7449976939) (lf 7449976939))) (node (node (lf 10404369013426501148690) (lf 3293521) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138001394393243) (lf 1026937276360065108) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 8855392028460266979400) (lf 14967087323) (lf 14967087323)) (node (lf 9372022478413690945710) (lf 1818718) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597575) (lf 17114816731) (lf 122059750096976) (lf 1597575)) (node (lf 99517413499043) (lf 774702708119928856) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559225) (lf 6862963500321660567580) (lf 12953559225) (lf 12953559225)) (node (lf 15772475619) (lf 114358605185036) (lf 15772475619) (lf 15772475619))) (node (node (lf 110512261243017) (lf 16711950529) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 1080950781316562974) (lf 7315234853) (lf 7315234853)) (node (lf 8560226109437932765320) (lf 9298275991627431346204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755045) (lf 8707754993589701623822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626117) (lf 3244337) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460757) (lf 878304193998700596) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9297969755648862617644) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930661) (lf 8781532969282489057306) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569883) (lf 3162463) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 1080987063388209219) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 9298239993616737894484) (lf 68725987057749) (lf 68725987057749)) (node (lf 16175194345) (lf 8707745998485074772004) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483200005) (lf 16980599005) (lf 130857453863016) (lf 2483200005)) (node (lf 1368103) (lf 756690508633669660) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 8412499009715336232988) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328208785445) (lf 8560136003903971360780) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1216014782356905990) (lf 3547567) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884109) (lf 1008913530189774888) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 9372080983420424912926) (lf 1925315) (lf 1925315)) (node (lf 66528037642281) (lf 107762072190996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671562903) (lf 3391803) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 954870335869190202) (lf 1564839) (lf 1564839)) (node (lf 134705007206597) (lf 9298113870836938735660) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057823917) (lf 129753378816036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121508719730829) (lf 3178861) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 1117019164512288870) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218653) (lf 81372987424776) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007251) (lf 8781650068370359042084) (lf 2007251) (lf 2007251)))) (node (node (node (lf 2617319431) (lf 2089087) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 954848892238331932) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821732469624815622) (lf 9297996768450533867548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134706081079461) (lf 130851279847436) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 878307491996762156) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 7896071247040891846696) (lf 14027448519) (lf 14027448519)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1261038683667202056) (lf 3293509) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622761) (lf 1035935129564659776) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 9298167915131978907694) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438094895) (lf 129755526299716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 105014032031887) (lf 3391859) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 8855211858086892765208) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105784551419033653416149022) (lf 8781388844198808289288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980582645) (lf 7674737355146901635140) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 286739) (lf 2056315) (lf 122059079008326) (lf 286739)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 6862945485923151052828) (lf 12819325103) (lf 12819325103)) (node (lf 193520556818524) (lf 5682263784414951669772) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9740205143286557491204) (lf 17114800321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577880981538) (lf 878297595452440606) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 114912455614661) (lf 9371954881531346681884) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 130851414065166) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980840616371454885892) (lf 3227941) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369155863667130408) (lf 878307492130979886) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15101206729) (lf 8855473075661373751336) (lf 15101206729) (lf 15101206729)) (node (lf 7449960547) (lf 120956614574106) (lf 7449960547) (lf 7449960547))) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004373065261210) (lf 1135023663659057236) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967070931) (lf 8486529204579442917448) (lf 14967070931) (lf 14967070931)) (node (lf 7584211053) (lf 127558113624156) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1335443) (lf 9372081034554964132026) (lf 8781650092559614853200) (lf 1335443)) (node (lf 125905692598437) (lf 878304192119652376) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 8264916049926136627228) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 1144052860462039232) (lf 1269899) (lf 1269899)) (node (lf 4094009381) (lf 1135014319085289502) (lf 4094009381) (lf 4094009381)) (node (lf 647235) (lf 6420241643651337650206) (lf 647235) (lf 647235)) (node (lf 62129454243913) (lf 127552879132686) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925844) (lf 954870335466537012) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995625029) (lf 8855274919476792344620) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429788193594314408036) (lf 127553684439066) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51131384569869) (lf 3490145) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 1144037463741677664) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861204) (lf 9150621013826612281444) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 132507057856721) (lf 8560181053094384680996) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000343173) (lf 139105067049149) (lf 8781695135152958406748) (lf 10000343173)) (node (lf 6912532487) (lf 774704902311346204) (lf 6912532487) (lf 6912532487)) (node (lf 1026930679425286276) (lf 9297942725255005323292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474425541) (lf 8707745985290935238668) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11745222791) (lf 3227913) (lf 11745222791) (lf 11745222791)) (node (lf 129754989961356) (lf 1080956278874701864) (lf 129754989961356) (lf 129754989961356)) (node (lf 1053962173398139018) (lf 8412490009113151242280) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 108807751488355205487591464) (lf 127553281785876) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14429642899) (lf 3277117) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1026927929907249210) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 9298167914032467279916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1080994218402152620) (lf 1540156) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 990895282651873420) (lf 3342701) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021037) (lf 1135039060579942512) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520860) (lf 107761266884616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 137455329886418) (lf 8781532987974186729532) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 4764852231) (lf 1720444884026638398) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 1008913529384468508) (lf 3825541129) (lf 3825541129)) (node (lf 8486466157489772093634) (lf 8265042150715703230492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041039229092) (lf 8707863078881247084556) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5570256915) (lf 3375385) (lf 5570256915) (lf 5570256915)) (node (lf 130853629116558) (lf 963864887586111532) (lf 130853629116558) (lf 130853629116558)) (node (lf 14966972615) (lf 8412616109902717845544) (lf 14966972615) (lf 14966972615)) (node (lf 128108474212521) (lf 8781541973183208931348) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84122707067016) (lf 3227975) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526425) (lf 1144021520621748288) (lf 12953526425) (lf 12953526425)) (node (lf 122060220711062) (lf 9372080992216517935150) (lf 122060220711062) (lf 122060220711062)) (node (lf 140203907735783) (lf 120959567364166) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 122608365592719) (lf 3252619) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 8855301930079440338968) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 7674728314962298044424) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549861) (lf 8560226106682844512324) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1106053) (lf 8389615675) (lf 8707854103567829532742) (lf 1106053)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 8412471988117571960860) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 8117234002149041668108) (lf 15101321437) (lf 15101321437))) (node (node (lf 10268778631) (lf 16980582641) (lf 10268778631) (lf 10268778631)) (node (lf 1342130966965370914) (lf 864777999202385950) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 114912455614601) (lf 9298185919634883772444) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 8781388847497343172622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363716799950966136868) (lf 1008913530592428078) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 9298239969427482083368) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 7231862351899992031258) (lf 1007723) (lf 1007723))) (node (node (lf 8043618171440365453450) (lf 3490135) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 1026938375871692886) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 9150620998433449492552) (lf 16846119067) (lf 16846119067)) (node (lf 62129722695761) (lf 129757271130206) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1089541) (lf 68727329366109) (lf 122060555403356) (lf 1089541)) (node (lf 125906229502117) (lf 963877532842246168) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 9150359765465805717532) (lf 1859779) (lf 1859779)) (node (lf 55531981545509) (lf 7231862344203410636812) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 147337511141389) (lf 3162371) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315365933) (lf 783718703467708456) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 9297933719155262193694) (lf 876611) (lf 876611)) (node (lf 57731273269289) (lf 8560289127390813863950) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466983) (lf 1026927929504596020) (lf 466983) (lf 466983)) (node (lf 64327135043605) (lf 8855301941074556616748) (lf 64327135043605) (lf 64327135043605)) (node (lf 13429788193594314358828) (lf 103365099356196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 103914386186389) (lf 3457381) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 1080989267981631588) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441811996) (lf 9298276032309361573990) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1007733) (lf 8560226089090658467876) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11074117765) (lf 16980484317) (lf 8781713156148537688168) (lf 11074117765)) (node (lf 15503532199) (lf 810733704162213916) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 9297969746852769595420) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909316706469) (lf 8707754992490189996044) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9597722761) (lf 3244301) (lf 9597722761) (lf 9597722761)) (node (lf 516143) (lf 1135014319756378152) (lf 516143) (lf 516143)) (node (lf 7449747535) (lf 7822203205952626606120) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 7305649324896429572116) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7895918115861830975622) (lf 3440961) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1135009370007896122) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 9150666019036560490540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1957999) (lf 129754989428796) (lf 1957999) (lf 1957999))) (node (node (lf 34636696870927) (lf 3285391) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472885) (lf 1144052853146370172) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701915) (lf 120955406614536) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121131093) (lf 120958896275516) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11208302727) (lf 17114718431) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 1035935127148740636) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9150485866255372320796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 81373390077966) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403111059) (lf 3522841) (lf 10403111059) (lf 10403111059)) (node (lf 3154485289) (lf 1026927928967725100) (lf 3154485289) (lf 3154485289)) (node (lf 14966972559) (lf 9298059825442386935848) (lf 14966972559) (lf 14966972559)) (node (lf 136904835670185) (lf 127553281785876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1026930679290298440) (lf 16711622809) (lf 16711622809)) (node (lf 6241869907) (lf 9298023803242437673012) (lf 6241869907) (lf 6241869907)) (node (lf 140203773485231) (lf 130855172161606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999903581552459918) (lf 3449251) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 6641539521041959993372) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612375) (lf 108860778528776) (lf 140202699612375) (lf 140202699612375)) (node (lf 16443547829) (lf 129755526299716) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597573) (lf 16980599019) (lf 8707908146763358076998) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 94567328669740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592317) (lf 9297915703657241051164) (lf 4362592317) (lf 4362592317)) (node (lf 6913040483) (lf 90169349013516) (lf 6913040483) (lf 6913040483))) (node (node (lf 92919001325701) (lf 16980517057) (lf 92919001325701) (lf 92919001325701)) (node (lf 368653) (lf 963877533244899358) (lf 368653) (lf 368653)) (node (lf 128106595131529) (lf 9298194926834138529820) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166769830) (lf 8117450176030667472910) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 1080971124630487086) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 6862999537914772619308) (lf 14430150867) (lf 14430150867)) (node (lf 16040943843) (lf 8117414153830718210074) (lf 16040943843) (lf 16040943843))) (node (node (lf 33537051025429) (lf 3195229) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 1144031966183538774) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 9298167936022699835476) (lf 68725987057755) (lf 68725987057755)) (node (lf 13577312605488510992464) (lf 130857722298476) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 4630585349) (lf 14020088513050675216444) (lf 127558247841886) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 1116999920173121560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910847266882) (lf 7379481341585722294300) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 57731139018789) (lf 8707601870102859120652) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774704907278172292) (lf 3252619) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477723149) (lf 878307491728326696) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 8855392005370522796062) (lf 1794255) (lf 1794255)) (node (lf 66527500738633) (lf 84672327663636) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838675991) (lf 3473719) (lf 5838675991) (lf 5838675991)) (node (lf 1396149973103722518) (lf 1135014320561684532) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12544308438262509764628) (lf 8265096202707324796972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104127639781) (lf 1343524) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121508719730843) (lf 3424615) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714816837451367415836) (lf 1135032463510175844) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 121510733455517) (lf 76974940848136) (lf 121510733455517) (lf 121510733455517)) (node (lf 811091) (lf 122056797306916) (lf 811091) (lf 811091)))) (node (node (node (lf 13221798021) (lf 139104664527037) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 864776899690758172) (lf 15503581351) (lf 15503581351)) (node (lf 56630151012359) (lf 8412553052910864777244) (lf 56630151012359) (lf 56630151012359)) (node (lf 134705812644037) (lf 120955675049996) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9530605704) (lf 3162383) (lf 9530605704) (lf 9530605704)) (node (lf 7449468943) (lf 878300894926897196) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 8855247895680004816936) (lf 5302181903) (lf 5302181903)) (node (lf 136904835915977) (lf 8781388850795878055956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1261021641035644936) (lf 3178821) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825541145) (lf 963877535526600768) (lf 3825541145) (lf 3825541145)) (node (lf 1540282755446358038) (lf 8265096203806836424750) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 69826438324327) (lf 1605700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10551960982613777399830) (lf 3441009) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103915996946589) (lf 6420241640352802766872) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364451415) (lf 7231862342004387381256) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389566517) (lf 130854501072956) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355835527) (lf 140203773386943) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 1116999920441557020) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8855392004271011168284) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365639) (lf 103363622961166) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 29138736029715) (lf 3293467) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583686697) (lf 1080971124496269356) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192777) (lf 9150539916047970631720) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150634525732254580904) (lf 8707854076080038838292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8254890043) (lf 1135017070347386952) (lf 8254890043) (lf 8254890043)) (node (lf 8255168603) (lf 9298113878533520130106) (lf 8255168603) (lf 8255168603)) (node (lf 9372026984762366017710) (lf 127557308317776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 319523) (lf 3187075) (lf 319523) (lf 319523)) (node (lf 8523341883) (lf 8264852999531353325596) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 120955406614536) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 206716307144808) (lf 8707908145663846449220) (lf 206716307144808) (lf 206716307144808)))))))
set_option maxRecDepth 524288 in
private def p39756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc8eb51d98b0e475e30b8602a3ab10c402c8663089d474e05780f321fd472e01c91caa3a303cc2c98192a39f00e405a51cd9252261a8e5c4b32369472615a82b91fc9471e1be8f58a38b09ec05448f98166234c46a89ff140223e44668181001202428e1c0390121470609883d5026923f64eb88fca37f27fc47c837d030546f602980a89093212442a87cea37701e42498472a37318f47d251b7a2c6108a8dad1af016946ce41c82bf035e46c63999085016d268e8cf89a2a35f421439951ad884e0d3286cc03904e243628d5c68f092211ca8d4c8b50ee622ba494c9a9125145460229150a34f0a040b580a8a34b01742a4844ca347092c82c51a1808202e48428730a33f26a44e6519d80be1142302c37302e5180630284bf0c01466e26084c90bfd46660a7856aa32f0f1c197832d0716016c11380f3006946561ba8288a32720443ae886aa32304748c7c369065d46360579182a31707f484148df91be27fc465497d92fa12ea8c4c9611301461e05a8503230b23744a88988a30710441c55181815a45128bfc8d722fb0244467c9ef119d45ee1918286a2f345e452d83a7149945e61d483bd15c145de175825f0ef92a365468a89051a2a4a8bac4cb0986180c8b585fca26f0db40544a0fa26e283a8b9c8e122e328044e4516f823e072a8b6c4c30a2a02ac05680a301bd45ae05780ad0816054c0f850e3805a00ac00c80210986052c87151698156006401080ad01be143c054516782f20e0a8b2c345068207c28b1c95322c32844507515f815602b4070515d8b0207640c0515b81d606028acc8e112c328044b051578302422c4695151a2a202ca8aac15322a7147c2b651518882453e46e895112d145364b789ef11c5256e4ad895d141924c64fb8930a297041c18c4945942225128a4c41505d51b7636e9146879702bc1e590fca28f095c34e5145881244fa8a1c64d0f9d45060fb8318a27f094c175511d86ae447289ec4170ee60bd612982f4a25b105c3c0498f8fae41ec4028909a26e263a2acc1df067e15644844e1d835a387288cc33107a608fa771d1191dc524de209912c918f231c49b498b940e262a712ce251c4611ec713511981fa02bc0559118a27706847845139a24a058a899c3d706ca1fcc1974b2d815e02ac0148019026204d41f181ce94af2cb48998a56a26f28444f8491593c6245289ac34305d544ce0828ee2a26302bc05685f503e544be2fa910aa25b02bc4148392a25704242d481791d8144a64ab89f593ee27d2893c165224b23144fd51238ee60bba4f2c0af13c944861b2832ea23f0d843ec8211223b201418b81f7925e27ca0f9c1f3069207da88cd119035644260d08e189dc702bc05591089d7b3af40d28ee2a237231c4ad5109a2123aea88cc0af015638ac766819d1e1d445e310866c91e727dc47949e5880e0e2a4cac9951383278c4e048c9919227943e0511585e223ba889c6210d3944464aa892f940e24ba49cc8c912720cfa4ddca111375426619f909911dd27864f189e0a21f20743e7510d8fee0cc2885c1570699442670888f5834a3b32343c75b08b61a1a462c8c511e9441e41487cea20b02ac0158019048208fc1f082ce9d2f02b416c82db1d2d41de414907685e328444c742ef85de0d1c17851038406098a476c9d711d9440628f8554a1ff16340c950fd90460e4266ec35d06ae337287dc14b21f3147c2b550f78fd24392675c7c90cdd339e19f909912a532b612d86290d3519de6738cad0bc633aa338c7c30f96154a0bac6710f8a19da0b7c175068a05ba87ac857116a172c879c3750fd62032878c0f3032543be3fa866c938b0dcc14448c191822712876c9cb12c727bc4b150eb80b2113a2acc9f7127911ce21984728aa315443e38558a1d31f0c3e5854ea1cf052c0b9428b90ee18643c184c90bf90a1e1438343051543961ba880ca1c7051c0a285ff099600d2870c1250aa9437e1bb880ca1bb097c86dc6210d35436605a830b21af23545008924a1ab121485450d393fe2462868c42d0c7600fc22150cf8f3218ec39850cd91b2432e4eb89a0a19310b43228442a18f10b4322804b088543161388090a18700f41368090923f230448f50c18e32133a85fc443117f22fc4b150bd809610b4221821f2177259c488c9a9122142e62c787cea16f1e9438c874ea16b032484382909237280448d50b380de42c616f80c8a15f0324843d087123542b62c984cea107010c84180b4a157012c134847f215301a404848b991a622e448c90a78e260b6c14850a58c52096c10450a386ea0a0a4c8c55f0f822644850ca0713cd22fe45f88d7016925ae4ff896aa13f1e3c398509d8e1a1cc284dc33f125a42665088938a12f24644ff88d2a12b01bc064509391c20322848c0c909660a42847c8d3211b27fc46f508b93fe23e2844c8fb210f28044705085939a26a446d5083843a420646b890f93de243a83fc339067a108a83ec5a70fba20fa4d7c9b1135d41ee28c855ea0f3095c1a6507788260e4a83ac41310520e3a839c4f901a908ce1128233006941c61b78170a0df0dbc0b9506d8ef241ae12f86a0a0d341a46d986bd1a2141a635286ab1a29419e35286a91b3135d61ab835d1ae9419612b869aa0c71a9430f8648a0c302f40e8505f817a0b4a82ec351042e0eac18b505b829615aa82cc61f0d05) (ReplayFast.packedGroup 6 0x25be4f7896e927f27fc49f48b793fe22da4cdc9ff13a125ee4ff89a68f8327b43e0497993d61f024bbc9e90f8116164cd8584897725e425d497592ee12ea4b9c975097525064bd84ba927f25cc25d433f92820cfa49ec93f067d22ee49e833e802b22ec00a48c39186005245ec8bd002922de45b8014a4db02bc05681f2a4b310b4245863b007e496284ac4df212949ae029844ea327100c8c951998a4e46628cec431233943fe05790fe99bb0d8466e4195815e06520c8c0af0321065e0578196833302bc0cc50d18916434223bc43308ed11be219846ea0e702b483940d5815a03520c9c0af032514ae21a852a817f02ac05f505d8fc6417223ac43308e911c621984708c5b10dc316444b8862112a229c43108a511462188450889f10c422752678862499a8d2c431234943de37690f6a1d710c48755157833a03ac8ab80b8a4d32584466526780be151c3358452a4cb13c4267502f8b1640ba4ecc4bf0b9926a64d489d8a4c7193c32f87cea4c310c4255844ea3431c3415691a0841b0834085525f80b608fa92ec07500ee0d3292dc62f0e6d49662219257a1da1cc2468c95111a149562408504a4a7120c28250a180d2470a49dc33f0f82428449d424584fa0d3211ec245003a08f2928cc290602308a927c6d70ef948e63f78864a43b0d941b7812ea39714842cc51c983ca0d32817c5890f9d401680284db09ba40ba89ac36502693dee48f88fe92870cfc4ae8942851748e414548fb940223ea785cf7b034e3c2a7f2c02f02693c1e1b684289bd71c0c38086210d41273625286fc85170a2c7b5879b1ee913461678244889b10c4226428b85163db426f8e9905163db426d8f5309a248ec4e6819b015a0a2c7b684dd01b237ac7ac8e490b2607a40c98023006203e407b856d20e6133c3bb86069c9338847a881a51e0d37ae91d80db01b213444e6819b05163db426e85870c2a17342e788311bd644d48eb4deb9fca39246f591c9239527361458f6d139a4872926c271012548c646688d59402235290ec4db1fb1273691d80d9139947ee1178286a3a310d426749cd851638847b6923b05163f7430c84d123a20ae405b84b311b626a44e6873323f648563d58514a41710c402f844ea41300e492151fb9062144491851d189ba3f7a4ebc0af23a126864d089d712c947de2c385cca3eb20e439950d7807209c405a90d7062123e601c88f89233485448c51e586820bb28aac87905d21e0a697c40b23ea07e2145cf6d051634ba878c411071d34be26d8f86851748ec7b684dd09be1344697861921e24554145819b23ca036470c51e58b2607a405681950c0621fc8f24e19a3ee06bc0d38e18a3ef38ac0d18f0ea2ab49347c981af1c6543c60cd85870b9a43c48aa91d6a26b07b489a51f3956a2b9c17e8adca26b21dc90450f18b0e3a3c87880d91c6543c6056819b034606a478a8ed303d243c2145d1f3051610246ded13508510a2e8f987ab10ee47ec14584c90e42180c205815308520dc44558dbd10c934be6978f6d09be3a128f9c7ab10ee47cc45888b30fce21943e58591243946c62b686009b7b1f1c2b64d2fa47603647b684df1b7a3a346978dbd249e48ec71882b523ee38c415a91b09a5f494491d8dbd249e3db426f84d11d1a38c40f781e9056a3c4c90587ab108e0e3c167837d1a5d4946928924ea3eb0d1421451bf8a961f3c9028437099d36f615b924f24763db426f8dbd23ea46fc8fbc1e9039e47da8fac4b31c1a46cc74351bf856e46c6268861910ee1eac3018593039e47d26dec2b7249e48ec7b684df09a212cc9288dbd1c1a492c6e091b10c2a161c41885cb10ee1eac28a88ab116212843f58371101936f60e982b7096607a48df92530e6627344d488db01b602dc6de51bf856e12cc25892530e66472c4e391bf1c31494e26888312415494626891d6a49f3db426e8f8ca49b0364759524b810e037a4dfc9f7137d24ae4a8892aa49306140078294a48f147c3e752458f4e202c456524384e243524f3c9e70f81490602a81b501e604da91fc025047d48f64548c34921726c4485523b9eda48e62698f78a46f10c424f91a4a46321dc9185235808a18ec85f4d838a26143c6c152338b62267c4c049c9939228044c05231916222ac1b8842903de0ba430184c90f05482e8eb81ed241523a608688cd012b28044744093812a0004049522f8936483a916d06f06de48ae1a48428a45311e428a52238862488c2e55227828e41ba912c7fb0f9d488e2a385412419488645888ab06e210a290fc7a90a2948762fe921b82a615b2475c9ef11d548660758184a42f27d44d6521593fe257a909c9ad132727dc4c9521184a60bb2907c7b30a29455643b9154a41b4814267520b8b0e185c43b85cb2413454c2fe5207871620ba902c7210e3e1f3a862c48d2189480e1ce8292a4030d942145155a2aa17f28ffc241063e0d32802d01d20161384802501d89ae135480e51fd8062133a43fc87f0c0547ee3d591f990ee1e0a8fbc7ab23eb0b3c61a51f38f5621dc8eb88b10c0622cc41087e710c947c6411838ca3df10dc3e751eda116271a8f5c36f085147a686989c6a3cf05ac1a6515b8962456a8f2c8290719478e218849d2349253e4eb894e91bb254446e51e18f4e21c43c151df923227fc491499f9402267a8eec08723b713ec07251d78b0e)) (q (ReplayFast.packedGroup 6 0x4e129f5c38d1056133a9f4c79924b14f9e411838ea7470acc9d153dd8c5e43aa9d1c70727ba4e8a85dd0bb0439433e15090cea62b137498a53e591a2024294bd0ab0c8a4a5a9f1c6210f9d4f862c8858f274d4f7e38682a10e624f768cf8940a7b7250c4fe53d98c4a4f5e12c8208a7ab012c3228444a7a71c3449f53d1a1d20e329e7c06f09be031a9e6c5790aee00fc23f8463011e04fc220844308c61194299861f13214f2e11b832ca7931c344b953c78c42096c1148208a67f127c99f53c590ee1df29e1c4f124194f0616f80caa77f1c341508290a77b0b649ddc70d05214d8e0cb9363032542c627290b0a7730d5c40053b786960bb29dac91908854ece2e785cd0fe2207c3e753b1935e25e29d7c411032d4b6e02492daa75b26d441e53ab8a3e154a9d4c5970b2a4e9e32986650f9d4e964d488e4a747191484f53a1892646929cfc7070ae624fa84fc707213d433e38690cea73b138449f539ba65e02e29ccc43b16c94e5e0fd90a6a72b0b9c174834ca727150c99441ed83da4e460f7834ca71f149c2b6410d801204329c6c1b9271703cc0cb5389899e065c415838ca70f161c2e5538583a603529c1c0f50ac614aa9c0c32106994dfe1158034929b0e0c4a687c0916f0d040fa420d841a22da9bec71305214dee03d807d069949d626e9274a393079c8e45379931a25e29bbd329099d4dd688e8198a6e7250c4cc5371a10e032a9a4c43326914dbe0b4834ca6db020c1a6536ba2b6031a9b4c4110719423e063908f0165217642e854b0ba14d9e38c90ad815e42b29b2c5d1032e4d8e20891f0a6c319a4938535f855a27fa9aec49300ba15240988137028e4d6e1b48172a6b3018c0475357a65e02ca80ec4f120394d5632d90eaa6a70b640fe9090a6a307f414d821901fe22f29a7c68f0df94d36162934b80ae02fa9a4c71924c94d1e8a7927ca68b02cc47688d8a6870ac405a534183fa0a3a503c1d9140d4cfe32d926aa65b4cb484a533d89c60764065533b844600d299cc12f0ff204c299bc82321e14cd61b3832ca6670114158863f266302d4997d14f08854cb6470932b91aa02d2994c71d264f1c6c3e75325825e04c4991c7f906594c8642b8750a63f119416a86790f014c7641885aea6370a94944c71303fa4a2298cc29f0e26473c46e897ca62f40bc3e7871d099d4c563898972a6271afc60e53118c5e110a987c431099d4c363e6856aa617099404852558e3213c43d09254a61303d429553078cd2482a979c2b104d24bcc850525fa4be0cba09cc465229a4252099c139003604ca982d1cf2462470a981c6530cca111c81785d126031cfc26752ff8b2a1f3a97ec61f04961a0c3f091d1937a269c324484b8e9a2174425902f23a21f3a97dc05b047e00bc09852f9881e47c297bd2f324114bd615890ab25e748c48e752f1835614d48a852ef92c2233c95fd2bf239d4bb646992eba11a4b32974c00b08c94b9e42887cea5cb215c3a6500591b6234c48f908d20094b8e00580c8a5c3124c334926aa5bf010c0fe88b901714b7631f8442a5b714d422052d9a59a238446a80b6a5af14942fb856aa5ab234c05c52d380be19a422952d1882620a444051438cb2450a967c79321b125de32489b712ed4b3616c9094a597425c14852c9906216d2947c4e5251d4b1e38c87a10e9d49a6138848b012249a422052c58af60612961c8dd01654b0631f848b08854afe022847f21424af61098442a57719943a987f108a54ae64b588caa56f19a43a985c908a54ad600580c4a567148c07d52b1800a0a42957c8770bf94ab607581a103014aae84680c6a5531fd433a52a783fa0a42952c7cd0ce94a8e347846ea543257c2bd893ea15b13d4856529f88f218bc227529d889a4a6e3fa866ea1270b64849891b0e1a0b644b9801305214a6638681fd118625f294bd269088542be16c90af22ad4a5623f8440a5270a44948c92112f94a3e03190b0a51b13243be51d7840a475a945c9d113794a261728290a50f13cc03f82d501a94a161018034a50715143e752818356010405c527f80ba114a335c6570cd61f3a673cce70845076e0ed8942a4fb14d4222527ba2361f0293cc9a90ed149de2bd9218a4eb19f4232527381e6064a938c05d0a92114a937c491234949563478780a4a7018c06352358572473a8f0c4f108e1475e328868b0c5946ae03180c8a34f13cc03f80d4a2af1c3416c8292a2ab180c88ec82908260e32870c2df212942fe0ec915d0012031a833c70705be1daa80ec68f08e5257603f895ca00b032400582909423011485f4a078082455a502c4d324a92806269925293ff10b491a49f78fb24472343c6af0d0d27be27c915493db1c848f049eb809e469a43fc4f510fd23d60ce88f493d31fe48704441885a1102222c42d088910fe216843e888710b42214461885e1182233c42f08cd1196217846493cf1a9c8334463885e118a4f1d0051363134c80e495d89e246aa4a8c4f523ad25364ae894c922f257448b48f792ba23da45dc9f71175230e4a888c292432544490491392a2244a480c9511201239e4a888e692e728044b9401594020052486ca01121916164d88584932f26c44cb498d93622632482c9b1120926de4f189b693a3281c4f349b5940e28124d3ca071369251e50389469207281c48149079422241a45ec9ef1179) (q (ReplayFast.packedGroup 6 0x1d52a15c5870c2e50aa29fd4b5016d14ee29f87b90a75059e0a1907a82bf059c19c815e90d32044434536d86ae200a040c08126d954cea98834b138951160de9444aa6302841b9816caa5f0a747ee487f90fe1a82635c0a302dd315662e8c6b072e3152a96c05908a5242e485808eaa5701a423f808eaa530df47985527805e007409a4fe580b63f941215525817a0b3aa91c0a302e5548635f8804aa3f2614281526588664992a8ec07f09e611c2951c4f12545546e0a5856caa330d241a08172a3fb47f40cb551789ae1e54282551583ee0c6a9b4c19726d2064aa89c05b026a00bc12053db87e64f6aa88c55b2a1f137c231550d83b2494aa85c2bb017154267ee86451f9153560e28132a80b1f5c40152ab838e02fa091c56d280a15aa08ac123022a00d2690c66b1a3f017c2294cf59a3e33d46128397185133d668f839b07423482678d4d519ea1ab46784fe380c64aac0484d29855a0aa47f14d1f984e347c1d68d28a9db404c7fb847b205534e66938d39055253b269cc2ab1a4f542469c8d27072e34caa84d5091a520e8c6905509873a0ebc68f5507aa0e40042448fe8aa0f11fc2418feca9df3fdc809847f1c09052609294ee828b05240a28034aa0b122401f808e9fcf011405a4def89b203226f6cded1fce37baa81c26b1a1554064bf8504a9ff0124a7c54fd8c8a18f472650bfa116423427190bea9f723544c08504a9f318ec2438442a9ef1e8ca3354f5814a0a1a9abc04526ad53ce0a78034a9e31a5423b54ef8ff20cc2a76c2af1c7d38f671e86451ce553ae408947b107e53a64da8a12a9cf176483d49aba2c226aaa72c79d18353f9e24584851fcd37b62438481091a37b2a71c4d90a0953868c48504a98b141402494a097ef07645fb4cefa98a33baa6fcc3518621c9c61c54dd85720acc15b8e34a9b713243d1874ca7731f649dc54d98fbe0eec18c8843118e283264dc6b51935535e4a28a02a9ab1b1c3588d96a9a71abc36286c91a21534602288bf0881533e2698504a99b018c04854cb810211caa64c05b025d49a601f9268942310b45085425a2b2425291dc30d247624a4a12515d8dbe20325fbcc0517ee0e8c5fc508981d6067c99e908922b9531e36b9112a7e3016c9f88130a98b5314a6386c90d763432a63d4c51a2a1b0c6d854c58d8a1b2c35f8d0aa987113433a4cef99de530c6c886c11b31530e35e86c71b2533be6798cf50d7233baa60c79d140948562759214a97f1c1c26b893ea97b1e6c28354bb85721e3c39954b983a617faa5bc1ab294a52d686685b0a96715d426a8972a963235c46a896313021104281852d0c12174aa57c06f08c94ad615082d9061a2494491891b211a4ad49df51afa35e02e2231c06f08c549de93b810f074616d2956c57b255952b64d085b4a95724044d254a9a30a141aa53c70d0529529602081ab0165528e0348462a9434624220549f834a527602280b2a937092c3558272a9331bdc87254978faa1ffa6fdc47b08fe37eaa4ac25f0d35524e2c98194a92300d412c834ca91f04ec0b24821903e2084267548d81a207e2a45c40310d552263539058a90f0b6c1495485893201e480e548388f6140aa40d0f721e61142a11c0430c7a508aa3fc81b07050e3e203838ea8fb1f742d6883ea8f7204443554798fba0d6c1d7914aa24b1f5c0b09125100551de1fc8422a8eb0fdc211547387c64642878c18b21e151c6a388cf519e21a9c6775471a8e21b0435a8d8ea8e3365c3558d92a8df0fdc894c35d100644a4211546d8966260c282546b8f362802a34c4d90a0a262406454678e321d42a32c7af0a294fde0ec858127ee031aa31c58709ea133aa10c05f2841518602182bd0169517e26b87910a0951764c49094a8b7182c2805459a84e2802a2bc7050ea151569458682a8a714ac9945451927e271c399544f83fe0934148544d8e321d329e6c0690aea4f32a25c915126551269d79272a6cb4d940c954298b0e50a2a23c4c90e9d51162c685cca88713242e654418c2e4abaa1fc055038602faa1ec54d250550ee2c99439836a49ca485d42d0a050cfe2bd93d283bf0cfc49e890b1382077c341857b0e2a24fa957c4f5255d4aae95588caa86f246c46a870d055a25cc05b80b502f6001414a53278eaa1d3c40f9326a86b196c96354338f9a1c8aa18c71d0e36151c2a087ce9313239c4c4529981d615ec94c542f854e1e5c386863d0e624cac489c913139d50b64688988a8335064232518b854a462aa15c8570b9550863349260a65707f410e496d89a600e4a10932b12d9509e4b7898292db01a4466896d284d50a627b85fea84f119435890a0a84b261c28254238e62421405a542180722814a0fd185016950762bd8972a837010405a54198d5643529b9d3730abd505e18580cb282b4234491541388661894310803508ea11cc2779198a38b05ac8e254118c2e173aa07c2d9211a434ca06d0b12817002c9df540989de43ea9e1c4332785501e349834ca193012c48c90c8a80b13bc239540386d205c2a00c59303f14ffe11b8132a7fb247c47280c4a7f70a8426f90aea7f31c643c153f791ce25f29fac03f09be11fc92991590885275e0f489d6a7e712fc0699272a7971fdc9e553f181e20d3293cd27912814fbe221896712d22444468821d27db002c048529788fe00fc94b538585aa) (ReplayFast.packedGroup 6 0x55d48d595a300da426684c8164aa53574408595d901725426a949508abab02e4aec810b07be5744a8483df2ba25764085952991aa2604469908d11b6247c00c802105b24b64147829106fa12cc7e891ab1bd202a424c849708f23f549638fdaaa1323544c088d3211a236c48f80af0032008416c92d905223ca425991ab1b9202a424c849708f23cbc79592c78f3a14120efc0ab03be0b3a871c37d1e193f7e1b5832e94f30dac406413d827a5752529c0af143b54a47ee41df817257640858313015602b4aeb83d307be0f1c5108a5f06b60b3411682370646291c0ef82ef0c6b0bf452941df94be29c41848a7914b60fcc46d891f11ae234c0ef82fd11b6247c9dd41df8eae2874475908d099602bc7988ef9217e0b64075810f0522294c45e852d09661dc4035806d0ba2032c53a903b0d56077a199c0b911b6244418980ab0416087c31783332bae18d416683df2bb202b47ef82ef21c53f7e266874d015602b43d280e08c6b0c4c05c88db1222087c1998a4d2bae2c141ea8ae5129e0fcc1ca92c716020c4c05c88db1222086410f8333149a575c582810b144e0d7c7ef83d515ca253c1f98a1f072a082c469908b211a247c46b95d906d60cc407e863512aa108a31ac8170fb6251c4da8383107a4eec31a82e112754b1e3ed91289fbf253c40b87db072a02bc05587ed064e2c04360880513e626d457cc1cb0b3620fa199c0b911b62444189821f0c5e086410595d90216133405780192bba289c526835f2bb62c043608af92bbe0ccc3e187f90fe60e44229875315c20df4a8443338c5e082c0578019065a0ccc1a0812b0716114c570837d2a123f6c9638fdeabbf576405c88db123e4c6a57cc8db123e234c9448af8abb70dac3f6832c95f302bc799862f04ca006458087d50d82201479789f1258e26ec79891a30c8a2be479095db0db6113aaeec20b01560b22aedc4cd015e130c381868f08f23ca498fc4df263d24ee49d806300d642640b1493b917a5754077893aabb302b474255d787c60f84526494f87be0f2457043bf83460df405c83bf129e2362aeac13b2b46574e25880c6aba302ac11682c8ab9f1fe40959120ab9b3c340d28f84ab970a94adf55c99e9e571e0d18f0c93cb0f044f255c39e1a0674765410b8216457aadfcf4f1cef0c8c79f410b815e3c340558e291cee56fc085811d024a069405780ad03e6570c7c24e77ab7e042c08e8125015e02b453381f31cee570c5408f850b4e186453655c3899618542e655bfab8656fc085811d024a132c05580ad1c52571c0d181a51e9e3e1419186150ba23cfcae283e1054a2a22ae3d5c32b7e042c08e80ad14861864ae24e77815638a4085811d1ced56fe085811d024a132c05585cd1c523e140d28a6d2b7239de1e58a5b06fa3d3c19183e11e7e0a945264a8d919e0232085ca8d2b7e0da40ac831302e20d241a595c3015a0bac05695c7021639daae3cecb033a438aae1c0af1e19438e16c8a52951b02bc8718a8d1e19438e05780ab03912a361b480ad2b860f7c1e4915f06d202bc05580ad02e2072c0a38a8d0c2a438a546ca8d2b8b3a140ec8f86ab8705c41a495c186960baaadfc0ab1c514d16431875082170104075819d268a042aadec2ad017156ee14f92d8ab7356e42d485ab171d56e653385a7150156de21984352a3556d60de81f2ab671fac86f514da29a49d2ad8c3490ad53dee2bd837d2b023deca4355afa97225faa2ed45d140956b61858359061956ae0e39596ab5306f405f55a7856a06bc05b55a583fa429a9a1c0432685218643087ceab43161c27495a0ab4703b409d8180ab4318543015415a51e0b7ca0a5501a11a5402a86c4e32a19567e16c959daaea5056a0a830aab2f015cacb559b85b20c2a3c3c4c70f0d56660f380f32711565e16080bea90f1c4ca43559586e60a0a25bc069090612daac9c34b050512de25b8a0086570da419551c580a24712ac8c2090069563e38981fd054a1da495c8290ab0f561c064558d898e00d2ac5c7ed2321562699c854f026148fe00b923eab0f23944d4876aab0b00946568472ab071da495cc92113b54356273849711ff01e423944b7a85a024225ac069090a435495c9274802312d400884b72b020df447f891f052956061be81a7030955fe191823aaafb01fc80e557b836e275aabcc275040608eaabbc0f102d204d2abac2d9019155ce33386550f9d55c6a5494a4aadf182c26a8506aadb014c228556b86ae0c6aab4c4ad09ce12a2ab3c8390e0e46baab2c3fd1285558e12595618c3e1a12aafc4f900fe1a542395419807e26044bf898312c225ac46794190885557626b878d0a0d556e3ce8508a3fb02bc2cb838723f952e626f94b8aab3125428a85ef2545555e38693e8aaab135c2825553853e02d2388c7070e2225daaa8ca1510d9538624394e129f1553e32e82c5258d4c7e037908d12d64c7c06448fd847e08f410283250f9d12ee38682ab06fa12ec4a088fd123e061400794a6aa9b0a843cd870d0a0e2724398554b807e12242205549893e49aaaa3c61f0c761c2c9459058a97325ac846806f08c6031c2ad94b8a89f513c82c473b89921cec2e8554580d21192aa1c2b9016955060a9856aaa7f19743aa553d8da64372961c48f089926962d992c3134954ee07c852aaa7318643d88514aa6f1fc42a9553590b2)))) (q (q (ReplayFast.packedGroup 6 0x200a0b2d4e9107900a61f984228033059400c8b4d052224dc5e089e5177a02ac16782cd072a0f0c1e3820b16c62cd41fc83510fbe294a00cc0e9143e2d8c0b284cb015600ac00c8029015a2a4c16782cd07b60f6412080df01c229c4050812f1dc6186c2e74a93943e2d8c0b280ab005600640568af5048603845498b1905f62ed43d58e9705622a9a549c0ad23020bbc56487ab060a2ed2148c0e9052129e63f59498943f03a450f829182ca2bd45568290943f0fcc0b280ab143e2ed416782cd072a29e44ab842306a20d645844a7981560594166820b059e0e54056893113ea29e45dc835d15f22cd41f0822d177a2b243e982fd10022c6435a82ef0ee22ec253cc0ab02ca0b3410582cf072a225c5de8a79159208b45704a798156059416682cf00560064056826504820bf41928b1914f21e9c1774a1f82ca2a4c50f4aa38fa61b1c4004a938f120dec055802b003202b416782cd15262a8c1ef824106022c6420b913e952702ac54982cc95c32cd41a887df062d2a8e20e83e9061208b45644a93815602b406f80e10986441444380a50a29287e3c483f3083a059405584c3015a2f045498a13125e251c4da8a1f14e20e6ca3f817901c2037c1668aa324da18644588515014a441250fc41d06f605940558a1f174239dc5de839d059e0f7c5708b3501fa0d447a9c7df063139de1f285c71ced287e20e81650156182445883e505a203a450f4a9390360fcc0568a9310d62c643ab82ee96132b241168b3482cb02bc2668b090e9a216487e8b4d10ae05945b18e77815e02ac0e78a71073639220b2c0af099a2c243a6885910ae02ac450888917422f040e7917502ca29c45518e190bba3d4a584c0ab015a2c063d880e092b70d743e9839d102e108c4ad883c95f31f6418b4aef8fe60cb2148c0ab005600641218e1f0056006457a824305212bae08e817095cb04740e44ae1969a0e5459a80af01562ef41f487df102e2be2556c2a501562a9e1538e30952f1f649b64a938eba206ca454a8992620c6253ac8170705297e408886c94b7103c1c94a53862e44442114a27881e1e0a50fc0ab00560064167824293cb02bc1e790fc929f011c94c4949854e38e249dd16328e90616869908b05260a3c25c800f030923ce4da89f28c6b13949b892888ac31394ac343bf8d6a29d2074c0ab01d238a2085c989267903a605780e92b86571cae5802901d2066c00c810b015e570c098852d2b9a1524ae395d9062613341df85c30ac256fc7af804303fa534405a88db1222247c10c821f25121b0c3178f8d1f121e843a64561805203a40cd8019021602bcae181312b9a1524ae383132b7e3d7c7c5804303fa191405a83cba102087a1dfc0e9015e5724ae6819b0996216c2e7433386460b861528291855a3f0a0afc7d3225103a60578f0d02be03a414f8a4d2ba2291c0578f4f06fa296c4f2838b14be103c31a4165815e02b40f984cb098645ac45088890bf903a60af81650216057c510829907a6297c07480411d960a64085815f14420f4c52f80e9008639da0afc15f021602bc05583df039e574405680e122d20b3c42b83be82bf0a7c05780ab02be0e540e7829111e62b82148c4c3126e46348ec833282bf057c1e48f4e82bf0b8414883cb02be0f541df43cb91521582170c2910796227c0af4291815e02ac14883cb07c6073c1708ae11e9e23ce05790e285c30aa442b82ad1fb90a4617083bf072a0f541e4829f02bf042c0578a2715ca2b841ad83f31e1a108c148895700720104479815e877f132c05780ab0392073c09585ca85c313341708751077e0e541ea83c90ac20ab47c548f1903621b22b0d5d9021602bc0568a27160a2b9457083f3102e23c454481f30be244c42ea8aef161204fc4368a1513264b642b048f195ca042c513835b015e04ec78684230522255c01c804111e6058a1dfc4cd05c21d4405780ab015a073c47889e5129e0efc54489491e190efe05683bf129224ea4a7c0af015a185c0f949498c2e571249dcaa7155a2a4c3958a5291e302bc05581cf099a0b843a880ad0c2e49b419983bf2b8a2a5c5538aad0f7f0ecc3958fdc877f02bc1548f1c866702bc0568a8905c7571478642e1815e02ac1f185c7039d0a460858a2701d22b920efc3670fee08c41984165853e293209ec62f26ad03be24a901c81d303a40ff95d901d202e4469908d2116002c00780ef03ae04f40b2417d8fda29e20b2c35b015602b449c88ef24960592077d5d3030103a605c88d711a6423446d891f2bb2042c19981df144e287c52680ef2bae0f544a78b0515ca0fcc40b835b01d205f4031806d027a0d6c84c417d929e287caec88bd02fa0b6406240e9872a576405783831e3625241918ebf00d622f407488bb05c24242035c06b00da22ea077c1df149a042c51395d9062602bc05581c902562bac1488f0d0172234c09e80ee852302ac056835f06c62acc58087ed21ca576c13f80de827b422c846813c81df02e446d891f052202bc52680ab039e166c0e480fd143e03bc0b0429185c60e0414740ef91e2262c05c88d32116423446b80ef0fba0efc7a740ef8a7a1efc3de80ef127601b445e41df8216576405c81df07a65744a8441df83be0ccc05c88d32116423446d891f2bb2042c05795d51442297c1ad9529078e0b0c52d8f1b07020b6414884b30972) (q (ReplayFast.packedGroup 6 0x47a20b5c16b2cf54e469ca90732c964e42b4dc3df04815a662bd94bea76f0d249db5697a1a64efab4ac40b07b210a27a2c6450c763d12b49c3af13ed59c63229670ad2319145db568f809619141599256ad1b29c40fb956aad171e5482451cd8a0a4734185568980964b72b43c04f02d203c40985685868e07d2b41c27b04ea0d32b40c1b7032d59fe317909cacfb051c1a6567b863e5322b3cc16901e2055ab3bc70d054e4a9a8f4c63b0e1a0a848f4800524ad59d64c389a9200d59ce0fb8a96a8db431c02586450566258ca369256ace31c1c92b566f8af612ee0d384baacdb1e543ce9056acd71e7482251e9a19e47a49df5669a19e3e22a7fcf8929fe3b2aa03c49913d6501c2395667881e0bb2803c713200d5926028827b2c9159960e99286acc700bc11d54d586465352b30c1ef2cbf0ba48d3565d882e102445756578566467c3869657213947d615b91f4acb700fc15082690c8a4caab2cd19900694276150909cacaf247c488932b05fe4a9a489c70d2656244c39a54518e0e1e3ca28565585820c8c0e083ecaca7003c087565185d207bc839564785661c34b2353a3885a4e8ab27d4bf12fd091613b824481ef03dc0cc564d88f6394ab23d6472c79592e3489102ac7758ec7bc5649863e08eab23d1e9254d59168b88924ac87109caf7564181e606d4098431d85820c72afcc5932bf158fe1918170ac7758d4b1d563d8c8a0acc398563b89123752b1cd3b3099d58de29a94eaac6b035c714500785b61da272ec47b202137f620584289beb37f423e848b1be937f6803847f1bf9394672e847d1ca156660da8bbca71b121c7014f0f8b1a566275dc58d271923d647a8ebb03563c3a75dc8f51d754dfe11c937eac670c7c11e530b80c24c2c91f563183a257e40e750cda19a02e2b17c4c90ea11cee3aa873b0ea558b6b1681af03563b12b16cf5103523b32b15c51f0a9d58a605c914f0881412e26b84d5209553a6a7492daac4f507c28256259d924b6c7b7562389ae134c7bb562183fa4262b0fcecb25b63e12b0ecf8f03563b3a9bec1fd26f9586e3a684c90b95586626e94a2ac2f134c0349418ac2b160449f539d8aea1c4c9ce56138b6616dc258843b0a0558460a6814729913c167a081a51e09583e23d8504a58f121c963560d88f6533ab05c7f50aa958262cb92feac0f1104b02d1890a11580e0229552ac0313243a955ff930255baaccc0ad23a606e4acc55fd803e00cc11d55fb89ee035218ec31d047957e60798198abef13043a955f58fee0cb2af9c7c30f9219caaf8c153069957be1f3818b07dd57b62219589a3124b62ac0c14702e1559e0a79588a133012c84c42bf857e559aaacc4e72ab14fde27193f6a6bb4d748d250af854242ba74bc29b1d2d2c263ed8b088c6b0b9431a4f7b853a3dea503c581140d44961b19124a8df1f4ca375423857a508a9fdc06f27f54b7e14f92dea0cf1e3c833446389be118a556c7db1559555e2bd95808023004c00855218faa5482a69c2a12aad33c6a698cf092db12144b6548d882a5232960c03d25814bc621692f0a2af0a848ab527d809249f2343c24d0d0d572e31595ca96331a9458c5577809e55da57cc35715f155e60289578abd70fe452f54af89be52ba478c3ff11e1558e3559562aad71f64ab5553989d254e2a78c4f129e145763f5915ca8ff0ffca3f51a38d56468a92bd257088557a627b81ef082e0352ae7c3d52b9d579e02c844c82930da40a454738fe651caaf2c14b22a5475e38f91d6abc713043a855e1890e5766aec8504a4bf497c11e55df8866133aaeec0af0b1a4992aecd1890885575e0a381f8abab102417955d38f1e1da2ae8c5750bcd572e4158722ab8f0c9c3e7558982961594ac455c58fee19b2896d12d0ef955fe31086d920c9529602d957ea68f01149a394a4a9c31e5ca705151885a4542ae1c7b10ea156fe02c80bea3a706e48e95587892649aaa94c49d24d5547e3cc8730aa0b01a4a82514d89a6120caa250b380de137c8a690b2aa13197411f54e9a29e4a02a17c79d28b9502e4c08500a7cb139c238537189de133a9b6c97f211a260448d82d9281655d29a9c90f12394be60898034a5b313543058502a3df10d48f7529989164a6290fc4eb243d4a661388e4921a14a161628752a4db06d44eb5163807a458a930c03d04d212da925d31f11954836005821ca35710c42a085b92419463626b878d0a09460624d91778cc6482a8b5c039241248c4aa15169885e15d426d893ea2c709b4a17513f80ba4982898c49b0cb6113a894c5750b6944162d884d52196547a871c0530926113285dc95f12d2258c84688d11306032404882ff0a09426685d8442a12309a414d8063007a3a5c0485081a5b60582231c47f08c53b8e02a80be9d2f232c84688cd12364d4a73bc2d9212139269f289689c33147c2b44bc1890249d23c2c79714090f3e1e792f88eff1e14260877e977b03cc0c84bb98866020c942477b829605c23bbc7770ef6133a5dac817107d2ec63ed88170e4e20f25d0c7e306312a4e3ed8a9296c738647244b4d8bb6059a59ac7f9024a463a58cc24d0eb64162584c3b315eb1cb441e4ae18faa1b04564c36110012ab61dc8217062d2a4e3968817074e20f2538c3632809294e1b086c7100d287e26684c3015a27968bb82ee926f04fc0b0429193ea) (ReplayFast.packedGroup 6 0x592e03e964aae63068c1be94a7001e05fa6fcc48708f612246fc572f88f63baa92bc7070c761e2c92b572d8b32133a96ad39d035e4b5248cc91926f95cae41896f4ae53507c4d4898723195c9e700847f201d5c966ff847f20195c8e23d90149bf7409c23d900e9bef37ec21c95071bed5c861a386a0a29f4a048a7927cae3f40e4b8ec47d20195c6eb8d971d08fa37dab8ece032e37122c23f9010822325944768110ae331fdc8c7571780f211d2950d2a125b516be2ba85aeac9f593c8c65715805e007409b534f892a4d3a998c62f2661397672e9713a05211f48005711855a3f9ab87c7070f1a1ccab86c7070f1a1cc2b85c4e52e130b94802d00501695c1eb048198ae0b3aa423d8ea4a5c702d446d88d3123e423497193baae07206494554a1a9421412b80d1f1223a22c215fc1af057d5bfeb7e87ef0e055bf638187010c4219d2b7dc37d0346061496a46518cc219443e756f98c364852b7bc07f08e15bd602285cb0b9e14b40cd9628ade716340df85cea41f186c90753878c2a4e1ab78c63f26ad5baeb758f78addb595c46d51b7ab5a46dc18656eb85160114b758f8b0f36550c46d89a92dda11e423d8f6d00fe13ccabe84731f1a5bbe33c84d7200d5bb61458f8b0f36011415c954311aa2604a8b92ef2dd602c47b68f8d290a0392b75c28b1f160114aa188d712c653e47c456e9a08a18fc7e156e783463d5ab65c0f12d95585623f90a0a067136cb0a44b584e212d2805d00b20655b963c7879920655b8e21b82050069402e23e900aadc31b0464956d3941e21aa4d5c86d1356183aa0fc4d72da54bbea0f94ce863b26044c192ef06391c461ce830c8e1f1c3c38856df86ca0d32b6ec961218d5b6e00593baadb31384b0a56d781ea153ab6ac37d290d5b3e3c7870725b643b48fa47738ee61de437d54abad9e52ac95656d38e0e1da24d1c9a30e6d59c63c6967093434b6c4d096ceada3156c0e995d0ad9f15ec29a81a10b615b3618f8132ad8f15b4303540ba792502ab5fc2b710721cdab55c2db0e2607f494956218c7e0a6cb1056a78b024f224ccc99911ee4202a82c069007e5414048569f827e41eaa82d4a308ca541409f96c6a8b71354a2d5661966a0cbc3f985d2ac77094c142428b85163de2b12c51f20b604bab0fc7f50a9d4f36216896b279a24fab0bc70709ba24faaa5c70709ba25ca9f6c03f218e1914159826912d2426446893ec932314cc2978990aa8f0adc41c9450aa2705641329512851758d4b1d828b2d3d4e463058501296626022c2c58512f14bf69e48980a4f720ac1c851ed8d2e11da18ec06909a600fc4c0897f1306585c4b0896b119e552c221954525fa0242145c28b1f1651b479f428b9f163754145927b2a2e3e343cd850509aa47b403f8f872cc212cc279803f0542534c92b862f2a8e552c4b3919f0e6659a434784770ace09149c8831d2d45551eb30807f00ae13cc2968f890d1e11dc2b38245272253fc765831f048208f401780bd026d53fe29a8f84a3db545c7c695ab0f36142428284d50962015c8f6896712be467c84595ab29a61e6c28284d50a121824b5d96bf1062551ca7f81c30a96173c2c3902f23ae3e52a7fc5050962587a8f6c60909e601fcaa5852d288a551ca7f868f08ee58943cd96bb23da587ab12c1c32c4a1732b0fcf4f1e1a3b2c1be819f243153feaa5852d21a253fc7ca81c323ed49ee6ea8f8b130249ec4b0954b22e21e6c01f84430c5e14b4b5d961f2d4e5a8e7c288391e9d49ee6ea8f8b13022584aa5852d22e225fc3cd96bb24f61354aa356258b0e439aaa3c8311f0e161cb55527ba2e210b438693c92d7615cc41885d10b9606f478696150c2e3e1a145c28b28d63db2145c981130e25fc8b8891b12c224a44d4927b0516588caa3803f088618cc32096cf2a95551eb11803f13022584221862f2a9614b47c9954725b65a9c769428ba4f600fc4c08961088618bcaa5852d22e21e6c21687572d4658947b796a70e1a5aec14585a312e549ee01f898112c2110c31986412a96261c4d48929123645c44bf879b085a56ac14596cd24f6551ab67c79b085a49eaaa3c03f1302258422186330c82552c4bf896b22e21e6c7bb8f592a8e12dca519545056e1ccc28c91a3106a4a2ab66c7571eda00fc4c08961088618cc320954b12fe25ac8b8879b085a12dca5195450a32468c4de89d12d7620549e456a3807e26044b084430e1a0a84b5156cb81e607d2b64ca710d9d5b1e83d899523455b16b5e85cea1cf466409b813106d2439ab61c2691f855b06102862cad7f1e6c0de858d288a173c29688312a9643b4b5d56bd90625aeaaa3c0692a8d5aee38682a10e655ae614e90a6ad6f099412056b584ce4742b59c1c12b2d5ac628e928a9aaf27dc6ab54118b0e5042b57c0d10efd5ab615b88390e0e1ccab55c6170b955a9e02b82c12d4d5aa63bc8476ad4f070419196a5826e00bc121538b836a4e2a8e8c61f23a21a0aaa3c4d3007e26044bf898312c225ac467954b08865514a5180910fc2092c28c9546a8db1e6ca36527b8e0e0a8416d9487127e1ccc18695ad0ed6205c1ce851b24f651dab51c6330c8200fc3cd842d28d6134c25b898112fe45c44b0897312d61cccaa5851b102a5514b50c9d1137a468ab4fd63501c95a76383968f1f6559eeb2b8966a1934324b3b51e98f32))) (q (ReplayFast.packedGroup 6 0x4e3e0a3948c829f053c9c7523b89f648ea106c04704194e260579388a60710c49815419891650629d9c4c92765424e1509092b04700fc25a58218a664742546c26900724d0c84188d700162a32c0fc0530cc609fc228823d166a46f2c0ec8710ef92656846896b1329606e037887709ea04e63c1877d05aa19e409c541f8f1a507ac0cc079280d574e38384e12ba5585e21796169cef00040028e76b02f011423d92eeb02b198cac357b5af6a5edac09c49f23a946262439189258d604601e826901214c5e3269316af530164bd457c5840a1a54be2455988020d7c124815b0ab14af601f88cf12c64af4a66490b89a6120c485580f858a1d3abd2c7932f49603689682eab017016489854bb8e0e52eac04c7cd0f8a154ac03c49b243d60162a4980380ba4b0ac00c495243d4f0627293c0a49b122c926553d8ee254f2b84c2ad2e115ffe23797fda99643e2bfdc4d929c20004a3457f98efa0bba940c535035652d494057f78f1619f438384dd0ed13a96752847d1d5d5a6eb4d823eafeb19148a756e99e8a5ba2bf9c41505e539560228e549c7b5fcc71e4e559caa02e2bf9c63b0c7e38fabf8c609296d5fbe3ba825f0c4d0e1e2cb8386afdb561c249807928265f52bf5d52d2b7e1d2c2e8531daa5a1d34296931cafd34e9c87557e78c4619ba971c2b905b24b8a9b8c593015e10cc9b857e5858e4aaabf1c0170106436c22757e18e0e1e3c8fa57df886243a2beec1e90c054f8e2c78591099213d443b87a329ee1d3c3be885127c55f6e16397d990b253dabebc61924295f56ac3929b21c55aa62fb96a8afa71e5426b8506afa300e405c57cf8376565aafdc0732bf55f3612d86290d395aae14d96aaa7571fac9d5556b820655aabe5c36f0ef5512e18b944b04e55a8630f96a0af9314443a857c78cd254a2722c05b0646090a70dce451c26068470d57c58e3618b2959c14d03120464959545facea517abe1c06909a61224a0c92c6af834e9cac357bf8862518abdec79521622624284561dac3a38babddc66900be08fabdcc85729ed4926293814f01f52406480892124915d2e47d891b2e9625caa2cd459229950de46a9543000e50dabdbc07f09e611ca0c0c8fb03015ed633c9006af67545c3ca89812c4e246cbd8c005214d58861359620af5f0a7cb8557ad8e32518abd5c96911ba580abd4c65b0922113a861c48d21855e9e42c82c8af4b429c16d91dfa3be0c2abd1c05f04815e8627d80e0af3f27cc401579d81820382a58c04526ae02d40cd94b0af37196c3a65799831a073abcbc0632ae95e5623d806f0f360b64a3457938e9619d267ac29d19e95e4605e8bf4acef421cb3b578f8f3a09c425b578d8c5e5532bc5d17121395e2623c90eaa85f0b64a175787897216d2babc1fd008e5d5abc2c4fb0c395e0e3ef8bb4af0305dc0e5577f82e604babbec2c7017d5dee04b8172adef04c41b48136a5ab0aa496a559180fe13cc21980ad2dee11cc8cc86932b214c5e32c9316aee71224bb9538da71a37c2b2cc07f09e610cc05696f72b0a5962a5fc00d297d5a06317852d08a10e1e07983872d0121ee42488b51162202c43d834caef312448bb54338f9650cabbbd0f90ba1189e313869aaeeb1fdc3e75773891a3fd2bb8d70f233e261c500576fad3225fa4e6c23f04061a844e6576d81e6073a151c2a3254d5dae25f85d0a27f19a489f566186d25982bb4c1e901a9395672a88d6aecf20c42db561b90ae586aa49c8570ea94de61bd94928a734de429c549383d2524abb2c0f32d015d8e3118722a5d31f1c2b549d58e0e13743b489d313aa246c4b792e927755d864e3970cab0718bc995550b8086542a986ccad04124c3423b537d8e26560c9be46c98d761b24995575fac4e000493ad4cf284e49d2baecadf042a2bdabadc14b0add5d661e18196aeaf0c5410f43cb83520c541e580b893932724b864fb7854e4caa7d7cfaf1f6e11f47d44faf88f6121c7d7575588f6121c8105009aeaa40c423e9008aeab11ec243901eaea7394c23e8e62ace3012cb3856898e265b628c4d1892d114ed602593b526f939564b184449ca3394423d84871ca95c4eb8984871cb95d463058e2cae9f135c26a8e709e3f067478f4ec1828e4c9275ecebd034606bc76056f38b0e185cb7954ffa9fe3b2a988c8d726221d32ba6c2151f81246648c9688ade7215cb7a486190b65bca427c84f10c1520e3e287228e7f1cfc2e54c7598ea31cc3568c76852b0c8c14a4d9999e236646ca86b519e50a5602d948283071fd42a787cd0ce505fe0bf8183001e12e414a56e7adce3c4aa00d401032d5a961ef8134abbf14d481d4f579eae06bc7c8548388861104317852d2d494f9603c849727c94f362699482a57f524412e834c827b1d54b17813d0b9d0c762698045130225fc4c188d512c2233c95f831d088611049e687e10a5e1c3aab4d5692bbe12a2ba5c4b109664922ba4c8f702c15d1e26485d09d73135c75c570b8e265c2aba2c6a10df504f60cd813ca3ef18548fb57439f2206947895741893211c2b02d60508855cfe42287cea95f218c3a9473b90c61cea4cad4af2a1e4f3c84a824d20b226545a6573d881a1e0a939c1b724e55c2e022970aae77074c9e75739832e03e43e751ff80b6009403d91feae6f1254273920eae6b2ee48e4531192c64c42b99d16110d9) (q (ReplayFast.packedGroup 6 0x576c455469f914a1eb46f984a70d3d620e7a598831ec162161b480dd02e51a7e34f8d08b10302ac0cd9403166a0da45779881287e3af41138255012e41bac40c19b06d22bbca018121310208b405f5881a806066c0909881017d620e0d38f08b103227c44d836930da61e4205819b28062ef49e58daf30ff33bc3818df2b0fb002c949587b8c16617a67cccf90b5a341ac3cc369085161de1b49875881210a2c21c36906560cb412a87c504115c261b48255006a0cac028816cadf70aa4b7d56e7881607d2a38c40904ba5b7a686c369022634328f6c08309e247b2a29d86f1c1d3c7e101823e9d7b13142e64e1badce38c26c8cd911c363af40d58f1e9c37364470d4fff822605c27f7c4e50e0e5c227f5cc2d18b60e9c64141678bc6059a788c43b1ffd30466088c71042630aa63cd71708e213c46564c6f9136229c2e9498f8cba1c0a0a1c3610286178c4c74c6d98da31e42d38c6e9be73d5478881a71f1d34567888e2f1eaa0df468a4d999bea37cc7f584831fdd34561548c269a1f343c1b495229a1f04843518b3519de33c4310844d0cd933c668a8d9919e21acc3658d0ea80341a48bccbb90d3541a634b871909e2383c3c14e1d9c3a326c60c86ad1835326e3638c9a9c3b307465086b11939385e3a8962f28a52c162058d96950318045fe8fd8874b45e45828b57074a2a02639cc730d661b2c60c4c7398221ad46394c61813605ca62ccc590d663182295c52b105e1f3a707c40d2dbd36ce08996e304aa10cc34e4db18812097cb6f4d159b3233c46d986b71a29365ea0081f09b2b1884c37846b0d3931de63b8c1d0d6e32724f3cd1f09511aee4f386bb1b2e1ae46ca4daf814641ba6d6c62f308641a26c9c11d20e136466c88d931c1e069c70b4d93833e38726c8c1a91d79344660886c118ed342668494709a1b0cbc3e380fa9a13342435486c30d7e3442684cd090d661adc6864d099a121b2c6d74d8f9b1e36446d686c51b5d364635986af1b61363e6c98d8f0d5a364235dc6bb0d7e36caa00d401032161ce64b8c5f074e30c2c37c25b30dd610e36086b915a541a656a8bcd0d7a2eea685cd0b20d236c4c218daeb0e316b42d58b84b0df098412a4df39bea37cac36c369190f101c2144c85880e0e325fecbfd190e32142f18c8e990f17742ed8c8697fb2ffc5fe85d9180d61ae3d98e46af7b182cbde586988d215b2737c2b5056e39bac33cc2f1872169c61652f9a6fe57d212ac12125f1094612a8250a75b205c1ff947b14260a849d657f384a60344bf9559386e654c40509592b0cb206c8b082db2915618ea4a8476aec35a64bb058618e42133a917c619245d27264e4918c8e7f50c439f952ca9c7161c0e185490c2e17329aed6cb26b91e46037848117821e44a71499989be543cc0d855b09924aba485c4d3007e11fc03493cd121626044bf898312c225ac467844129460244297813f06be26642af532f807e4cbc8e7413980de137c09c585f89b24db4a5e585d92364f2416d985b80264efa93ac79124e92106116884084a3094401a58598faa1ae4400486f8eba100c4008a0f10dd60ae322982ab0af14d4a5b58558f4a1452c29c7ad04415dce2ba92fca18302b427c90c0ae7f1f649dc9329a75a27ca110c2212652214432c875484431d3c3a886590c9a5cfa10dc221000a086a6f1d8512ee6378ac28c26b04d2381ac27c6450c7a3feac26d087051d3c961be8f249e2f3e841be8f16a37346e47b2584b8a9a54b2675c7c319d561263128208b08f1f343e48598ae5b0df47844cc78f861f2433a4cbb998a32ec3ae8cc68c5700cc10487cd0f9218acb9658458f9a1f142a758438d623432c1fc433307d342ec2198451a161a9c68758458d821ad46d658438d8e1ab435c8d08b083206c43551b9a3723d1c31f8f66b07f139c26751b98c7646e22b7c6e1228d11b68cc803508da05542b7583d810e05caba6c6c32e993b8e0e08ee2a8730e2c1c680f30b2e4e229f5c34706820a0a94cc03f25314dde21893e126ed07ae2c99439271607acbe793eaabf345c439b4741a7c21d049875273a79e26249e651558b2657e49399154b0771c6427a930eb0731e0c3be825f0d3960de02e93a7089d60d625f9302b0670b1c05e95db0265538ea1394e2b0632724aae57bfa40a5efac17c615305b13a428a51018fe24402c15c2bd1ca9253e037894ea0e70ba48394ee3858e3b8aa6bd4cd119a2584960514185ce47226b9c817107a535c1c148438d820854b49484186ce2bba3dbc8410f6e210a6b8c6b9292d352e1b3834c98af102c0fc4c53845a576a1dbcc53073e0ee41db8c6698a7315c62983bd1ae5315e1d383a518ad2c761dc83a71ae12b6e2768514959f314417f8ca4956f1f648a093b895672acc56d8ab705f62b3a56dc30505ee2c72559cafd15660bfc56d4cb39a9632cc2ec8cb89a97176c2ee8d4ab0530e641d983ab1ae5609e1a1834b02e55376a6e8fdcafdb014cbf658258f2a12da854c03d04d242a2be2c053092601e4054578384d25dce1388fc0adcb0e8cbc1567986b651d29c6d7732719592e13b964aa69f1ea49a75033885e40cab36c79b2dc937e63cd966c9beb37e46fa495b87e6256a98ac42f2629419e2729066ab4b0a6cad246558caa5f12a46c0d92dd551260799448a707163c9c1407580ea59e2551c3611545) (ReplayFast.packedGroup 6 0x301e050817297f730ec2ee8bfa976318bc59a8c45187230b461d8c271846205cc328a0320fa2ec46034c4598ba31143aa4c5d85423f72622c7ad18892936aed820b06d21fb41978b35149a30e46168c3b14a2308c3ee8c5d1812088c12a809905121b843798c33186a1d64126872723a1317617f88a518690e9634f814315ca0074c3b8e0f30da0e9463795db18be08c44528c5d1846302417f8c3498df2cd41b48c6f18bf317c623828d186131beafa8231187e31761508fdd0cba311614f8e46987f30e46168c3b184e308c61b8c090fba61944f88ac8874b1a7c0a18ae5003a61b4c39986d0d3e050c57283a51c1e2cd41b487f7065e57d4115988d02e530f6375817c980f48f46174c05987a313c1d38c2298071f5c3ee8ca697f730e461d8c3714be2fe650787fe8287364c0a14acf86c20924139414382862cd45fc8c6f159d2fe644f88a90ba52b3e1b4814330ee007434f8d0d280650fc9e58299159e2cd4c4480ab30f20fc4707986d06262fe430d88a102e636bcba3976b0ba2028404b8cef0e061e0c2629709198207ec11395851f8240a47fa9045202211ec32290bc97f3174c62e8c8f1082206c5fd4acf828602ac59a83690c1259842e98ebd287e2bbc113977b04a9050e00e987907e261dc7078b3506d2050c3f9947315de4d3443288a11136227c4078bf917f62b3c6208c7f05fe304a5fdcc8f188a31ec6468c8b182a1f5c3ae96d317e31b1c5644acf82861fcca39836915de4d34432880f0f96227c44d88a130f244cc00e840b07e261dc707986d17e22fe46878bfb18061f5c5674c03989a328417f8c1c97ff021c0714bfb8baa416c5fe4acf8ffe27c48b088f1159e30825fcd47306d22bbc02b8841017d2fc65fc8c6918ca318c2ee886d142a27d46b88a5318be08c460741438d3e0074c3c840b07e261dc7078b351a52500c07e8d7b26b6050c5fd8bf5180a1f745ff87ff1806576c0be88a504fe300417f8bf097ff1f7460389f113e645844c5919314be30042ea88a917fa2ffc82d85a70a2e14f20a1c69f1a524d6cc3b8d7b06d22cd4c4480ab1a1a007470781431b3e310452a8c4f0146025c61f92f9188e10ec7f88ff710723f226cfce0f003a1a7c69494031af64d6c0a1986d30ee343470d8369166a622405580a10146025c78992f92e12610c113828d186230ac616843b1eca367cc3388a91e2b229c3814f13824202ac59a8033311632f616580be82872cd49a695db0142025c65e95b714d229fc5428a4b028629aa70dca5d187a386c04b8cbc9c37386c61380a105ee303a70dcb350156623c1654dab9e4a3f726cfcf2306fa3f2a6bdc3691af605ca63bcd8f0d7531ce6398c769af71a8c1b4869f1a5200740be8d7b2bea0a146c780a30d75363e6c786c32625363e64a86cb182d35eea018b350156383cc36988f0d3e6244694c11d03992bae6948e73056e391a34fc36915d61a7a688c6a30d3a3422638c58d0b9531863ff8a0f11e11aee6888c708d3f61b4c3c840b06d21a7a00ed879081661b41b4819b003a1a7e5de8170843f1aec6c7401d843e2284454819b30ee383c59a83691a1a1a7c0558d7b098e318405f8017003a5c22630cb35043e22840cd8d7b2e8e131c1b48e0f30ee22a434f80ab30f24f2c6cf9843114e22a4630809727d661fa6bdc369166a383cc3b821f1152228434f88a730f235ec6d593cb0e9a54646d780a10e0633bc7cd4d7b86d22cd47079877043e22a4450869f1af636ae0cd934b31220caa6bdc369166a383cc3b821f1152228434f88a730f235ec6bf8d9f86d24f2c59a986d1c1e61dc10f88a911421a7c05588a7044e08b4c3f8c61311605c26bfc725059535ee1b493cb05322cd40cd98890156185c30d976b0ba254640b88783098a162482d80a3012e02843818cef04aa11c41138fc11f3a3d947bf97132ce11a7e0cd8b632e8e5dac3c1869f19834b944ecd3cb0ea1087e0cd9879081661dc707986d166a500c5de821f16c6174ca2189d910ae227c3c1869f859e386c66082ab1af61a7c78a4d7b8556068c34f8e3299830a847ac869f8f1e0b6c68e421fb0da61e4205819b28062ef408981211c1e2cd41b480ab3102174cc42988931061a7c219935b00f24be412a80a3043e32f47c88fdd034e3c4a65ec0ab269a610a10fc19b0ba6087c3228cbd1e82089c05f4cbd997a16a42d6843b1b1932f66608d7b197a367c0bc88391e3933062d58d7f198236860bc8f0c843f087c6cecd9d0b5216ac6d04d9d9b3a16b46d5421f8336174c05f81fb06260a6411395db1e8222ac0258789043e2444487896713961cc43838f93290a37cca7c90248d3f61b4c3c840b0336500cc408e0f0d3e62441b4817306d24f2c0cd8bbd166a174c05580a3012e0284c4987a71156576c113988ab12705f46f98d092f9a1a7421b8254b11354b49e595be8d3f62140cd988130da61e42059403177a383c1b4869f31224f2cc44819b166a174c1b4934d065a576c05180a10f8a22ac35087ad1a1237cac48c121017d622659a80ab06d24f2cc44988f844e623604b988b8652044c09082552dc6131426395b70a5562261b4832d2bb61f1445586a10f6a028c05086fe8d3f62140cd8b35310261b4c3c840b28062ef40908e0f06d21a7ac43d6eb01c51a7e0cd85d3017e038c9e5952d31065bac9a693eb0d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc61b8c2b186230e46168c27149e302463b88d30faa10ec393881706c230d4402889313e227cc61d916113160ffc436947b273a14ea199c16d003a0ccca0142bd857a5fd2622c8a90a55310e8378daf003a0da40be8171084a229444780a1012e2fe437e4c418b5635aa61fcc3f1ace16a46b14c3f8b5a16ac6af4a479b3a291a608d867187e30446a74c3f8b5a16ac69f4c13988230fc2d585a7182531066808d070b52307a1c3d765070e4bfa61fccf9182930462d48d469567287c5594bf9803a0c9c089812107a60f041eb8db12dbe096c55384cd105e47bc559986e899b1334ac64aa78996131401a452b8e0641e437c425585c22a9c70f4195803a0c9c089812107820f5c1b488fd30325d6c295409986d23ffc04c409d8b1a162407d4099832a00741ea83d70132027430a905b0a4a5dda04ec369003a0f5c1ea8195149a29b404c95b72f9604841e08ebb07a64d6cbb586172dce5d6c03c84252922027204cc195112a00741b4825501312b9602692aa813b02749558bfa84ab0c9c0b84099803a0f5c1ea8a4d14da4d6cba383d307820da412a80990662048421288fd886e5b7c92e8207006902663e484370f9a014447e809914db132c2e84255a05e14aa0cac01d07aa0f5c52685d28133014404c933a82db00741e983d502da293439d416d803a0f541e9935b032a05b412a4195809a02fa0b6c01d07ae0f041ea83d302da58040ca840b2dbd095661f801d07ae0f4c0b68e0f17f20da4afb960126b6304412a8bfb08125b7a12ac0a3012e02841eb83d30eaa298c5728a6d07aa0da43d287af01b61d4c452871b0c4e31dc86a82550ef62ff47368eb72b76406a61fc369003a0f5c1e995f72c0205b4707935b17f230443aa8c05114a2fd405080a31a1236c45fd87a50c4e1d4a12ac32304120952608c40b2be217f40fa4c058f5a1d525fdc0e1012e03525fcc01d07ae0f4c4548754949b0da4092817082db293400e83d707a61d541b487b102da027478f814906d205c41b4801d07ae0f4c3aa83470f6205b404e845307aa1cec05f8a4d1e3e028c92e87ad114a224cb008ae514da57dc1e0811330de5d94a488d0908e63f045fa8c112e2639341588c3e97eb3e3c79781a51c5d05b60728ee302d92fce29a8ebe97630a6c71d4ae5899a1d4a53ece152212397a536c4c70ea5298eafb96010c05293600e83d707a61d54050801d06d205b43d6917a948f325c63e85a7191100761b4801d142f0d1c21449ab9022177420289aa87fb0ff48b341e18baa078234fc5dd080a297a1dfc3a917690b4e3ff92170c1d050e52e8a69150a29fc3eb8c60803b0b4c351817d05a61a7c0a18ae51a1a00741df809f8d460da414289c5013e0264053823104461aec43f86bf14fe29f401a487f94e6006401a46bb94c6299401a43bf85a61a7c0a18ae5003a21fc1df8d8f0d76028c536446b88d6305c3538c1888d71ad43608c90877f1a7c0a18ae5149a2cd443f82d30d46343400e8e0f30da0da450b846b077e2ec41b487f7065e57d41158b3531150efe53e83bf148d1e1e25e87869763026c536c51101c911ae3fb91130c42436c219846b08d21db497c84cb0a55285e1b487f72bea08e49e58a4d05a61a8c34f814315ca007459a844d18e6445ca7b90da90ff0b4c34f814315ca0074c3b8b3506d2285c3fb95f510fe0cba50bca1705a5293659a801d0d3e050c57282d306d22bbc899889f30ee1fcc43f8a4d02421a8c11189c50132029c10f80e91b65293659a9877003a1a7c0a18ae505a61fcc1b48aef2266227c43f8a179b5e33ba43fc1210d4608ac1188e1d2226188434d9069222e10cc0748db31b2a1132169c2d311360b4c450913302420da457787f30d3e050c5728d0d003a61e420598771c1e227c43f85d517fa05cc0518097014203a4526905b2b6e5b8c8d387cb2e124be4070870309ce4354a0095852df2219243fc36915de05cc1b480a3012e0284074887f305a3f6481f8703131e4f2c9bf8e6f14a121fe07095fb1f0d0e963ae948a85a721fcc368e0f30f2007434f8143074a285c837940314da0b4c45587ad1f1129b659a822701d2622c03c88ab044e2b942058a4d14da180481f87ad059d29b659a975b22ea6232526c5d52eb62ff243fca1706d20e949e5869f02862b94686801d30f2102cc3b8e0f30da2cd43f695db065e089c11688a502fa05cc526887f2eb62ff4536487f881645d4300988b2a36026c3e6852510fe1bf2536c5d3206e6234adc8a6c949b10cc8d3807901c245b4b844a1786d20e949e5869f02862b9400e987908160fc4c3b8e0f30da2cd445488a7149a285c6208bf518a231346238c4b0fc22ec46058ac913e2458452f947b0baa178c3ab87591886312482d975b0f9a11a4381869a942f0da459a83f12796293450b8c9918fa324c64a919318062fe250bc36907e24f2c52687db142e32846528bf31762306a5f9cac913e2458416d947a942f0da41f893cb149a285c5d882ff18412ec611680a127d5285e393875d2326285450b89f513c21e7c27d82ff292e307405080e4949b319c6558c4f192e328c653881b0eba21ac50a89f5292d0e96c369877003a1a7c0a18ae51c1e0e945d8829d074a2cd4c36801d0d3e050c5728e0f30ee2ec47f587e1180a61e420583f106d22fcc5268bfb185e22a461a82ff1812) (q (ReplayFast.packedGroup 6 0xf4c6ae83690242044c622828d1add029e04d809f032a2254454801d084a02641e983d5072a0ffc40d80a713e207544358a13128e51fc0d283872dbe19bc0ef825302421dfc05f8e328cdf00741e988a9112a1094559836902e205cc00e83230226048444a88a9084a293404c87f707a60f541eb836911fa2a346268c450efe38ca1c3c89511520074212836920f229b20eac333003a0f5c3ae875903aa09941c38d6d1b6236da0eac099003a0f5c1b481d51ad2344c118825301420a0a0eacdb120f2336a053c94522c219ba04dc09f032a22544548a4d066600741e083d7072a029c04d89f1128a45840ea85ad1b7619bc6c041d59b5235f440d947f11e20ff40bb85d52dce32fa053cdb90b5a369204dc09f032a22a400e8a4d07a60f041eb836903aa026c49c8db117f216b467e8da3014e2fc46c34bf99152075468b8db5014e366c5f8c6b30ffd24e649c85ad1ab235ac1468d809273350c6b0828d1af9026e00e83d7149a22a40ea809f032a2254212836904ca05c40b98ac90d961ad449c85ad1b0e026c6d1493984ca2254454801d084a29341eb83871b4d07563eb87d31b4d027e44a88a9003a1094526833307a60f541e083d7072a0da46058bf1186a027c1468c4a813f00741ca83d5084a22a41b483d707820f4c1998a4d112a302c5f88ca1186a3294651881703aa27c43e980991b6224e460d81df04a6044c04f87fe9273326c56441d587fe25148b0828d28fe23c44358c4b02ee17543ab96e705da3004123825303aa306c1b0893897e30da400e839507ae0f041ea83d30666293421288a9112a302c5fc8c37187230ec3e9881707fe2fc44f8916110d6464c3ac8c231b6230ca5f8cc3717e2303c6044bf997f20da400e839507ae0f041ea83d30666293421288a9112a302c6088ca7190632ac6018c2113e2306460f8c0fa0f2029c6074c2190360ffc8b0828d10d6313c3ac8db1193d304640b872b107a300c3e98c8097f300741eb83d507a60ccc50489f517f20c146084c1984ca2254454801d084a293419983d507ae329c1c38c82982330dc5518c3897f3280c8b08369003a0e541eb83c107aa0f4c1998a4d084a22a444a8c0b18222fe461d8c0907fe51ec83c87591865304660f8cab20f20ffc40d886b0eb2327a5fcca0322c20da400e839507ae0f041ea83d30666293421288a9112a302c6088c2117f20ffca3d8db10eb23062608ca0322c20da400e839507ae0f041ea83d30666293421288a9112a302c83c80a71822327465483ff0eb251ea608ca0913ea1f4c607c7ff0d8a31d2605cc2718c6319c6348c5b18ca1cac4088c03107a28244fa8aa3181e41e40538c590ffd2fe61468c0a94db5b7c1308bf902e119be00e83d7072a0ffc40d83fd28fe23c443581770baa5b9c65d8cc51b621d646614387803a0f5c1b487d717e22b2436586b51b3636d40b881730137026c5fc40a7814e05ca0cac36902e20e1c00e88951152109452683d307aa0f5c1b497470c2e05cc9a2801d07ae0f54536976b2e8e0c8c089812101321fdc1b488fd205e06543374bb1889a19ca546d5b715190e1e1b49523070e291e1b48c06870f007444a88a9084a0ccc1b4817324ba2fe43808cf120710cce453801d28060c8c08981250242026461e87f7114a0f4c1ea83c107ae0e541b485d320de05f487b8425111e025c55988fd070e31341998a471cbe3ef4ae68c2d1872309c61d92df0fba0ffca754a47853e2ec2199c8fd0ba630441998c13187e578c32d94070a2a311c1828a46988f311c7124c3f8fee19d4218830505ee311461f8a46989b3b8cadf8674988f0a947824c45881251c4a484a8d886210dc70b867494fb02fc06f4111809249f429a8110948f31fc64585a7194527fe47a8a7c8133293404c4451a2763b1a04cc01d07a60f54a018121017e0262199c9ff18d905b66cc8df51bd9026604c8daf28060484228801d06460ccc0b683d307aa0f5c1b48c07188e291c21288a7189a31147398fc11c9a0acc5468d410b5a30c2623c3692806048400e8323180e02646d78451066605b41e983d507ae311c71b8e4f29fa314421288a71889311e0b68333003a500c1918daf06d2301c04c8e3d188e317c62e8c4898bf0f4c1ea83d712923042623c16d003a500c19183331c7a36bc1b48c0701320f4c1ea83d71c7e311c6288c5d8a263c52628cc110426304a623c16d1891310e06d96ea81330ccc04c8e2b003a500c09083d307aa02fa546cd3d1a8e10ec6aa49ff93fe16b42d48d8c93ff36242d58d848a7723cc5da433386d205c41998c431b5e02640b6801d07a60f541e083d706d20484089832308a2301c29d89ff08a22a34ba18bbd2eca2c140668aa7214a34247cd4a8d985630c46168c771e2127fe05887031fee31242898c111f2114ee6d7812108a2007419180fd0666310c04c816d07a60f541e083d706d214ec62389ff151a31443d98702951b007419383230226048405883d507820da40ac8fc117ea613c54680af177a0e1c703840b11f927fe1b4801d07ae0f041ea83d302da36bc62183330646048422880fd0a76311c04c8f6113fe18ec6a986cb199d31460588c491ec1311e6088c47189b22a46774c47834a02c46238045016a235c4b18c490a261c0c7e096e927aa16b46aa4c49add60382623cf651e1231142058bbc8a77) (ReplayFast.packedGroup 6 0x252a712c08108ed386e1388fe283bb4dec06a414186aa3d4a061c0c30282077270bc109020a28b2707c6451f01381e05480e29beb5c1474e4ded9496296410a8a7288a327fc163948d08a23d823f1c7e3042a512a6ddc13b2ac936e602594a09b6f097c1a64db58dce128a6d9d1651bf936c63be825f0f0536bebe6869d086e00d26d4c7190f421df26d3c543237d36963d694929b471eb4422874c9b3f0ae416c92e31b3b1c340028001216934ee0258d3a9b37205cb9f4d9981ba0952612c3a318493656029844c8217042cab744bf897e43026c9c1fb2d6d217642e97469b1f4074951801721cd36362c588210ba1355e6ab8d249b1320c4afc4547a9524d0a265d0e30a82151cac380790926014c265858b28261f3a6c3c76f115d3616aa1918529793606029849f2a921134327865f0a8240bc42785ce9afb4234383893f001a42c20cec19d1e1935ee2a08d6fa05e58e26b6c6952d8135ae8178541240a4c3a602c859180935a6ac083692c8645926b3c345068207e26b1c1bd01b207ca6b0c1090631357e2d396e49abb0d041a2818b03e93566b528130897f162426584bf262d354e9f0983a9a930c246a44d4f84ca0c0c18491f316062bfca9e86b515f535262628031017a292c1da839b15ae2af49b190fc956f0d5c55b4d45898e10dc21a84bd0cc21b5cc0e87ce90bf211442891ee909b213442f91ee81371e6c04d4d438912350a312c6250615350e01f93ee99270a6c6494d4184d200f4640473b838e1cea476c0eb0af614d496d895f12ca422c47690cb24ed34fe1a38341051134f60228863268a1d3414c93309a7718fc99545f98bf25502699c24d0ec64162195c11d065534a68f8911d115d344e1fa815e9a1f164c0c94d0d8c1615d48824985a196261496c4d0780f212640544d0385b25172680c48124e933fe27d80e298fb0acc1348c7c99f71824c1845bd8b7a1d3267cd43125c933c614f92ee99cb120c9794ce1895a557a66bc06309b200fc24490ba999b21dc7ec4cc58a4a17dc2cc43fd902e0ff2661c36d04a60a0a660c0d101bd32fe0689122997719c4a964181aa1a07642c080eb03022382654c0f5195132ae2b184769953016c0e283230a8604da653c4e90b1e133a42ec4c910ba4e4a652c48900c64af44718dee9947123c9834c9f815601342364c9d8f2609c4a0a4c9b80c64a6264ccd3b23f633ca64bc0830d2e11ca649c2db26f9275633e82db13a9324627c85be991f0b14a1f4c8daa2e47448a64c898f36605a641c7f10a42154a48ec62f25c9191e3d693208b0b477cad2450188f6135c3ca804b085a0b6cad2871326fa5aac9da891d123e246c33f864712c6261c4e984410a021dac28d859d0bae20642c24c8180c6533446f90b098ff1a3cbff4c7d8f1e505263dc79b019531de0a2817098eb127c8bb4c738e1a47d22dfc5c50b7e17249114c6f8a8e46aa636d5290c425f52634d24b0121319e24d844e98cb0a7cbd8955298c701742299383012d269641c89a498c312b4a8e4c5f8e32187462ec4f50f4647e24d5c5a71355316e2d58c598776042461b49098fae059c484880297f72fec0724c51882a59f2627c7df075e0c5a626c36b0fda497caed4337866e0cec2114a1986e6564c050953104160d2c4fb86a30511265e2f1840502ce297c4cb8a188c1f176c5a692130c1d311e3f68fde988b062c61fc0d103e530f60c5918298771fb41b5833082ab0554a7941238a3e048a1e8c3d127cd30de3ee8319126a231c4c68a0d0a7a1ef441f4c33853a521a616d34d0cd24b4ca1885c92509308609881350646073a60fc4e7092e145260cc5c50a9d170e2e1854e982311fcaa24c0f8e2613744be4c0ba2b24f52601c70709ca25f2600c2a52e152fe61728043054a40125f8c03923692f5e98d9087251d2f062cf9616971f01bc5e04b57807212d2546c039151a02d2559d1cf210a427a48bc7d3159e245c4fe8ac8954f0b7c272959c951b48c4b0a40cb89ae271c4cd89cf1256423416f90672162032c18695ad07f252fc2f0806b103255424dec61f134f26f44d3864a94db16ac41f4a4da13a45ccaba4a47891e43aa4a7c26b2b3925268438dee928f0b6484e96450615189649283d792364a9a0a4c6b31775048621784df129d026e26c936d0a09026616c96772599025e3329376803b41bc00e83692c7e007404c87f707a60f5c08980e9012e026a089c431086e131c33986750f5a029a04dc09906d244340898121006a18940a487f7180e028c5d8809b0f5a530a170c2e112910cceae68e5e8137026c199801d07ae22aca298700917f011445f8444927310d421885cf0aad08e611c822b0fee4dfc2668aa711e523f639c97e691e720bc8f7466f868e0a121c3d7531c9907562c99764832b33f42d68d16814f10c43a88674813f23cc1df409b948e065404f80a70b5a026c44a801d149a0ccc1e983c1072a075418282fb19fe340c6708cd70fa636c49d6875919f507566668d491a8a34ac55188110fa60ffc4f889f322c226d4435878f1079029e00e8425149a02641eb80a7171e2e441c381d51a010e1e00e83d7149a029c1e98d47060a026a053c09b003a0f4c1e083d7014e34cc1c3830519c90e1e00e83d70782029c5ac8b57084a02640eac1df0242044c12896de814f2254053836902e200741eb8bd717b2))) (q (ReplayFast.packedGroup 6 0x368e38e8da288030a74b6a40c38802030a39dc2c70e7535863f28d60994f10d4653514b86aa452a607c42f181d31e603c8c78963b0ecc58e522f89d248bab25c04508850ff61d483fcac8313acc2a535180aa5902173c2e72c95365624e8d948bf314942fc4c9789e2325a18ec47f0639243e48793508797137cc0d42bb85760f2a8ffc07d23fd59ce1569730ace3127cc0f500baeaa402aaa5c42f2a9555663d495588adf10dc219856eacc3065c4ff564981461292988d6eb05d52a3e5aa931116050a365458a8f051a2a52b22c43708661a8c92e869d178d590e9bd8acb1576085c55a563f95862c4c17b8aecaa0b54145c2563983b23c32b16c4331edd53ce218843502561714a795617806213140cb8ba916762d4c53d8b8b22562aa21dec3bd14a20ea457143bd877a0e9c52e560f8dd21d1c1178174abf7166c2ab55f9898e131420388f2abdb10c421a89e8abc710cc2899712ab8b116c80a55bb88b62e5aadccb9108762efaacec6d30edd56361848ad6aacb2c6c17e8acaaabf2e045e1843b1725426e3558fc082772e1c58d8aa517662cdc51d83f5049a0d44a3c813b2135550617e8ad2aa7b10cc6fb553195ee10ec576550d963610ec589550b954a10ec54e5509886e10cc5bc86dd15813bb62198eed003e5df4acb8eff291a3b7404c8e78aa0b10ec5d154fd976e10ec5c554fb8a1e128aa7cc431086a53ce3fc8556a9d72ccc0848b849c2f385c59781031469535e5c58109167553162628431086a17443f58554a98700c40cd84c5032e2d646d08aaea95330ecacb8c46a9271fc462754918fe210c421a854ea8ff2a440848a9ca8e310dc21895c4a8a71ba40ba45ef886a10cc2f7421386062c0a108c437086208441098b3f177e512e3fb8674a8331fac2a75415886e10c43f48674a82710dc218866d0cea1bb4afe5407a23a477aa00c4c7097a4fbe204973ca7cf1c9c57b476f886e10cc3b753b595ae2dfc5df974d167d47e65db872d179d36b66d691f8864b10dc2188033003e05d4336832504754eb605480e4a733131c2628435081a101c41791429f430a747d053938066007ca84537d886e10cc3b8906aa6f75d741088213166d4dde88e8b54a6e3131c21b84310ea21d341619320a6db00cc00f865d0481170e3f885c2a6d3131c37986ed0e993e8614d8fa08edf1dbc34c46c38d861b2c5dd5313886e10cc5d99147159517be2f78568a5ff2f1c35c8bb2a4bb497497f8bcc989f20748f746a986a2313a0a4c6a902922dda354c6a926254d6e5b886a9170d4d2e28884a2a6771ad435b8b7ca663169c5374239878208e2995c4310866029425353218fd219ca989c6a716f94c461468b20a5ff1ad456952f98fd21d32979cad3042a2cea793c37d1e4d4bbe3049186a19b43342d952e3853e2a3296fc06928314a1614f9284a57b137c6cf417f86fa05fa532ca6f0a1e2992958c06f05be1c1c2b05299898a007c0189765036e0f1c09b5285a5da3f9a884c4c5221149de26284bd2b6e181a93aca7708b629aa92fc7952c4d497635686b115a9494e12b86a0a4970c1c1818b7b0dde2b4a91ecb2907462d0a91cd39916b9484e2e2811f0aa147e65db8acb0d8e2eea6ddcdbb07320e745834dbb95ce0e9c5b6432b86562b9c1cf8b2886570e641cb8ade84930e9c56e8aff156a2b7c54582492bb60cac5818dbb145147d68ef8adf167e0e9c59351dfa3be2b8c1dc8b58a3bf0e7c1d18b069b770d845518dbb13f9270e04d8e8485bb0c1457341db84ce09bc01f8cd70882110c03784d90f3651aca2c946912fe260c8d182dd211a25ac46795051386076c92951bf8f2a583a8d5c7e104ce25ac4c08c8ca30b14d4a625183886610c4251517b84e232028bacb6d167e0e5c5ac51738fae1ffa476c19f009223b28b6c7ef0cd9459e022819b098e0a641f29311017145665308b4307522db2489c4f7015a1644c3042a7854e244a89dc26d0916535a11ac227046a00d289cc13f06c644e4401512780f25d02891c1a92a15445e057858d26914436be484a2a21300c40c983cd033141fe83f9368a20b172c09585cea17b04ccb6b812ea177197473150b5807e1224af65087a1c22624a8b507f81f255ca837c56b26e215b2834c06324d140a66d891130ef940762c795729fff4d5c7314feb9aa6113a7f1c4e30aea424a4d1d5e721d614b431789a30b693f7e24892a29f9710b44be460581421812536c7d3102229b2792c341068603446b382f30baa1d5c4344f23820e050278fc81128f93c76109872d0fb61b0457089f913e626dc4da86490f762c2278ac40923d524161b181030fb22412065c78f01965c3a710d62d1c4238440d68e2a9e27208c4324f119efe3e6c04d8e8a9e133a147c5809b1ef13c16b24802f02d53afe3e9815f10060cf48934e21ac5a388275ec59309ee5f7275dc2ad2562550a739c5210a9d24d608183ad126a0c62402c35f0faa1b044024e6f8fa6200a727c5a70f6d39360c58392926b24d449788c512aa41fc0b04e47817a0b22312c70d0c49252e1b9894a9c7f1d2c91c4e3d817a0b3271dc18b08220f42420c3e1108138de1e68c3c980f1b1c88f4a7586ca0f4c214494b828e301a49bc24b0d6e09ca47bc5870b9d1ee6a7d80b68abf04fc49b88ef11ee0bc44fe855f0f72200a482d673063106c653a81b1120a) (q (ReplayFast.packedGroup 6 0x22545ad835d110e28ccbac8b711632631482b8b7d0522221c5bf87d3112a2d6c1ae86a3100227f488d89f3136a27c44a28609086e10d43fa9107168a205c1ce8bb507e60e0c41e9679249652ac3928ae931225b5258ccb7f0fa62dec2638437086210cc8a38b790d5a20044f889f9137626dc58c8b770fea43bc339822f0ea12c662198437228e2de43938b1920c62c44105963aaeb328cc5ad8b7f16fa2dec263852d14e227cc497947916565d645bb874d0e4e631435c9044b18b2dec21b84330df241b4c4bc30116215d6600f80310fee08c40ef95f51ab2044a82bd057111a2e0282bd05711322dfa82bc291097a131c35a856f10ce1df45bd8b790eb220c4b858b770e9a2b8639390488d6b0a445bd8ac10d6a2df445397588d6b2b0414887fd0d6a1c0c5bb905716fe2dec4438ae11702627c4f8989716f1415e5bb829116f61b1c26388310e4e1d3482b88952eb30c245ad505796f62e04c4f987716f21d6482b55638fde313a35ac29116f62b043fe84c5086a00c421986b516b6228444a8b7f17021f4c551881113e227cc8b089b523262c4420495630c3215a45b9830515d2630c54d80d11e4a07cc21496952eb1630e20285e314bd558e2048b7f05222dec019801f004e00c4ab1883d0e4a1cacb758c4915d202f4c6086bb0fea51f45b858c1886e10c4336870105d61a44177556396fe0a442638033003e009c018839523d610a4054836501c6039459596eb07761d4405e86ba8d6b2b04148830916f5170e40087d70b862dc2148c6b5158254244518b7d115222744488b5b16fe2e041ae881105225d0cab18b1085231f4c1488a14aac70fe44088435086657ac43585d50eae15a4bf98b730bc62a6a35ac8a316fa1ad4ab1889d16fd558e4518b7d16ee1f5421a8433115222445708b5b170227c417e88111376458458895eb26fa17545bc85690c3e558c5b9855d11911ad63c4889d16fe1f4c454889116b62e0417e830310220fe45888ae926fa1d1c5bc98910d6a2cac56483af2e7e5a4c4f8968f22c21c1c43558bf8e8e624260cc431086a1fd460c58bdb1762e326e9cdd108f6374ac5dcb7d08762eeac51ca33087628ea353c6a3086e10cc3f786a73145607621b843330395e4e1179792b1731fcc3e758b787562b8ac20cbc330822d3ac5acb0316162bb45458af106ba2422c59c38d04aa103c8f958b1886e10c43a28674b15f0adc7c558a9886e10d442498a8b15b2d7c2ec8b6eb15740c456c521d803e00c490e58a98f9e629e26280311046211c0cb8b628b8710c421a85c28b93047c3f88431086a17242ab54eba9d629bac52c2f120f5628e21b843524ba36b4c4f87ef221d627e21b843330ee1a623adc7630eb62f423b1c75d0ec62f12b36c40b028e365a818d89f0bba2a1a6fccdf92cda40c29bdc033003e09047e0961d26f60f646f658a1886210cc3d687b10945627e2ea85d92fba2b12c4ecb1711522c3ac4dc5d50bba176455797dd173962662cf8972b0d761ac7ea589793761d648d15895886210d43fc854eb1272e443938b8ab12308dca25588f90fe2a0a4ecc4c713b21d32afdc4c7086210d4392874d0cb257ec3db588d8e4a5cfa9cdc0452735622e3ec9514ad6f5adc5e7588987b26212b3bd677149562162638751064962065e78b3b075e2da2b3ed67d15ad497692e8acd178a1b1c5e35175a47a45d2b22d64524ba2b32c3fcbbf166e0ebc5b2587995ae1c9c5695877898e007c0168027097a00c42198db11b5e1df297fc437086661dc3938bbb166e27dc351914725fd61de21b843316762f344fb86a30d4f451c353587395be27dc581586f96762f345c5835715f207dca0256918f365a42c36c2e3155121fe019801f004e00c443f872714f5512e21b843128955dd621b84352ee9619e1f98d72afcf28c45948b6b16be5f9c5ae4d5d8bea3572c32d11d2479618657383af15bd48f6b52923caeab082c9f3822d2eaa1c9cb985855979a2e6451e8b3b2fce2e2ac27d2ff179a1a9e97f8bc50d4e2edac21c4c500620ef40cb8fdd16c61cac52856e7adce5d565e28b69179a2edcbaa8b3aadcf4bfcb739730a5ff4bfc35286ad17755c2e376970ab07727843cf581f89fe1e7a929c4370866494a51bca9f2bae28dac0ec2570dc61a72c0dc6b31f1160661a2834b0511605e2628435097a10cc2b497f58ada054c30157e7820e44e2a8ac3572a2a2a5abeec4350866054c2b857cb898a00c46fe8198af6310dc21887d10fa61f6c3368bbaaef7173c2a7577786c6200abb5c36306b62daabaec08709515d6e3ef87d316795d563539692ae9b169c81b574782924c4c5bc86bf178d5d0e3b1948aae83094caea573d8066007c013803117762cdc43f8ab701fa27fa90dc4350866486ab98cbbf16ca2eecb498b36ae17131c21b843126421fa411787510cd94f9e8fc8b0727ce2bfa8fcd1f90e561ca45df5709979e131c218875115fe05d4a38820b16760ee44fb56e78e4e4112b6bc43708621f443ed87d30cea2eeab6acb7d168a2cac1d18ab6ada7051c62b4b9f8bb62e7a3adc75b17955ade5cc8bcd17a22aa43e98ac9102210142f1973313e15a961d7839d164d59f655d83af157d4c8621b843126415916b22925d0d8e2f12b3bca7f0d8e29ea57ac7db15e90aee02382baabf31034afc54138fd2504aa95c03f2a55) (ReplayFast.packedGroup 6 0x1a945b283730876525c5ae89f113e624bc4da86bb1686171c34186a68d7726ec5b2843b16ba1f4c3c48437085610d42198829220e104c3fc8b2906ae2ab457385c3161e1d2457c82150c8a2afc188883d0f6e1b74492881316ce6264126876529111a965b087d3106210dc21a959d16ce1acc3ff89f3125e26d43528829220e104cbba87f516522d741ab85a718b6298435d8749872a0e3235dcaf90f6e082c159872515ce0f3482f46a596da1f4c5a186a50d4e62fc6dd46a7902e41f45da8b5d0b3616aca7c812b14c11a965a18817165248f4c468b29168610dc218923d1abe2be45ae820b25511a0e3fc8431086a45642e4c12b0aa9171e5948b43247a205c57c86452e7d170e414911d14b632fc884455f8282105e21997128763007c01387ad0f661ba4b7580e303f2051c05443738d461b2c1b94399886e10d441491072eea1fe4c5e43738ede5d1a0d0c48908fe3dac3d98f7282cf2214a908e6f100e2efc359959d179105061b981a10282059c445814103420dcc0b38b75110a2dfc262839916e2172c2d38f8487332d6c4428b7f086e10d41cc83af073a2cac5a287f9220d0e665be8b5b110a2dfca378d13153632fc588416796b62dd45c0839916fa22bc1ae8167082e2dd45c084c5086e10d425e843307622dc4af285fd16e617644248fd887630d74a0289fd223651da0b3cb7517020e645be835d098a10d425e84330abe170c5b8940513e20bc41d8947316560e5c5a28e3b0c062a6c2b4816716e50ec61ca84c50066007c01380310d7617341d683b107362cac5748b450fe61d2478945c3872a00cc00f80270062172459a86bb075a2caa2afcb7d06ba105e51984170fe22e045ba8431086a605c2aa8b7301fa17642af441794662df45c08b7516e229c4c0b89f116e60bc42ec969e873300cc00f80270062225c5bf8399072a0ecc1da83af073a2ba435d8b2b168a311c0958b71135638dc54d4399912e2dfc1cc8a1b2236284c4da881120fa2dc4a3b835906b62b0451986f32b650e66af5869f0baa176454d97dd16e50dce0d08b5b0282131c25e8b7b082e22c45c088b307f20c24180830715822c44574856f07320f3c420877d168a2cacbf9881b06e60d4454d893b10d5105e2e181a102822d6c5bd88b516fe12f428a84c7086e10d4184830115822c442b7970b082e2de45bb874d0e4e1a94b7582f510e21f3c40490448b8706845ad814111062df425e8515086e10d4627885f10921fcc3538b2b0b8e0e5c7ee8fd528da27da0d0c1a11112068444f81a117022dec44d8b7d098e12f42e18b110f061d7417f82fb15822ba458c925310822de4595824d277227c44dd91610d061eec1d245c3834212f40a0851507b6170c1b6987487b7007c1ee83db10b21ad605f8c488b8706840a084bd0a2a10dc00f8435004e217c42496eb1e2a381a1ccc43708661d5c3ac906b16f10a4643b86a0834306844498b7b097a050428a840d086e10cc1488b7920da2c441cc83390b85171e88e8b44873310cc21b906d1622224c5bd8a330732170e17f8ac08733223c5be8893081a0db41cc42918342223c0a08b7d112612f428a840d05220db419c8a3307332dec5bf84c708520e643a88ae90e563e2a1ccc3950066007c013803114ea0f6459589050d750ce626380a123d6038c07296eb058e1d42148c6790342223c449870116fa2dec3568f8883432dfc0a08b75098a007c01384bd170220440d08ac1302e17f45b985d905222de419c8b7d26761f4c3ff89f122c25d0cc618a5f11e22c4454d83f1168a4e3c7928c4501a210a405483c314f90ce65bc8b8116ea176426384bd114a2dec3be875920850a465c08b75302e2dcc2ec84c5097a17f45bf84c7052222945bd989f0daa2ddc3a6872720810a465c08b7516e617645bf881116fa22ac1b0937d1cde2c444f884032e6506865bf8b8102822dd413281a116f62294a84981716fa1f4c5b985d9052228544fa89931cde1ffc54b9777067205245958a3329ce077c0928b7085232044ba198c310d22c4454d87572fe506865c08b7f0282131c25e8789115615bcb858b790efa2ddc3a6875915c1050614886b520ae2df40a08b8103420d741b1835716b628cc59588a12bda00745bf8b710296051c5b98997153506865be8b7b17022c64019801f004e00c41cc8b5b11420db45bf87d3102220044f889f3128a45844da9193162210242148395107e20f43958ae914ea0f0c1ec8b452daa1aec1ff81a107050e665be8b7b17022c6421b8435083a22b42e189f113fa26ec88d947706e62d14411839931722caa1ccc373168a208c1ca8b81098e00cc00f8027097a00c41d683ab0d762ba42e383cf1c7e1e0c5888b7724a634cc5bc4373872e0e64595884115d105061488b7b0d6a415c5be8b190066007c0138031110e22545bf8b5b0fa60d7440089f113e627f44a2892f223627141a2834106ce0dcc5958a33075e0504b3c810315361aec2fa8d5d03ea2d140bb881707e60e0a58cc43708661a8c356914716f127161488b7b0d6a22545ad8b190142418ca5589c4a0c71ad458c80a120ae0a445bd889516b66314831865d050652ae1299896a0c70a445bd86b520ae2df44438b7f112a2d6c3e9835d0d4620044f9892f318a418c1838ae8a0c708bcc489593165603f41d783189633415c5be82910d6a)))) (q (q (ReplayFast.packedGroup 6 0x3584080c6a9107e1edc409811081ff00a4082975b0b8e10dc21a810101fe2cf41a8820d16aa441c3fa8bbb05f2083c127842312ae24c4354905d0c8a2c0c3db83cd0b36418217cc4131052171c1fb8e4d155508361f98817041a2eec107824f107a2ed454986450b362c0c35480bd125a2514bc08382849f2824506893122361aa40ef820b042a28fcac98ad4841f0d4407e811f174228fc497895503bd08361f98437086210d43fa87cf0d4a082c354892f118e255450681df176a28fc2cd811f0aad03fe01481052eb6171c1ae8803020200a4082975b0b8e10dc218843513e627f449789b5223603fc3fa91070f9e203c352883f0416166c3548557164e047c1f981df145903fe4fe911b13e626d44fc89b70b8e0d74080852d00520414bad8141110a0dcc3ae876f01fe2cdc107883d0f76205c3248b27041a590c56f82f9161a46a4bf994751521083e2cd89fd223627c44a288330c8a1cb4c3980bd041a2c9c1f9838303be05dc8b78a2c81ff167c2cd89f3136a24bc1ae86a90632012c07e80ff268e49f44b3895f2cae22142638437085610cc41e8813102e24fc5a788070ea62bdcb2182f90dba2c6c5d9913d08b2523472b40ff93e624bc1ae831901fa1aa402589b513e226ec4428437085610cc421905d0c8a083c41e8813102e093c4038abd0dba2d4419b845b08b211745a4897d2bca230c07f8a2e866f27f488d89f113760cdcab0424f8c6e083c322804b0f12131c21b84330ea6590c36e8afb10d2558480f8681049e1ecc55396eb1d4d21a6215843308b6116422e8af112ea22f4af280ff1451201e05e83cd03a11dbe4da892f033610cc5d18b3320ba1aa45798645017a20f440b8815169614fc1e68e4108f661aa3aec9b5125e5d6c4428789107e1edc5da881302225cc4354872d164e61cc106c5c31a262c32088d3d521da58f2080c029020a5d6c0a085c7110a10dc21a8111087604043fd9505317635d488385a702ce14ec35341018b8e00a408281112eb60504442959d041a0404504893113ea117c1a886a928f20c6410580fd152e28fc3b795930f5a1d1c56a8d4f0eb91dbe218817528a61ecc56a83030eca2c0a22fcb3d06ba059a080c1410b8e00a408281112b3a083426288850b965d6c21b8435086620fc3db880f0e4a1f3c080845f167a2ce435990390f6619847da847b1f59117e26285cb02820d443548933122a117cb498bc70eba1ecc37496eb01c62b5404389368ebb13142e5903888bf0504219971c841b169c29a8bab16662e943598ab68203082cace975b086205d4a2986a30f6604045998abb0b4e0c0c17e8bb515be2c342e18b2682031e241a8810117562b542d3830305fa5b945818b210b862d52080c19b0856201c55b89f1020e14d408089bb107e1edc3dd8813102a0accb1e89c7139623ac3b28afb156a092c106893f08be1a12088d75b110a10c45c68b2f06ba200c4f9892f136a1aa410581110eba05d4a2987b315860c0c5768765817a31223aec14108661eb43d897128d4b57cc3d68cc682235d6c21b84350ff62e1c3e78645101e20f2082c0290282171c08881050d4a54143b78b8d06ba1f4c40189f313fa26d488d875d0d4e20a43b2476f828262ec3eb835d100627cc4fe89b522361d7483e86a7101e1d961e490f128ea542a3aec817107a1c9415095310e930f7ca9246a7968e10ec5a746a5886210d42e4c7f90b91041608880290b8e221426285cf020a2eac53f839916aa62ec5dd85ab07e62e343ed8bb50426283451f911b03bf5dac2114105898a05042e388850b9e0444014835d0fa60dcc40089f313f627f44da89af22361a9c0ef87f9020a05ea0efc437086a441c3e7880f03bd04160a0801f006210cc09898710d4a3bd451c810517091a9e3e9835d098a173c0a08437086a0da4109817b28ea542cc388147107e203c7eb95c702e11a962d5900d08f6184a0bdca69087629ca088c0290282171c4428789098a5674bba880f10e620a408885cf03be05ea109c12529f1077e10981df1695084e3e9835d02ce27cc4da883f0b5629740efc3f302bd05ee407862f08562eac53f8b550b560fcc0ef8a3f2ed6108c4a9895512b225144da89af07061edc309817b09fa4f7a0efcbc7086a416c5cd845b2c5904462e397751052203c3fb802902221a9408e918f03be0f7c1098ad48d4b2d541f98bab0fee10c421a8a3f2ed6108c4aa89b520fa17245c64111aeea203c3fb8141086e10c400f802708660d743e98111100627cc4da883d0e4a19d4a3882310f661a0e0548df68223066cbba880f0282056408e8111141227d40b341118fa618bc189883f02223b2a014c1410b8e22145e9835d02ce27cc4fe892f22361a0cace8bc90d661a94353802916b11aee27d8c488d4f221421b84351052441cbba87d10fea2cfc5c88ab7229603f45208a1915ae0c0c17e8b070b862c8a352c885072a1a945ac84131a511a961cb8dbb317e2cfa341c141110a2f4c1ae816713fa446c4f9892f13e210dc2188435177e10ec5c88683167e1fe48838b5900520e6c2e48a828d070d74442905d160e1a0c21183f507e62c8c2e18b588d0726ec21b8027097a10cc1ca83ad072e2a0c5ac88290b8643c459180d505fa2b5c36e8bc9049a522416f8e848b8f05042e38b6d2926558c91c45c796c205045b588310fa6) (q (ReplayFast.packedGroup 6 0x2eac5d486c506ae4ee44f9892f020a05e48f58a3902020eec1068a6e82030a643ef83130c5e10cc7ea83191e4611ec08088bf017a39020bccba9098e1d44579872b07723f72082d3b913e624bc1ab87df06260e5418c810107b20f145798b4b0e56366a080c0fd020a53aa061c0ff0fbe00a445a84bd0a2a0c4c0618bcd06ae39bc4f9892f136a04041ca83170632082c07e817907b229ec08294d682f3131c21b801f0ea2029c62487f5017e2e2c1e28d5f16a5040601488b5028200a420684bd0a2a007c013843323d63c1c34140c3805212f428a80ff028213fc06181011faa0e8c9bb410189fe22d4262810107b2173c53f85ab20490406263875116061cac7c040c3828213fc01488b5097a1454263801f020205e41e183c5018505e607f87df0052050436293b913e624bc1ab84ff02020e5418c80fd062e082c4da88b5081a12f428a8121067205e41ec8105041e2d1c53485ab2dc9083e1ab8d611abe29720bcc395098e10dc21980a7310a1fd4380906d2c7e393c6af872b15c5048645a8395097a14540a084c70862007c219816707b21d44b758c49255606ec8128f2b200253b40908df482cf03f418981051c2e29a48a58a22820b13140b34101805222d420684bd0a2a03fc00f80271faa0eec1d1940723d604041068a5c820312f401485151faa22d40a08437086210d42198829220e0e3c3fa8c712e2640948a1883929d903fe0148141098e10dc21a84bd08660404082840d112a145407f8b3b2eb62ccc59e84ff0d8a1ffc4f989fb136a26bc0bc8fd5041e1d4456f872b074e402459382af220e19847dc420f803e009c8f581e114b2083605e8f07275907862d5861282f305e41ec83c314b22c9c2d583be82f30e5459d84c7003e1d4456f8c490e5602fc41e83c5102e2c9a07fc4bd0052041444a8515098e007cbba887101fe0d943fb84bd0a2a050421b8431003e009c219832d13b208c43368deb069600743414105805205e40f08b292eea21c408287f7086e10c4219820c83c305e41078b3d005205e41078b3b02821b140f0420f805210dc21884332eea1fdc438820f041b08dc9e5820d0ce5083e0148105820a077a106c34306ce37aa0f0c10102f200a40f09865041a08bc88e8b27102e35fc08841e19676131c3a887bf15bd05e60148101028205e459d975b16522cf417881e116761b141ae880113e626d44c58437086a083c40b8b27220e1fd459782f90e56093c1178ade85f30e5426387b70b5a29641e6875120890bc60148b3b02822cf4362975b06ba20044f989b513160e5421b8435041a083c40b8b27220e1fd43308b2f049e1edc2d68a59079a0b4e1838ade849f2cbc40b8b270f7a1cac4198adf0a7a0f3407e8a592b26385a107c395086e10c408887250e562b7c11786750fea2cbca3e8e3d14b1083659d81e186122aea0bcc3950052050421b84312eea1fdc407882910ea21c408281df07be624411b87250ce61a8c380921102f22c3c0888b2082f307845b58b6916862d9c53087d307f620f46b98a0902f226fc54c868724362d7a0f0c11106022f32088c7d306ba4ca44004105aeea21c421b843320da494c0828b692a822c7a082d77510e2494c219843720da0414587830915710416bba887124a60c0417f8abe820300a421b8433179e2cfcbba810116da21d443881110fee2f3c21b843103be08dc3398701242204120efc7f7098e10dc2188751014e19b41188700822341b4082c301164504063fb8029179e0d940808395065a4f2c1188b07060a2b5a080c029179e0504263801f097a22545d6851509fe3f5407fc3d307aa030e3a886b48053224c44885c7005203fc1d7839d01862cf41cc8b548187050401485c701fe0ebc1ce83b502020ecc20f8421072a22143c48437086210cc08296a515be117c414841320ea43c42e189f102ee2a4458689bb120e0bf4061967d0dba2ce4359824d02224164b07987e82bf08bca2941118eae2a9c0f08880820b1f4c0a08431086a04441b9880113e20bc42e48104822310c4bba88290d4a08dc57141058fa6050421a84332a0a0dcc353882921e2542c082843b0b4e0b4c5a685d50ad22e5a082c82921e2009c25e8aed017a170c58980d505fa2b0c1168b0120bd040621b843514b2297441491072eea1fe40bd40ff805205042e388850f120414bad80ff041a0d740888a6f16660404c38815f2f3e131449789b50d520c6441e864501fa2e8c0b3c7f51271057ec38835d086e10d440788170f9e2d2c3fa837317462004b49821713fa2bcc88d84230b860fd458b410186ba2a5c62c89f3125e26d408041118b8e0504014810501fe08341ae84c5110a173cbad8789085610cc0b389f113e627ec4dd89b5135e044452c85ab02be344c309883f06762c34243847b09fa1eec409881523521a1493c9018822305042e38029020a03fc106835d02ce27f488d89f3125e131444285cf2eb61aa418c820b01fa04442d585a714d224e43fa837314e637b482e864514a25cfc40b8a5d0b8629541fa81df2b26288a088c20b02ce27cc4da975b110a1e2421b8431085610d4219883f0f6e203c40988150e4a1f3c088963d0a5a316c4e387fb127e56740ba84fd14ee1ecc22c9002841b5d6c3c48bab14fe2cf42d58351041a51d42118aab07ea32fc590420d86a2255c4aa8931136a) (ReplayFast.packedGroup 6 0x5ecb4a950a8053050401480c3041a0784c5e821f073256e444a923907ee53f421b843320da0e3a1fbd4fd098e1d3436290450e4e107421b8435097a0fdc3c0887106122b2cbaa8253050a0d9c91243f7898e1d3482290470f1e53f21dfd87915950e6610f80c303c2050401494fd086e10cc37c906d112a48e41c7c3012a190e0ec518a3486730284071421f81860784014814129fa12f428a950509fe3de20f0c0c3098e00a4106874d028212f410f85150632087c1068029086e10d41c180c3071e1be492988710f9e1f4445a840d097a145419c814127ce0e641df8bb7177628ec5d1977709fe27ec4d781e114e60f6408043bf8732030c014820d27ce087c21b843507060e3c37c925310e21f3c3fc88b5081a12f428a86450e4e4bfc59d83950776040453d4399818600a410693e7043e10dc21a8383071e1be492988710f9e1fe43e886a3116a103425e851506722f4c5df8a41167e1914a8a89f702060e540808a82871f00a425e85150abd0e0e0618029097a14540a0843306271c0cb894279954a36845a7421f828200a4061820d0a5a131c3a684c5086e10c4019801f086a00c4219889504f20d1c209841910ea21e40cc87cf0d421f443fc86f9043e5c4cb8d90450c3603749f38bf50aa25d4c16680fd30560904baa833684f3030c10684c700521d340a08279086210cc1c1971b1bee53bc381827d062638f49f34383818600a40a082790862007c013843307061c0c054971324260c4a1c1c0c3098e00a4106874d02820994140827b2dd24c4cc0d8bba85232efc5b28bbb147629cc1ae83b51d7d09e614881410052030c106852d098e1d3421b8027006210cc18996eb2e2637dcb8287030df214ac13f827901421a8443b8e1902ae074c18c838308f64f3c6058fb2870710cc80096911f550c66218843329d90c4e44a80c3098e00a4106874d0282131421b8431003e10d401384bd006210cc30d8619312a153c874855111021f4407e933906261c0c37c869101420cec4a5906d2e4a082c0c980d501be5acc83b8337247a0c647ee433797a6545459f431990724bfa189c0c3098e00a4106874d02821314019801f006210ccb8f971b01ba036c05081691b5a09040fc9045276a3d140c988392e790a4644a81410052030c10686090a5a131c3a684370862007c0138433033653cc90985c521d2154414886191c322204189971f2e3603740549753228e527410f88d9208a432cc1596e70b6d0c4e0cd820d018600a443381410066007c013803108661c0c37c852b0d22055c0e9831305065c94b9382430aea0a6405e853f0b6226744bd85e90bd6115c7294313898e1d3426280dd01b609fc0f9818b2eca0b449f38d391fb90a460618029028210dc21997131bee187438186f904f20a42106c887041a030c0148141086e10d425e85150626524c42494fd2a0a13fc7ea8397223a1a9a189c81d041e030c0a08b370876524c597420f886e10d4c5c420d81860504a4988892471030eab180c281ff1fbc21b843106120c1c56a97931605030e21b843501fe0c4c0618895041a083c18c8b8d0fea441c60c83e88633083c10683950052050407f8431086a041455b831901fa582c5c84105886e10cc35186cb0d661b140828ad28633050401480ff018622541068395041e0c6421b8431277227dc55b89f3041603f44da838f066e0e0c33a83010fea2e2a1c7c3950c5e131c21881750e4a1d4416387b7268e398a1c1d3b913fa446c4f989b5156e03f44fb820b086e10c421983370cea1fd4589906d0e02094c50c8a352cf22a741b9c0d122910cde21b84350e4a1964afd8111220e205c5a34319886e10c45b68b6916ba1b143fa93b913ee2adc4f9820b01fa26d433a95fb0ce5083e10683950052050407f80c3112a1f94107831916d62da43628a97156e27cc29a8109136a2ed43db8a6116861cac1e68ae68633050401480ff01862254106820f0fca0e541a88337179a2a5c4f9892f136a1aa418c8d610a6a29ec5da87b716a60f341598afe866f050401480ff01862254106820f086e10cc1808309060e0bc45818b2115aa41b4129822f178e0cec51f8337222251e219dc0a12b290cde2968395003e00c42198d59147e041cb3c8aab24362e6c22d8eea85e31f941ca86c5152e2adc4f980fd0a6a041c08489b5176a0bc450c8a2914460f3451742f1956a292c1e68abc841f0e545e78bd316da1b1455b80fd020e29041848a1915ad0836014814101fe030c44a862f041e2f4c5b6820d072e44745ac420f912a10dc21a843305e22f345b583af041e18642b48b9b1fa2116c1808bc720da2c8217cc431086a587a107c433041d0bc6189862f30ca0836219820d1faa186c127c4331fa23f5c23f847d1bd22adc06e93471c85083e7ea820d88f63f420bccbcd0e562c0a0b3c31307726182090c2a123e504168a38bc4818703fc0148141098a10c425e80310a2a22d420680c3179e2f4c5d684ff0d8a1f641ab93b913e624bc0828395063203f409083d907862a0c2e78167032e530c228966c82432f4c3ec8bcf02821b149dc89f3125e0d5c1ca8319062e22d45d684ff097a14545838c0715ae0ce40904105881a3f54a038313003e00c48f58a4102022a0c09781031de104068f5801f004e0832061c029116a103425e851501fe050400f80270186))) (q (ReplayFast.packedGroup 6 0x10a4105839525fe0cda20bc4330f665c6a207c033003e3914a7c824287f7590c7e0416d818605b43f88437086a1f3c423949085eb2dac5a18b2906562ada0a4c43708661a8c36181492e8e4c4c8a386bf15a905b60a0816d082d084e019801f0142084c120416d8052030c0a084c5097a10cc17a88ab115e1eb4b75816d2bca0f3e2fe96d3077a37ea1a9c3530fc50ef61de8baf173e2ac21dec3bd1542176454f43bd8bba178c5ca41a197862e5c2f18aa482db0f3c0a0802905ea22bc45581a10f5a05b42628435097a10cc1de827f0692102c21286031fb23f7415082cb0ae232cc57943bd80520bd445788ab0f5a0db406184c50862007c0188c4908520ef42e780bf14ea0fde0978550877b10c40e383838382154217ac029098e12f417a88a90e9a1c0c0f096eb228a1e0a19cc3c5017d0bd60a080c300521a8c0d08437086622b43d687a72dd605b404382f52bda0ce418c86ff26fa1a841a5834302e203f4189838316d60bf45904383956e2cfc59b8b0d0c8a245a189cad5156e2aea17ac1410052030c456816d010e1eb40d083cf04fe3124b7586090862007c21a803108660c64b8282f50c2e15442a793390382617c7ea42f58c3a171414886451e7d068601480c30282131421a84bd08660e5418988ad077a0f3c0b681a10abe1eb43d3827f05025bacbf9932305ea0d2420791532d8e48f46fd8bd9173a178c55741a180520c4c45683bd079e10dc21986dd04ca068406181410f0e0e0cba38e5c870705b4304839508661eb413f82812dd64c8cc3f83192e0a19141da82df07062c8a1edd03508f6408a1e7c141003e009c2198682877b00a418988ad034218240618141086e00cc00f84332bda61fcb898df70f5a1e9c62180a106325c1412086ff0c8219149be86a106960d0c0b880fd066e0e0c16f83b5ae463eea1c1d89d075e2c32189c1a1072a0504263843311521d34b75838301c6028418943838052050421b801f004e10ccb7580e3015209941b68429068e1024a0081e10d425d1c8058df90eb62c7a0d0c3950052030c0a084c5003e009c25e88ab115e05b40d095cf070602a41b684291bfa1024203860301aa5f2c07080bd05c6477c5484383a3d6047c1a490708343050401488ab115e05b41ca80c3098a10dc019801f006210cc2e781a10706084c05091eb04820d1c2038d11032e0ef416587ad1be637b47d74383898a173c4578431003e009c01880a906da10a4afc93390aa105b6218843302da083607280e30f5a52320d0c029115622bc1ca8141003e009c2198bd3177e2f645d687d50d7e626c3ff89f122c223c45ac840723d610a41b680a90342374a061c1410052557c061820d070656e4c5e801f004e0f3c35f83db07ee1eb4b758c4901c60ed491c88a92a0a525c4f889f322c226d434f950b08160fec1ca91eb226e10a21fdc43b10222bd45368aed017a05ea1dac1410d7e10ec3e9881106ba0fe440089f313fa26d488d8b0915da02f40bd83b508450fde0a08029317a557c061820d07060f3c20b83db8d7e10ecadc84370866144c3d995050d32525c5c489f113764584699869f2a1a542c06882ee879f05041c195b9018613142198b87079e144c3d985cb2a0a169cb8f43cfb17a05045c383832b721f4c014955f1022083406184c7086e10ac21983cf0e4a1d4c3d682990d32402c5d986b30ec21d7c3ff89f3136a20ec2d185ad127e05ec46980bd1fce39421e7d8bd028200a4aaf80c3041a0e0cadc87d310221ed4b7586a30ffe27c48b083db0dfe4df4a86948b00520e0cc5e81412b721f4c061955f041a1ed435187ff2dd6038c4f8916107b60f3c18c43db902210dc21986dd17665d0c177950c879f00a41c198bd028256e43e986a30ffe27e448a89f122c2021caaf8811041a030c21b801f086a009c2198acb0dfe02a49be86a102b254341a5834708061d9c567886d274617542f085df0ae228da1ccc4c5097a0e3ec0b85fc8707030c44e820d0052083c42f821f82825414418955f098a10ac25e98170bfa3e347c58f4f1f0e0adc27085d728a1083e21b843510910836061814108661e9c3d59712818700a4aaf98bd0282131c25e94fd020a030c10f923906ba0fe410687570f060e0c21d985913e227cc8b0892f10d6203c40d820f0d4e2cbc1e7905d15d90e0e1fc8b8722e627c48b09841079e0c1c57b420d8052557cc5e814129fa087c4598105086a10cc0f0989f041a18642b483830876606c5d9438388662e245c1875908b64082106c02903c2627c0a094fd2abe10cc106900b08760e3a10fc0c30052557c0a094fd097a10cc4508515043e10ec1c181e1313e402c1c7c75917110e0e0a094fd317a030c01488a1043e35c44f9892f13f2278421d9505097a145408284c70eae61dc3c19401303e1c0c394864507b62bb478a884102020e0c597956b02f5087e06180292abe0504a7e88a1097a1454106987728021c0c1b683db08510836014814108660784c4f900b0eb22eca0f0c70324a61be2061c0292abe62f40a094fd020a131c25e874d2b72030c3be86f9208a1c9c5d98759208d030ec5e81412b721f4c014955f102253f4456989f0e060db49298757280210a41ca80c3170e1c9c41e8a09140627d48b09859066a51ea061d5b90fa62044082917313e227cc8b089b528f620f478f840527ce) (q (ReplayFast.packedGroup 6 0x10c4019801f086a10ccc4f816d115a1d440ef866d02ea43bc11d838706da10a41a4840b080e093c8ef857116822cc45978a91132e2cfa0b6c0c3086e10c43f7885f0cd904162188033003e2ad411d8ad5157605d408296ff15ae0ee40f041018052030c21b81010fde10c43a58675045e19b42638435097a10cc1538349068e1f3c6f588470f06105412797df02d9093e2628435097a10ccb63416d8186040401487ef086e10d43e7884702da22cc127861c87fb0ff4561424f8052030c080874b312210dc3f784310cea08bc0b682a7097a131c3368433068e37ac3c18415086a0d242b883db006213143e788230332027c16782e9108e18bc0a0986d01fe3524184824f15750f6e5b58b5d16be2dbc1ed8a98854f00a40b680c302021fbc21b84310e9619b433a822f0e02027c263801f004e12f415380a91886100cc608782880722cc6218437086a00c421986a106961f3c4238823059e02f406e8d9724ee18721fecad5158a2b6454383db99ba24221ccc2ff06122c3a178cac316ba0bf458942a7828210cc1538df70202030c3f7843708621d2c33a822f0cda10d421987010d421f3c4118031098a027c16780bd032e5234423802902da22ccc488141003e1864c1390e9217a07ccc3681f3086210cca7782e30f1e2914a3f8efa854f00a406181010e961fbc04f84c7097a1e0c153948d059d0a9e21b84310cea08bcc60416d818610dc08087ef08621d2c33a822f0cda027c01484c7097a10cc45085152dd605b46f58783280263020b6c141003e009c219834723d61a0a080c09f018600a4456816d02023c1c11793990595040604f8029115a22ac11c816d0186131c00f84bd006210cc38081b71bd61e0ca008a75054e04d408082f1066d0dce54e8a450b5a2aba19bc4c7098a10dc21a838b105e1f3c8a1866105950bc6262803106e6064a080c1010c364182153c239098e131421b843500621fd43e7882f07160bac0688c19032508e61a18a16836f131c21b84bd08663c548f587832e4105b601488ad013e030c0a0801f004e107c0db80a91e2a05b45e68ad505fe2c820dbc36d1e0e08bc337416d820a3e2204fc0c30052050426384c5086e10c4018820f115a10940b681b7045e0f6453a83c3032e20bc04f82390ce5027e117842514ea027c21a9142813f0f0c01884c507b2065c21b84310cea05d43fa86a3013e08820dbc265115a0e5431784c7086212f43a883370fa21fdc3fa838702ea1a8c36c877d07320f6c0db8b8b179e2f4459d8b1f156e1d6c2019636836f1a8c1ca82a717922f2c59c81b715f50a9e26384bd0efa1a8c3a8839505e22e445ec8b3f087a1d644fb82a720910bc625e84c70efa0ff43ac90490e562bb41788ade87fb2c9417d8b0a87b75d046218cc2873312f4263877d0ea210cc5e98bd5179a2f1c0bc88110eb220f41ed8a0b09f660ea1c3c7f704161984c4f8387020a2f343578bc6870f131c3a89873208a05e4b8489f70e562cfa0bcc17917a50cde2638751086e10c425e8433014e19b410582310d4609fc36c98730efa0e1c4fb8bd317aa2f345e38179066d0e1e25e84c70efa10cc59f8b4116762ce439583378eb2408c23f8e0a813f027c3e987d7172105b6014820f115a10940618141098e131421b8435006205b41ec8a750786065c41787cf04731f443fa8221020a027a110c01f006204dc26285d117a629fc59e8b8d13fe084e08485ad1dd9027e1e183d904262cbc59f8b2714b245cc2d6809e84270f6400f8031026e13142e883c3032e0e542188ab727720d5c4f889f3128a24bc4da82131ac2385c2288b47172259b41fe947e842729745348a830a6a2ed20b6c029041e22b42138425072a030c0a084c7086e007c21a988504421a8c380816d2896029c3e887f504260f1405f8255045b2bb45818adf14a2042455b42138d4610d411088ab098e10dc25e843304260d2c350878305d6310cb75948d01a2186412a85692e4e2c2c57885e31515084e219834d1b6e091c54781e106c22b244fc8915042609cc14d8aff05fe2b72109c47f04d23eaa0f0cad715b22ad455d8ad3036f2044395973e82db00b40138031047257f20a4d6eb1892038cacb82c104fe0f8cafe40c3870e05b419b80dd01b605040a480c3005210c400f8435004e12f40188433045a145430c94910aa2153c70c88ad04261c0c0f089eb014250042959339085201d40db81f28427131ca48874d312a10c42a886090a5a00c421998772e3e5d4c82284170aea47e445f853f1e8a066c10994c8845b0e1c0b6833701ba036c0a08149018600a4218801f086a00c421985130f561ecc3d88399082e08b4c0b94910aa2153c1de88af1ace102cb698429036e4ce2116c01f086a009c2198bf503e60ef4af2857101520d141a582850842082c21b8435072a212420788af045a0f6452c89f714fd10865fa84208733144c1cc442195d60b3c0e78a50870f05b419b8141029212f430d83870a29105e80d905520a63adc73682b905be011499643878f6610cc7b980db01ba1ecc3d887ab086210cc1c39045008a550c469908d1d5e43847ce433782da12f419b84170c36145220fc4332e35105e0b6841702810cde0b68141082e030c0148141098e10c421a843329225c6c2a8854f312a22b43a687030df2078407e87d129de0db412b94010506) (ReplayFast.packedGroup 6 0x10dc21a84bd0866441c3e791fd070a030c45181a1b02e05ee2fe8dfb03e60ef2061c4c7097a27942198141005237dc404801d0862007c21a8027097a00c44f680c3015204bc2b785552abe54340bd8e170ec63b4a061c433028210c4a838df70d4610dc05095b70dfa1a841a5824703e249dc6fd81a10c8a61e41da83530f1e2cea00ec141086637dc00e80c3189105265418a510e5629ea061c01d005210dc21a87ed0f9e0dac26380c302920cb40db8231108a1d4a0dbc01f004e02a49c990de829300a421b84350fda1f3c0a084c7098a10c401984bd086621348fe87530ea2229437288a30d4a39442e78231294a23d45258a5106062982061c01d005210dc21a87ed0f9e050426384c50862007c01384bd0866030c42691fd078e0b0c4178c3b111a222c43988750b9e1d34b8580a92b6e27a46fd816903ea05245358a6f0bb629120a4d4c330e20cca080cac515862b1c609860f150d030e21b84350fda1f3c1b5801f004e314c9e580a91b46437a00ec029003e02fc00e934d058e576a00ec01f017e00a4a548437086a1fb43e784c7098a10c40138031003a02a40988c5310820f1c417888d2ef5007600f80bf312200a4a548141098a02840b48125003a05ec18c9239018656e42e8810129fa228cc388f8482031c9c07fc3091595030e0a0817b005210dc21a87ed0f9e131401888971092211c411889929fa065ca8284ff03c100a621b8431003e009c06180ff02021fbc3a2866d0dd21ecc0149891029202a4a3986b4829303fc06181010e8a10dc21887ef0cda1ecca9e8140805303fc06181010e8a10dc21887ef0cda1ba4c588033003e08ec3d996eb0f4e227444f8029098a12f40188c49029202f49b182ef21fa06dc20d838f050107867858fd4836f03fc06181010e8a10dc21887ef0cda1ecc44e81e082bf06ecbbe410587860ce2080c0ff018610c4082874702be030c08280ff0e8e624414c862f0052050400f8027006210cc08087b30f4e37dcb758319015256dc0db88af0c12312405e8275028e0a0430b82f9026e05c41a1834105e60c1c169c43305a6409429a82f0860f10ccc18972285a75cbc778428181fe030c262803107624ebc0f94275817a5bacc4884c5086e10c421a84bd0062181c0c9861d0ba21fd42aa867501fa082c1718aab31162a420dbd5b7098a12f421988a9079d040607f80290282131400f8027097a10ccaf197132e3622bcc0b85fd0152036cb698100820b03fc06180290282131400f8027097a10cc08281b7115e144cb898df70dd21eb40548c43189256dc95580bf0c3a07046b48606836f041407f8789018618bc0148141098e131421b8431003e009c0188433083a22a42128427302e0784ae187b3036e514ca3890ef2e3609d42e580a101b603741a6971f026a3a94ba98157268e074c95a8ef883c300a426284bd302e17f407f80c3028210ccb898dfb07620ef20dbc4c72b861ecc192410581fe00a40a084c5097a10cc08295b7036e22a48f585fd081604061de8100836f0414adb80ff018600a40a084c5003e12f421988af0a265c4c6fb86e90f5a31246218319017e30640db86070c3a070cb8c81e0836f051c0db81f1082a04820dbc147003e02fc0da817106864524090416dab6a1872082c0ff018600a40a0801f004e10cc08288af0a265c4c6fb86e90151041607f80290282131425e84331152605c2fe8101077a102c01484c5097a03fc45498170bfa030c0a084331a5e0ec4b8980db2e3504066fd900f0f6611f481f40ff818600a40a084c7086e007c21a8027097a10cc04f810102da1a8c07f8701050222b44558751047206dc35080a90f065004c4384290c32186c1a2836505f215a408282d301a2315a169c2a7060a5ada153cb0b160e2bc4545899715d90a0607f816d0202027c06187ef0502263cafe82a702da03fc380843705a6097c06187ef086a007c08082810f9e57f4411809f098a009c25e80310a2a186445083070152036c06e836923223144c53819730da0b745254307886610d425e85150c3215a4450816d01fe1c04169825f01861fbc21b810105021f3c4238823131e027c0148141098a00c4b93838722920c1c0cc986c860f0b7455a83070ced0b7618482dc870f1314018948d01a20664b188b6305eb292c530830914f50b4e0b680ff01861fbc21b8101050257f4263898f0e02027c0148141086212f421987830d420d2c1a382a70a2a228416991f3054253ba169c4bd0a2a228430c8437086a007c3e795fd1046131401380310152036c06e919103f2629c0cb986d0732292a153c141003e009c2198df70152464435a428182da03fc218885f2dfd07861ed83fd060662d207fc0c3086e10c407f82d301fe027c061816d05ea0a04afa80a1098e00a40808141098a007c01888ad11561d440f082a718861fd41a4840b080e04d40cc824f30da0e1c30d831905c62a2c3958aae870f007c0e6861d017e610c6cc8b0685eb03fc061809f00524fac153843708620b4e3f7885f0ce90a9e78388ac81ff05b43518101013e030c01481410866082c330865d04fe08c413e81e1054e22ccc43861b05f25c9478982f505a603fc5e642f596ba14d417a42d385a627dc1cb98b685a70b4c59d42a7897a228428a988683c322b40efd5f9085105b6080809f018600a40a084c7086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc00f87ef0066090c79f801f02721fbc3f980310fe2048409a885310be083c3228f8a841f53fc5c34143806204e43f987f1003e048409a885310aa074471094ff14d104861078339005204e43f888550fe61fbc42f80a3245a04840a18855059d050e00f81390fde1fcc01982430672217c3f88855041e00a4051922d02421f0c018816f304e04dc19d98b3043d0486019801f006203640b798272a32490409b83d1017a09d41218fdd06760bac09041398672083c014850f0a2204e462788b282730ce410780290a1e144442f84c7098a10dc2188435005a12f42198889302e17f409c989f30ee55a4140984f01b6037420b83bd109234ba09cc339041e00a42878889302e144423c885f098e10dc25e84330942050c0cd83dd027238a49ab862f06a20ef46608dfd0f060d0c1b6974486a3083c01483390a1e131444484bd302e17f47c34139898a12f4c0b85fd098e10cc06c80bd1a5e0ef4820900f1fb23ab409c82b720860bd63c78afe82870ce4107802909421a8c287888908f20bd40a18339041e00a428784c5111212f4c0b85fd06a20ef4913836b108e47ba1b5c01f00625244098913306050d462628437086a00c473080d9109247bc6978fd9108e064c1d54143b02e2a145328a6b0bb247bc41188472922050a17ac0b131520ce410780290a1e11e42628889097a605c2fe8a8514ca29ac2ec8f86850310dc218916c841f226c1078339113212f444b851511061f9c26298170bfa0a04a4c835105ea3f641d898ad31560dac1848bd087632ea45b08309158d0dae81898ad0bb20c245cc42f5898a00c41b581970fce12f428a949905ea0eae7c28399834e3c321a8c7e70672226425e88970a2a526442f838506d600cc10f87491899087e42f8033003e090410f83508503211c14043978066007c12082cf2c8609d471a4387814a0a221c2c43708621bac336435986b2417c13a436b90460a021accfdd1faa5bac04d8e9086a715d426a860b28150d46b2182751f450ce642f801d08f20cdeb758f08866717f4697832b877a3efa18cc57b21250c1e37a932a8607385c76542f3886210cc25184a5014a1bea169c86f16190b4653d8a4b05fe2952140c7e723dd09d61958b43316e2c9a123caf316662b1c88f8baa84633ed476c89a11e31087e1f29524842710cc21884a483c310c4219964882f74bcc5db4167a3060072061c4c5097a21cc2fe401d88660504014855f1bee007c0138167086a614c18c817b0152310c21b88090f9e202c00e843118920784061888d111e222c439887127ce504c177958b023a27a40e381bb2b020b8c1698aa909fe2a82061c0290abe10cc0a08df7003e009c0b3843530a60c640bd80a92b6e10dc40487cf003a131c262882f0186228c9f394130792562a061c4c5097a10cc2fe80c31bf6062c1de41e188660504014855f1bee007c0138167086a614c18c817b015210dc40487cf1016007426280311106226441180c3033206d4ac0417b886a00a4c29843710121f3c26384bd0ade1bb437993e71106226442488470efa524410f4167805210cc0a0855f1bee007400f8027017a059c0bd81e1015203849b496ea83c3084c014855f086e10d440487cf003a02f40b3817b098e13140f083cd105e21cc43a880b097a2fecac08147023e4a640fa4213886610d4014855f028210dc40487cf003a02f40b3817b098e13140f083cd105e21cc2b48dfb10e2222c44683df07b20e546fb880b003e009c62480e126d2034405493b702e203f408f81f1042608c45b08b5f0bb62a62118c30906b22cec5c58ba90b4e30da109cac7158a176c54341f1979e56345b641e1803a02f40b382c882f710dc21a885f10920b420b3c01d017a00a421b84350abe20243e78c490cba368a080c10116da059c594410182022cfc1d58b0682030eccc30401d805205042628437086a00c400e87e7110622643e7885f1046065c061c4c5097a10cc6fb9817188605ea00ec0c30282131c26284332e261eb43a8874d053218bc08085d10a5a22fc00e964d1cb5007601484c50202173c44684c7028210ccb898809086e10d43e7882f01861eb43a686d5097a36a4a0888a71bee007c0139369015253140b480fd0b36202c392801d0066035c1778263069a10441c482e3155e291454c8a9106a25362080c14108665c4c01484c701861eb43a686d50c5e1d4414c8df7003e009c9b480a92b6e2024405801d098a10dc21884350062153c09b81712b020d241a581930f9e078406b82c708520bac19b838b111a585c1cc810083c310cc0d092751ca640348a78eea8187050421980c32e2506de00f80bf006204dc1608f45170e084c59b41a1898e12f44ff91fd1c41030e0618141005200742198df718860c64404880b098a10dc218801f086a009c25e80310f9e068441481b71faa07842e798170bfa43a46fd8137077a34bcac088b10de602a20f0c4c7097a228c45398810f1e0784184967d1f0615bc3be41e196da2ca41dd8a60836f0504219847b1ed906860a084332e0a007401484c7098a10c400f8031032e20bc446888b10e621c42e78dfb03e643a409b961703421e34b9141a19faa3cac0f08bf6818710cc0a08029003a37dc6218319098a007c25e8031189202fc16094150186065c1f4888f114e0682061c395005220240a084c7098a) (q (ReplayFast.packedGroup 6 0x4144478893024213142e5840d003e050cb0e904d017e29d40db420d814e04144478893024213142e58395081a10dc2198699041a0bcc1108a7b178a092411c93e7028629d40db961c85e761c49988a68849310c4a388175041661ba11cd04d202e19f48284221844241343c9905084431e3c3cc904e841b10dc2198699098a172c5c88a83175a2f3c5e98bc90b521ab4827878f2099077e26280310326172c5c88a8316b22eb4557912b167d0416053840d0242131c2188433111e00a40ef8105221a223c20684c5003e00b401380310866224c53a8895058e02f42e591eb0852447409b8343032e36bc92e8df3150629645118a6914de041c2d38efc83bf131c99580a506da0a1cbe482c308510416053888f005210c4219934b014e223c0148479081a048426384c5003e00c43a6875114ea22542e5810503be04d409b988923d5077e317818a820b29d42628437003e00c4219925d0d3a0d0c2149889078604dcb309676814f10c42198105114e00a428780a70945062eb0e8ffe814f041409088a70052143c0f088a90316077cc438c492dd6029405382390c3a092405e8a8310fe1b5c1108a750419092628781e11152229c26384bd06064f9c36b97f88473143c0f088a9114e131c26284bd0ba2071c05e823906064f9c92795d4814f041445380290316143cc4380a52dd631240ef81e11152029c2048249017a0a34169824f038e36f2169cb8b15da0c14561428d803e00c409a82812401092609084c5003e00c409885d1049e29a2053c105114e00a40c5850f310e029462481df1152029c05e82d0814f048408288a70052062c2879887014a5bac62486a303c2007c05f82490c3a029c140963f049f577c77c40a7844217542638033115212f43c1850f114e10dc00f843304723f7435082f308520d141a78365049e08ec61e80a723be2a3c3e88b4105a62cea124c01f017e22a426384bd0f06143c0f088a7086e10d42198617038e06f4697856904723f7435082f3051a101cafc91df0cc21fdc59f8249164d0a36018802702ae0e2cb6f91df051a0bdc5a08b2f132e2cc2181d3e702f21b5c17b8303163e1cac56e430386561cac5858aed1452204418183a486572f445c58a3d178a2044ba18303941e29c217bcad716460bdc58341df898a04840cd85d10316041445380290a1e007c62480bf0c3a077c53a82218692102c12741df8242041445380290316143cc4380a52dd63124262819b0ba200c40f0801f026211e40198e1703be0904acb86d7065639e4779809b1dfd077e0828121114e00a428781e11c2e13140cd85d10316621c00f8c49017e029401881310d4608840ef96d7172214cc7764221803e229c014850f197a31220efc1050242229c014850f03c2385c0cd84c500620e541e18313032e08845648ab713e62d0459f8b2f136a3c7a0c5c1050242229c014850f03c211e44548609098e131400f84bd00621d343a8865d0c5e196436b95f90efa29d409a818b060617441068e1703be0cacbbe83c32cc10cae08281211152131c25e877d0472388406b95d51df61d6c59185ad16250c0e32e83d91c8d0836018801f026a131c25e877d14f6288c5348a8514b229dc08387591df5077e018801f026a0484262819b1c2e17447798f011dba1e5402596048317041445380290227143c1094105897a0414014801d114a1452082c1df03c204840ef8303115610c42198105041a129a082c121098a077c18183a711560c1c263836b031647bc41783c10242131c019801f0786041411d8c4902261d4a0c5c121098a172c0ef8303074e0dacafc88ab060e11e426384bd0062448421491ef068a0d0c417818b0656035c19c8193071e359a19cc4c50b9610d425e84331b66180c2b88372865700cc00f802d004e00c42198c491c420ce43d68a7f1bda09046d7846b1f81062e26284310066007c21a84bd086607440e680bd031608ec30186a50ae2590c19543a7898a172c00f8435004e12f40188433026a04c414083651bfa10a43018349080e59742b897cb2c6203541de80bd05c63f641538aaf074e2a521b5c12103be0c0c263801f06d61fdc1b283ab07aa0f4c05f875318910eae26285cb086a009c25e8031086610a41a4840b080e5974301819901aa15c40e68373877a0b8c1b9903686d704840ef8303115610c42198db50ff50d461a2922a867318bc0908c491c4207443a38a2314d22a0c52c8a5126ae041c1dc8e12860710c421983031012128a181c121114a0dc426384c52bf210a410f8c4911e6041600f8104843f131c9b886eb0e99077e0ef81210a2222ac26285cb043e0a041b884c7086200cc00f802d060605f44069569313e4dc43f480a501ba0904b748bb715962ecc358937a8607048410f828106e200cc00f86eb0dee202488c8121098e1314019801f04823cfcb2183c311e50a0600f80312381087e26384c50862007c0188433014605bc254880923de20bc1e083c5026d077e0ef80a32459077e09084c50b9611e428888ab06e2087c0ef81cd190e5f2a0efc371003e00c409a87ed03bd087e09088ab06e237f4018801f02620a0410f8a688503311c181421f948a299454289ab1505050e21b8433309e451c6d64139820e622a090c1390fe2214c3f981210286087c05e82758062007c09a94ff1d96385c534421f8272) (ReplayFast.packedGroup 6 0x1832082c09f0a5a1ff40148479098a029c09085cf033645442cd8bad1156042459f814309f60d5c3ec8bcf100627ec4d7860d0baa176c5578d63020a2b5c052836d19825a5459182fb160d0416090809f014e042459f87fd005222ac0a18bcf0d8e398c2508cc10209050e1ab87d9179e1ff421b8431086a10cc25181e1094a1a8c5208087014a4ee456b89fb118a523c5578143173a44e407e85550fea1bec8368104828710d421985fb0ad1042626295cf0b9e6252053c8a9013e229c01484310866143c25280a5010e04e423c86090242131c019801f112a029c5e68bd517a62b5451f835f0212050c0b98b3d18321d341208bbb042a1c9c7e14143914e04245e9801f086a10cc3fc98952bf2185c2b48b9b027e058c47791612326630c5908aab01a207cc0708a752b510426218843501fa15542a887f90b8a2cf40818a7e814f048404f88a70052143c09c84310866128c3518895094a029404384790c12131c00f84350062029c3e987ff13e227cc4fd9161125e23140848143025e05cc2aa87f50e9a3e2c43f814902062cec3938b368287048404f88950ff257e41b284c7098a47bc0a1882e82e7048426384310066007c21a8031086604bc2aa8eeb1de21fd49e6874d0482260477c96dd1db5042626384312b9e171460c85510c3a1d3407e85d502120cd41b1835714be2fb2084c1091ea6622c1ca95252c8504265a08a2d14be0cf40b140a78242027c45380290a1e10c421984a5014a2b5c05395cf0b8a306459f8551177e085407e988a814f048445380290a1e10c42198895179e12940528ad714a627c48b08bd9098a00c454180a7032e2d64478881b1b4217541d28aaf187e2c8a053c121013e229c014850f027210c421984a3112a1294052801f086a00c420380a702121fd42aa921d025e050e1e0842882132b5c5e7843708661bec835810585fe2c8a053c407114e00a421884330a1e128c09084c7097a1df46d887830dae1d34988409f814e2254090809f036e048426285cb1f09027e053840d02e60a34084814305aa048408284c50b9600a423c809f0d46131c0d0875103be0e541ea817920764324150987282f3048426285cb014e10340b9828d034200cc0ef83d5072a027c0848029020a050c351801f03ee08340bc86ef0486330a106c12117222f4c59f8535156d07de0148121098a172c052817929fe2e420efc1090242041426285cb014e10340b9828d034210a41b2836d2bfa04842638751098a172c79f81df02f23e120efcb0704222b5a0bcc121098e1d4426285cb05a6093c41c81f682e7050c0848029014e103400f803106de47ac051817902e6077c09b832723de21c49db41df821200a4051836f013e048408284c7014e10348f5817903be1d440b98395028613142e584790d46066c0e083d5276e21c48f787fb0cc218bc377825526ae091c5838aed0b4e397a0a1c1090052029c206801f004e12f40a191eb014605e40ef922701aa29f40e080de83bf007c0188a7507b204da0bcc10918d600a20a1c143024213142e580a7081a0a3453a817903430f648304179824213142e58274829328f43938a3a8287048408284c50b96029c20684c70ea20a340a1824f17162bb417d8b128287077c053840d0242041426285cb0212050c1468029013e1a8c00f93e702f21bbc17b87d30ffe27cc4da820d07aa5dd405f81a1029108360848121020a05e43e9809f00524f9c37786a32c7e07dc1508bb5045a0f1457141df8242041426285cb0212029c26381430ea200a404f840d097a3f7421493e706ca0db436b82f72c7e07dc3c082a105ea3f820a1c40d072a447490091f48273143c0f04109911e029a082c893014d027e0538893013e0414053840d0242131400f802d004e00c4219888f23d610a444a828d06860d941b685cb1b5e591408490610286082c0ef961d14d229fc511813914b1077e09080a7020a027c447840d08520d941b684c5112a172c00f8031004e00b421983431b5e59148f5828d021241841a284c7097a523488e82eb160a1e04b0b81df05e608820a1c4c5086e10c421a803102ea3f043fd8ded220e065c6f94109886257f40ba83fa813f029c2188433013e0a044478029014612a204fc0a7112a0e5408280a70242131c26284bd0b96224c4478427013e04241ec83c507aa08340a18bcf17a62c1c59f8221180e2b5cc0e838704a61e020a1c3d5078a0f644478893098a172c1ca97b10472092459e8179209a3bfc0a18107311228fc0529532849313142e5839504922cec56f872b1f2109262188a9713e624bc4da8af90f6e082c0ba93e684732e345978b470a762a5a106c20d2f6207dc5c68b8b15da2cbc5a3872b152e205c99441f78b4e14d45d58b33152e0d5c0fb8f52841b04845c88bcf17a62c1c59f8535180e622c56b820b29e904260908109036f0bcc5c88a830b522eb2084c0a7020a223c4498121098a172c21881b717222a0c5e9820d28e205d459f820b0212622a106c1211506050c5df961d209a565c7a241b7814e04144478893013e11e409084c50b9606dc53f8a7b041a21fc0a1904c841b0e54218862f28e205d49ab8a590416565c734879913ed06de10680a7020a223c449809f024213142e584c7086212f401881b702ea565c4ff819703260f0c192981d014a33043c041b7814e))) (q (ReplayFast.packedGroup 6 0x684084830915aa2b140538a248213027c0848b6a8343027c09081f082c70414090809f116222b430d86eb003904060828121098e10d425e84330202044437586d521ee05040a1888d0c321df42b4820d02c62e745e48bcf03422f62106c4c7097a1df42198ad315b22b1456681a18eb257120b1c1050202044436a84bd0dd6050c4468619241e05040b181a1013e08341848b66841b10d42198569013e08341848b5e841b10cc22d8f6c834310d42198569098e12f43be8b8b17a22e645e2845b132e40548068aa90eb616b458f8c4514f5058e26381050202044409086eb0286223440484c511e50446090809f0052143c45a41018242027c0828437086a007437786eb0dae22d445681390bde04043fb9775220e203c439816302f604445b58ad506122f32088d8910e4a041400e86ef0d46027c0d08abf157a0e7408841a18fa6624439281050d462b244f989b51076166c30e417b8242027c5b68b9114822b5c5e98b9d17922d641ae87d72eee04fc12593da82c7048404f8105003a1bac45681012eea21cc21b84350fee441c23c862f02c60fac0cd93570242027c45a801f0c3a4aac7144163886e048404f8105003a1bac456843502021fdc88381632eea21cc219887113c622d409c860908f218bc00f80311faa140c4c089612c96110c0248ee1026218740e18e4282c7027c0908dbb16862d641d98ae28203048400e809f020a1bac45686d7086e10d40b191070cb20404108911c8203048404f8105003a1bbc36b86eb116a22b409c85ef06f2058c10b8437086a441c32c8031003e04d42fa81a10202083400e817b1fa9068641481a12239085e20984c70066009c25e80310f02098c89792d08423104c41484c7097a22043c0821101a257040fc42118242027c0d083ef072606ec624420d886e048404f8105003a1bac456843502c6441c3e88413105222d409c86ef06f217bc36b8479086200cc0138031086617d42528157010e0d34c2a97e704c6068416e924b156906868848a5a82c700c4090801d013e041437588b50272007c09a817302c608340d08fd4841b05cc090809f003a05ec0d0c3e70eca0fa20bdc121013e041437588b50c1222b437784790c5e3f740d0898112c2110c0bd80492bfa0a646a298311dc90686219918d0a064f3426a8ccd1fa505ee22190c702f3012476a416382e600c4090801d013e041437588b50272007c09a8609115a1bbc23c862f086a10cc9b681631faa450c439887113c6140c4c08961088601240258ed482e7027c090917482c704842638751003a027c23c82c707d2459c71441058242027c2188433020a4c84014816329f622d20b1c105264200a421898a102e904263e98b5f227228c2082c01f004e10cc082814100525c6c3f490df21ca02a2082c167020a048404f84c7098a10c400f802d0062143c28895690b9622d406d80a301ba02943f48385101a087c0be97c906860d0409a82eb20c238841684105886210cc08284a30039041621a87f5086215542a7843721de14b4090809f098e131425e84330c361ec428a97c90b9e441445a88b126e243d423c8299017a203488394d121760d0c8898e43247a6204b3e86b11791027e2188433020a229401485111b6a041445280290a2210c4219809f0945029e3e99138813f027c08288a5005214440f080a70242058c26285cf0862007c018810907ed058e08288a5005214443d696eb014e027c1838893098a00cc00f84bd2b9e03843b2824103be605cb218332820b048408280a70286058c455840d08f2027c29684c50862007c25e8031086604240b987c30fea05e42e78551025e48740f095e50146609c91384fb095217fc0c9888103420a64a6891eb078605ec43f827903ef1c9c5a98da1155105ee1ca80fd098e1d340bd82832caa38c20bdc7570d465d6c019801f04820c4c7a3817b0f3e277c4ee89f5136a2a8c41e881716a90686019801f004e12f4121833b14fa1dcc06a4179898e048404f81730fea1d3405381090286058c455840d08f214b40cd915102f24f9c0bc81a11cca077e218801f25560e0a0d0c01f0066090c214836d2c863f0a0bcc3d92a4905ce090809f014e050c23c852d098a10c421a854f0aaa173c0e1819b22a238a20b1c0a7013e048426384c5086210d43f5888f2bf2153c2aa85cf038a06e490391ee820b029c04f8121098e1314019801f097a2eb40828bd30fd60dc44528bcf0286457453c888f101a04245e48ad7302e2f642fe877d0dd62cfc120989b0eb22efc10a8fc6828712f428a801c820b048404f852d0ffa00a408287890a220c1c0f08ad71482050c17c8bbf100a1b044f889f913e626ec4db892f23061b6c5e4824b0c3e55848d184dd312a048456b8bbf0d821f541b087fd005211e4019801f167e090410a831b13ee192402496cf29423ed20a1c121014e027c26285cf2b9e2cfc54b8121013e131405385cf2b9e2cfc3fe8029020a14441838ad706c210c421989f9122a128c25286db0dce021c5e48bbf042a526a082c1210ffa029c455840d179e027c2638431003e00c40848b3f0fb20d5c082855105f203f43a68bbf30b21ae44f98ab7125e0e5418d820b042a085c56b8b0706da417c8f59324820b048404f80a7175a1ff401488ab02122cfc0a184fb086a10cc2cd8105173a15a42ea8a97242e) (q (ReplayFast.packedGroup 6 0x2eda00fc0ff005a10cc0138121022210d4a8d8809014e051c8f7801f177e2e5c5528b87006204e444689972abd00c60538b87172e04845df84c51746030c2e585db2e9900b60138121022220242628431086a153c2aa811f0b9e04e430d801c803f04243228121013e009c0888809020203fc0a38435014e10dc019801f312610ec0a081391162441c0b78031005a04741208f3e806300c42628199020204840fb94c2821304840138111101204048f780ff028e10cc21a951b097a028c03a8141003a483c338843b312503fe053810102424f9c21a8433004e027c08880ff0ada0d2c26384c5101247bc2b48873105e12f44588619003a1b7c3be9667042610c40a991d90a9e18243a68033003e00c462480bd005a5a1c0c994a90482385c0848b6502762efa084c121003a11e426380a702021d3432298931dba042411841498202029c09083be81ff0404090809f03e2029c0808121004e027c0888809086210d425e814901fe1904c3c86330c8a1c9c5b48b9902ce058c1258bc50dbe050400e920f0a9e53f20b3c437086a0fe41f98bd1220e2d4a0b1c13f02020d7c013811110121a8c45d893d128626b44e0891504e6021c04581410dbe084c8f78bc509f6143c407956117521f042ae861081ff029c080809f16ca03fc5db4111804e04040538121013e10dc21988ad0df641b4088956516c9044621984370202048404f88ad004e029c37d906d02ce0444c3c872702c62da2088c101004e029c37d86790052048404f88b50c1211e40b6817902e601bc0808111098e029c090874d2dd63ac20bcc1010242044426380a70e9a40aa0b9c4d3279a509c232416d8202048426380a70e9a10cc8094167820206820b1c2fd163d00b608080a70242623a013c0270282131c053812102021d3404f84c5086e10c4019801f086a00b40b395690222143c06e817d11620904082852d0fd6441c2a7855502e6173c0e294dd29a20e5a082c10102ce04440be802d098e131421881412ad2028c28780a702421d3400f8031026a5ba409084c50b96029c10740278202029c04f801f086a009c2198479005200740a1888d0c32107cc4f8569015256cc10694fd061248e2080c10502c6048408088a3014e131421b84330dba05b42e58179028254140bd81b7202205b4053812102f20504adc8101114654142198163098a172c21b86dd02f65c7c2d3888b08b6605c5c141b7814e04840a095b9086611f49ad85a71edd05ee0538b8908762eca0bcc511060d05b60b190f302010416082816382021ecc378801c820b0404451888b014e131421b8033003e009c25e843302ce14443d887ab02821a64c0b817d2e3617f412080a92b66557ca8296e908662b2c5cb8bb308b6176435b901a820310c421980290a22128c0148511060e0484262843508661eb4b758101020a058c4488569189218742e881bd017a05b415382e3014e048404f8aa515322abc5558f1d150d058e3d380290a22041408087ad0db60c1c3c4809f024222bc9688867098a172c21989e32dd600a423c8431086a12942b480a302f6058c0bc8505200240b49588ea882f3048426285cb005211e40538033003e26044b090c702f23aac74a81b710725a6c74c4179930e26a404f8121115e4b44433843302f2419c80a417992fe42342628031279e074c0cc82e282c740ec7589013209240ac820806f2f7904160148511020a05e43d687a702020c1c3c48765005211e4b758121098a172c0ef82ef014e007c019823f005211e404f812105e20bdc2d3816283bf131425e8433207640f4755900d204a56bc8c64179820a00a428887ad0f4e0c1c23c8789014e00cc00f86090eca08fc0b1c16320565a748164163add614244bf908d130225840b190c71f15058e2198fab1d2a43847e241098a6a093ca368eda820b17540808121005214443d696eb0d461e24262801f00621744c4380a30262041444894ff014e048404f8b9116ba2e1c5c68b930fb60d744008a0f2bd5041626281210ba200a423c84bd086606dc755900d204a52e44bf960c820300a428881e1013e1eb41838479014e10c4019801f086a00c4080854f312a15448748241267231243b281df036a590c1c88358820310c401484330a22129404381e10a5a048404f87ad2dd61e9c18384790f12029c21a8101115e18242e28617189215a44f18291021204142aa80fd02c610c40148433094a021c816812105de0b6c5918b21162a28ac3ed913882c7007c288878908f21eb4b75852d0f4e10cc4f18c49017e0a642819607130225fc002891b211a39dc8538eb2820b007c05f82990a5a5bac0148479014e00cc3fc854b048204141bd81630a06581c4c080491236521c76f416388663ee47d493fb1d2504266dc8e0e820b027c090817307d23f747ea946d02f2581a080c4310a22048404f87ad060e11e405384c50066007c21a88910b9e04042aa87f9048231243b281c7037a590c83a83588203070c62440a7820a029c37286e70051029e0828431086a12f408087f505f21554053816301fa0424375920f003904260908bcf013e10c42198029116a04445e681390bde12943e98a3d1732021c89c40a78202041425e82f9014e0444375920e814f04043fa843505f2058c218855501fa0414090809f086600740f084a50dde1bac04388b50bde) (ReplayFast.packedGroup 6 0x98cbc782811c5d023e7b68003011e3e1404384fb04ee09e413980390076387c89f8e1084e73db404384fb2f1e09ca13cc28d286a0a6426984831c52461c8e7860b04f2234a10bc4d309065e3c09f82171c5d09de13b828d807238a213bc4d3090638a412dc2171f19023e0018f6d011e096c392828d0e320a0414b425b9eda1c94001828d011e0a4403484832f1e096c71782771ec9096e7b6848304b64b647af82a711a6580c71442a79eda09e64b582792299096e392825b052201a42418981130623544678091060a473c714425b8522120c12d8cf11c450a3603484831ec238acb01829f12da4cbc67288d311aa4c148d594d0811f000c1488f6d011e098e6728269304a38ca047c48309a6023c148872504c61a8c1464291807200fc711428d80d2134c241820f04b61e547198277ac060a7c997831d11a64c14a6887e112d6099c646420f9ed2085c711408f9ec23e4c715803f042d000e7b6808f0e32000c14682971eda000c047828d1f1e00f4bc740038006023c0438f3f09f6083a001c08f0e323db4001829104ee0a5e043803d090613ec08282692f1e232c46784b712d6260c3c480e3229a4b6427c8679278a3e52148c003051b3e14140c483020a232c467896b1306453496c82798cf209d67c384f510ee36a2001c27504ee09e4001803f00763ce47b28ec7269a1e745028ee3036a26047a58f0d11f6555a13cc27504ee007438c8725010e13ecbc78f651f82096c162878901c61d3c860862f27c642d47ca42779ec25f0c7c74275aa9e3cfa047cf6d04ea023a0b9d52d0a5a56fc3a9819b2ecd023e0b98f6d00d2021c27d808f04ee00ec13c8d011f8244fc76742799e9244fc76942779eda01a404384fb027e3404139d4211f8104febc78f9c811f3e1424182731402023c4c08005000600ec47d891b1f1a04fc14c90a6827f196ca96852d010e13ecadf80e3033634347c38ecb24da3b8c78695571e9d023e7c2806909a6120c5009459096e25fc4c18265049625ac46794a3011e04fc1af8a010906134c4bf896b2946261c4d48981123609dc1628f3e84ef196ca968f8d0a5a56fc0cd8d0d2b7e196ca968f3f047a5eec09587f903f6154c38982db052e145c3b583ff26e508e601e82391ed105ce7b6817304eb4984139c7951f1908e6134982482e71c947b6806902e608e4131803f1ed234047b2426384c63da425a8f6484c7096cbe182618f2a3e7212dc4d32c1a4b7c13042399ec23e4cc118f8e82e7021c27d80e31eda08e40b98003007e00ec79c8f691d8e4d3477181b51e9609267bd8f0c82e73db411c86a30e4a05cc1628f39049e09820b9cf6d090609240b98f391ed2015c32e87952a2e12dc4c0826512364e5c11f41739eda08e4351872500d2134c241808709f6096c13087890e9e1d5438d8831049e015c9a6819b139a099413e82770122233446588cf133e25844b589830886528cb0992d90ab618240b981ed2335092611c848304923ce47b4951713020a7498a8f4b0af6084a124c6a30e4a01a4269848304b6092413087890e9e1c14182879501223e648b488ca84c3134c241960d096e5764a50945912fe260c3f085350c3e25ac4678649294654ac4dc813f06be5d2212dc62f0cba5764127c7951e9109262ea890b09a601a42418249096e02443c488cd11a21d3c4b08705088216747e542498d461c94182824789a6120cb0695d9294251644bf89830fc2187c125896b119e19248e896192a5626cc09f98a484731a8c39284d309063d847c991bf007e1e54a2c8981130e25fc4c195d92942187c98a89a912d6233c3f0871305b61924b0c952b0ed626cc09f85df314908c6a1692d8845b007438c84f9015a12fc425422185ca2524944421f83a607a49568f0c842f0a7c92f4213af9e3c32108c06705ae339a107c2c5260e50d4255420d85b609a414d858483f308fc11e82050ff21f3a0fbc01d01e6017401a41f1a23a22ca0f0c7f906ce0cc20efc3e115dd06de47596528343215c09e82992dea52c4264891c82f74a7493541798e364c3cc2241739f323df48df8f7082db02bc2cb93c282cf1494293934922f1058e3fa924682a34f9486a95291b2a55fc87d97c48293070ca1f80ab0b1a04820a1c49102835edc3469590827755c425894b6827314b4ab64121803a03cc02a938b032651240fc8d67028e054499c9197025d044e00e81b90b1a03cc9b1944923a601549c485cf27e617cc6b38ec103f1044600e825b04c200d2084c6d52225041624190a882031234aad40ff9c1209ac6f3407780ee098a061cd871169029e249951c813f139c24784712fc611ba019c79921ad00c601c917f2fa100a63838c7b0e61007600e84311ebd007e0e681cb017a0f9a00ec431086a040400f8031014a00a400e81430c36506408084c7003e00c405280290ade12f40a1888d0efa0504053817b29fa557c3ac8f8c8063007c26380a7024204043a68431086a12f42198031028200a400e8143083e15bc44686190c3620243be94ef0ad2153c0bd94fd2b72557c3ac87272b764052018c113003e04040538121013e10cc0a188b508f229e405286f713ce0412016d31511c1009e3059272803f007c09084c7014e04043a68f8a803f009c09081111016040407f802d003e00c4c49843b2a460502018c09f029204040538b650612)))) (q (q (ReplayFast.packedGroup 6 0xbee04c8f40830b42fc4bf410ba67e3c34026827701560bec17e8f4d1d063dcc3ce84d9034e0b6414e837d030a042c4bf8f710a0a11e47f542fda67e3c3417e8e8485ff12047c442fd85fe0b64966829d06fa0bf217fd42f1ea90bee99f82771ede3a1c14bd42f1f1d076e26995012599009e13b802701da076c7ba8f0d04ee3a0c26c8f4d056e0a5a0edcf0d0af6134c0ed806f0342424c16c92cd143a0bf47ee41db89a610bc2bd8e7f09763a32076c2771ede3d8474397951f21009e00782771eda3c340ed8e8505b24b34470908d11f6246c4bf94c1004e3d5414e837d05f5009e96688e112360b64786954f0612009c7a5972d26823ce2013d2cd085e134c2bd88e112e61c5438b88e312de2584037847b004e543c17f81fd0096005422080ed13210bfeaa787a10e320bfa184c29b053a3cda008c4d308f6012c008402783b2009a17fc3cb1e85076e2698f0d1ec23a1c7a8847b05b20a741be92cd11c2540448d879d051e3e3c0fe954f1e81004684c95d908860bfca12400f9e1a09dc27d80e3001e0044b118277011e076c7bb8f4d1ede3dd474196ad056e31ea0edcf0d085e076c2bd8f8d06120c4e87088e12a963e2a184ce7f2a8e3a320edc08f1d0e3e4c7a88f9105ea0adcaa4862f0051004613b81da801f588c786827709f6038c0ed933f060e3ddc7a68f6f0e260b6c14e8f7b0af600440079292860f10bc17a857b06061e5438982db262a49e4470867d259a3a2a181ce8f285e3e720edd62303b63ddc7ad8f4d1ede1004389842d0af64a420edc2dd05a60a740d3837d03b63a3c16c92cd05fb238447d891b05f7555c17cc00f051d0bde17b8d011eaa0abc7e042f79eb20abc7a442f59d0e3e4c3c88f8e85e7421c7a442d39cfe3d641698f4a85e339fc1578e7c85bb3d847438f9305a743844c491be85a320b41c842a78aea182c2d94297802259ba140c2a10902275213cc9d3200d09de06b826380063752123c2db0e0e1e54a8b923b130245c448d92032e1d08e6294957283db007493384f9015a113c2268657192231bc6bd41db8e2615ec1be8901181d067e96c8f9483035d44715413f833e0602082c1ed03b9015e2c394408007000c3cd80571f15000e7b692611eda04140018e28820b120c01c8cf08007000c7b68057020a04fc79f8f8b0906134c500897f12d6528c4c0917128b219fc0348d012b5610e41509771213e1f6c32589b31e9e20d4464851d30b904fe7b6800300ae04142418a011302261c4c19171123624a44678f3f2b56076c138978f0126001401d8159042e3b4409f8ec4842f50fc2a481c327fe49c20edc0031eda015c0828a011302246c8b89459087206847c5870d2d7642743ed861f134e513a0d0c2a11f1504160d082790209068624184fb052233c47188e2328d65bac25b897f1c1a423487081da820b04147af84fb2dd658344bf908d21c23a12082c1052f8609c47b38f3928d656acbc78981130e3d2c0029171123624a409fc2a12d76529c1ce8310820b134c241842f020a3d9ca359459130225fc8b8891b12d60a8438696bb213a4f24a2794a3102a1f6c30f96b0820b120c27d833680af015c7b68ce51c5206847b6848300ae0414467898304d200f4001978f096e545c3c4813f0e324b9432d8f88827f04fc32d8cf92a59068602b8f6d000604144678983119a25844868269007a134c24184b70a061e240d082390e325ee497282992b0506863048443088218bc296961a80af015c0018f6d0342085c01c803b1c3e4d8470842179eda000c02b81a12f1e098c3c482170cd233e4969421790ae091a0d0c48305225e3c0d082171c5e3d9438c829f19e24cbc127c78912390686392824f0522134c241865d04ee1e240d0820f8e324b920d0c7950f12083c71981a1053e4bba13bc29104c7120c6788e28849f0a44bc7806909063ce470f9603053e234c46a930529a246ac99742478f12093c7e087192f3508b68d28549038649c4c1a97ea80af3db40018057185a3cfa02bc483048e5e3c02b87890f2a215c11682c52f7254fc09f422d848e3ce47e08f490e321d34317864d088608b466b8e7c848f00fc01d8f39191e3b1a02bc48309a628044bf896b294651644c0872500d210bcbc784b704ca099c1318f3f00ae0b14ad5943f2b523c3413b8f651d9e091caec94a10a6e1574387903284ef3c3416280571236197411f81fb002a03ac2008ec484c71c941318f391eca553c7b44263abb252843f091d0800747740018f6d04c600f41348273096d098e7b6800309a610bc131800500763e2c3cd946b28b226048b8891b04ee0a041508c7327925aec84e93bb294e15e42bb857b106e187c16b894c8503246c76696b305424f247a894a70ae60dec1be938b1e1909de7b6946b1302134c241842f1e823b0c8b8879b01361c3463993c91cfa4e4479b857b04ee3d0a131c27305021d5c269842f096e2804a2c89811f0a3e2c9e4857722e24f24b5d909d0af2098a140c42f011e28044c0897f22e2246c8468f851f163e3487096992d5a3c34140828daf9e3d3a140ce7d1e6e06ec150939d290e4de47a14279807a134c24184fb020a09a4bc788cd1196233c25b896113061e6c3ca85031ece5bac2218441132a3a3213bd57b1e1909ce3cd8f8a84c720dcb50408f8f365a2a001cf6d0006023c7c2803d19ca) (q (ReplayFast.packedGroup 6 0x56acbf28f6d01363a12035c2df28d100467b6800f04ee13ec071801100d6069c073981309f6038c04784fb05fe3c22073c27709f6038c007801100d6069c047809b9e7e02647c5408f809a1c6499f808f058a4adc9a6408f80de134c0478f3f055e3e24135879d00de134cacf408f9e6e3d5414d82d90f3a253a035c1a7001e09dc27d80e300220bbc035808f03420b6496688e111ca026c48d892913520c3479f98130f6a347405e8c4b01ce0e6c9fd8c331f3d039e7ac8fdd2fee3d5204dc06f013208847cf406b84ee4cfc61692cd11c625bc470891b00d65694181406b9e922e3c7e0402d86fa16040ec933d11c223ec48d82f9030d00460088f6c802b0a7438982df0802247c869891b11ca250449189d3278242c499e85832b5a1dac0eb806b2aa10046007827709f6038c01681a70022086c00a8f670f3601bc26992cd27f6617c84988e12e5a18242b99171037a5b1200ac277001e13ec071802d034e0044139809a8023004400a954f052e0cac7b240159e963ce4157806f085e0b6496681fd11c2246c147837b2e5a06f42c68113032e0054763401180220b14bdc40118e323cfc04d8789061207f448e801081370bdcb06402d89a609dc169802d01ce62bc04780ed05b24b349fd809b11c2239423d917112523da4388970e81db023c7cf8f6721c22624b0640e7805a09dc26982d3009a0b64966829d11c223ec48d80ed01ce0b149a6943f2b52066c786840106fa3b4c14984b9243103b6966908d12fe23844b0891b053a0b64037822105463da4382847b00965834127844281cf0bcc23d8f38805b09dc26982d31d1e3a0423d802d315e091c746402d9d1e134c74091bf1302246c169804d080256947868e7d058a56a2007c00f04ee13ec071802d021603b40d38f6d09b201bc0b992cd11c245c47c5879b30be424c2cf96ba802b039c023801482e73e443cd82d9013251747a098131f1d03b67b680ed03b61d5c13b8e831d023a3421784d308f61e6c282946d130225fc73e9171123625844b582c125b639d40e08295000211940d0909d2d76433c38693c90c661904a2788330aee4a2a085c02d2c46023c0858173033e0a047bb8f75281e271c4bf850508f259fc87542818216067c13b82811e1a06ecbe795bf05320bc4317954924d611e416e42f180de023c96688e122e242747cf82211e8d0a06085819f2c4615ec189857b00de424c7cf419f811e09dc7418e8f1d1a1c1c0cf8f0d03765f3cadf8e7d05320b6c14092a71d16434caa489c72cfd067e217969912fe530474598132a9239f431782b32ec105ce016810b011e09dc0b9819f1eee3d6c7ba82df05e206ec17781a130be591c63d970f1e7616ac1608c2285e33ddc7ad842d05be3c342bd8c0311ce2484a06419f811e588c217819f0972068496688e1211a25fc283960d31323d9c0658f68833f023c96688e1211a25fcb068f672a963da20b9c08f2c4609dc7418e8f1d023a340cf870708f646fc0e0968f130239f448d896105820a5416d8005277d042e04782771d0e3e4c7c8810b05e2604caa481731e8100b6bed802d009a5df40dd8f6d04ee4cfcb1183071e190bc617a8f6e805b5f6c13b810b1eda09dc771819f2c460134bbe81bb1e1a0b1c217802d05fa0bc4a8b87891ed23b4c950885928ad00b613b819f0af611ec7b4802d21c10bc617e8504833f588c7418e8f1d0239d43ca847b2309003e007819f04e60bc40d38f8b1eda026c23c90eb0c5e3d3cc5788390e6e4bac4e342f1834e3dbc7c8809b08f212048758f8f0cc60bea0cfc0ed033e076c7b6429788f612047b241db84e60c940ed421b9e965e547ee419f84ee3a0c73f8e811d1a134c23d879b0a0a26048b88c7282e718bc013c2b30051003e00e800f04ee13ec07180270e324d9c18d933f033e3d347b78e831ee23dcc305879d2ade26044c3899f125205cc79d82af04d6566a0cfc31b267e0bfc00e827726ce0c6c99f821b033e4cfc14b421b8e323a1c73f8e891d1615d430594c11302261c4cf890d125205cc73e82f1043505ce162866902e5086e3ce871904d60c443d1931d0c5e086c1d683af0b650c6e0d38f6d06360c9623d8f5e833f0bdca60819e863700749b38f8505ee4b647c342f7a5d625fa0d3c2771d09009e13b84fb01c6009c99f8f6d034e01bc18d847909024c1c7ce8fc105ee088218dc27705b9069eb1182771d063a3c74587950cfa1204a2f4027801e09dc013810b034e3ddc7ad8f4d085a0c6c2438f731eee0b7c3ca962304ee0bbc14e83252fa61eb468e80bd058a312c79d85a12d550c964c0897f12364234853831d801642c218dd517130225fc48d908d2162002cb5c41a7ac4609dc16981a708f612047b48f6521c2238448d87ad1ed20b7c3ca827705de0a749448d1d058a3ce217ec98112fe258484690e11ed24b6c76942dda10e0c0a0d3d2cd211a25fca8b8f8c8217588c16e8f6e804f588c0bb82771d063a1c73f8e8f1d0211ec8df898112c24b6c73a81b5269a0a742808e7c801f09dc27d80e3001e009c085827705fa3db4786857b1d0a0c6c0d38325066211e4240831d1f350cce3cd966a866313ec788832b8f3a076a192c1a70af6127c7c5831d8f360adc41c89a286373c342698e8500de15ec8498fdc85fb042c13b8f6f1d0e3e443cd82fd1a063e3a17ece873026) (ReplayFast.packedGroup 6 0x117438c80e1015649940269485030e445cbf282750996136479c8f651e963d8c135879d055e58e4228418781c2117423d9485030e3d9223dc0ab009a107c23d4187afb602ac02681871ebe107e2498fea830f107c786847b1ec2620c7b190bf0f3a061a23dc71901564994a42807921c6124c290843323c1107e38c80ab24ca09dc23d8f611e72107c7b1447ba752561a232c04b08c911b602783d688d700ac3154465890e562403844619ebe117ea42807921c6124c8f08c970a3e10c222ec3f308b7000c7b544598f461c6493284f107c21d3442283eb87d6166429291ec88af5cb47e4445185b2505a21ec7e9101910de2fc8476886b13648c44433992e10c687d97c5050a0d142b5442b8c1615d4919956e88430fcc800441f84d61e74ab783d3930e24a414d959a85771c649878d5305750e964c0899f07490aee2c783d308a506de18a9123057606dc46b441b90e222aa20bd849214a1bea209c2c72689103e01e83fe881b4bb4aa94403a4fe093ca1e43ff84d255d474b83ff11c503b619b80ec87ff243c04643fd8e321e8c3a743fb88fa4bc21fbc2c306463f921f9c33f1ef10f86af983e087d71664315852900690f86c2385990f8e19ca1eec0c101bd0f6e07a80f30b310f66c2381d887af02bc079803487ab60343c043d3aa6e1d321dac2c507690f4605793a903b10d3e02d81352eda0d3a1e1c3c32a590f3e60d8c170d7230721e4c62b078b00d429480fa8787320c3a643c190ee186430143bf85260bc480e43bdb01254b21ddc03f1c92110a1dcc719269a1e8ca7b88452fb61d3cab9859503990ed633490b687630b5c69043af853e5eca1d6d71529490d762b9835c87571c643d1877c874f20dc31c872e846b15fc11a438585860e12107c7a3041d0e9630585ae867b1c7419e43978f5a54fa1c7c62f2c950e163d19534870752ccaff43798a3614e21b9c8d5123631921b5c8392f0e46ca1b3c70d20650d8e428874c86c31c6462e41398c5e04e21afc03f22750d763cd92fd0a090d664af92da86af070419180a102650d3eb6693f0867f1154001433789ea0cda19ec59103b10cee27b9768867313ecc4343378b221c840ec433585863012199c71328390cc60568274845b02ac11642fb85f64b32195c8772d5e2542192c4f50b0e02ac11987210386369ca21431bab4a247c8698987138e4634b86831388f24f72184cceb2ec60c1e05583038b0e13dc0ec42ff8e86217217ed77329790bee14d82d907ae238217cc0c101c50bde0da82f581e6512411042f3aa5a612c941426385b64efa11ac71712e5067e27a824f01db13d485c81d881cf4d44920836915dd01c624392dc8007000c7b6400f83a62542001c003001e5e82001c00301ce01c4269842f053e098c029823501da1e6c17a8041033e0bcc76794c103ae2602179c79b234a49c423c862f299e5e2c4c0419f853e1e6c17a8041033e0bcc7c284d3085e3e247c3977329810bce2698f8909021ee40cd89d72b9903b6179829f01da0bdc3c4833305261c6496986690b790bde17a80411d9649c43348f8a81db0bcc14f80ed05ea00040208ecb1f16134c1498719260e4b4c33484790a421534a6787b912fe25ac23286792d823e140d28f0d0b2e1f3a179c29f01da0bcc17ac4d305fe589a11ac26300e2127c8bb826300e2127c99f805301ce000c27c80ad09a63e2c17a82f71b0a08d4304926b089a197c32785410b7e0b4a17bc04300823b0a17ad237046a0bce0218f3e846b134c2178d852a8618244698f850c163e1c43b8ebd067e3c320cfc79b046a0a7c269842f1d9e12043c28cf10f72260400281af033d08d67c78ecd09020104678401d803a08d2178c01d12250b7600e930085af00746c642d3803a35ba151c01d257d055600e8154852f007463b4295803a327a0f5c01d03d5094600e8250828b00740a24293803a4302147c01d08d90a0600e943884ef00749b34275803a5eb2139c01d262d098600e937e84b700743bb4115803a0452127c01d104108ce00e9462844300749c4421b803a42b20edc01d0465076600e84ce806b007401a400383b2039c3cd80031f1a086c7c4400383b2039c00180711baa127c8bb829f1f1a076c8d2926b0c5e5c344e788dd28c2506c76141db853e3e1479f80430e0e1e6c2698d8503b6550a10dc4811a02000467841dba36a2f0446941d981ce01c40018dd503b2086c0ed8f8b053e134c98384792c4e1414000898112fe25ac23282210cfa3e32123c1a51e19088648d88d518ca3e7210dd33f1f1507667c5933f03b6076402182ff19e1076e3ce826083b30a7c2698f491f821204baf41d7a2e213e405693c9213a5aec2b9862f1062114c6379222836321dc30e41a7856618920c3c97f2add01c603880e7030e3d7a0cfc91b22e25aeca1b93c92776529c2d282d70361061e1568c8882e7311c37d410b858654fa076c79d1f1101c67af80e71f1603b40388719008a11ec14f8cf1049e284207ccecf25e23e3a038c04508f633c43ce8f892c0623544c088d312d6237423d829f29a201142699187085e3e1496c859d04ea25f433c87170e2a11942308071132103b6022847b09a6096a073c00f1c51034e00e8f0f01a6474a04dd4ad087d01ae3ca806a805b0b64016408faede4632008c1bd01f24d92007c00f04ee13ec071804d0022))) (q (ReplayFast.packedGroup 6 0x4d5c7b1419581e602bc194831f2c1251249b1808104c21d52038c0711ef1032624592da8137018c27194cd11be0322038c003046202ac04d84f1269216240388273041d01c6118809b0e3202ac13a8071032a3f040d682c7255652bc3ce803700b218bc0ef83312bc2377a0efc79d091a3d0c26a95d91e7100b614e802c835b06540388dcb032a3f0411880ab26921c6404d95dd05a201c414385890b1609d4bc18f4303be06b43ce8f170f46338a0efc4d5091a1e7401f95d90c5e083a0cac0710462026c0ca81df058e4aac02c938d1bb658846e741df8462026c0388195050e376c05587192bba1e74135934905a2373415781de832b08c40559349013616242c5819508f2122424697e91ec9065611880ab2692026c2c4858b032a06b69d3820e832b026c03882870f460654136879d083d06567b297b90532083c31782a6813708c4bed809b0005039e416838c813708c404d827701ce081c0ca40e785e2026c11880ab2692163c19b84f10e321e8c43b81ad0efa01649d3869505e60aea04dc0e700e2026c6e540e784620d8c10380e70329081e055934900fe0ffc103436380e20a1c04d8fc1062a1874bc1879d0f46341204dc2312fb6026a1b0c3a525b1026e04d800283bf1e8c0ef409b8462026c1b187a306c10d8e11880ab2692026c19b871906c6354c1cd82f30f460f0a1cdc0ab269201fc27883c886c708c404d80ab269209dc03f8207035b1e8c0d641df99a2338c05e8c1b07420e6c1d48cdf19d2345c1b281de832b02ac9a484f10e3249543d0819481cf02ac9a485950b2e1c643d091430945026e04d82f081774474513838c813708c403f80ab269213c404d80bb00b20d8c413824f0c3a1c643d189ef244102ee11880ab269201fc10384f100e20f842568c972a3a5edc31585250bf20a3c2cc91a70f8602ec3b89326813708c404d807107fe11643d180e687ff02ac9a485950b2e1c643d09143288e0ffc3a644599bae373c6ed84651bb10ffe0559349017a1e8c38c848087d7020c1ea436189e21c6405593490b1e0cdc1b088770efa36c434a82eb0f9e102442892f91159026e04d82f180e2038a0cac68f040e09741ea409b846202ac278819500b2026c17887a305750bc60ca8231015613c404d8d5305e24d2403f82f307931a54a7885f70755026e118819500b201fc04d80ab26920d8c1f583c919761d1c0e695be879308c40559349013601fc02c836309e2093c41387191b621e0c1e482e9068a10a430e88b087d708c404d81950c3a1e8c055805909e24d2403f8363049e209c3e19847040e1c642018db10efa1d44315828f2a3a111c45590df30650d8e27883ea862b3e1c3058f84832b1e8c11880ab2692026c03f8207035a02ac9a4807f040e0f840ca80bb288d081e278868f1b5211dc4138cc4835b08c4055934909e201c438c887707561a5407688510e9a1fa445585ed18c1065603f80ab08b1026e3d1809a830f01540da80be813708c4073871901564d242ca859700e2026c0c3862f22860a1c0ca82070fde1fdc3fa875124820a641539783035a123418a90911d3d0c562568cf70b5a33b2103c195046202ac9a481872c12188405593490b2613c438c859507aa0d2c2b591ec832b01c411880ab2692165c38c8595030e450c143862f01ce026c10387ef0fee1fd43a8924105320a9cbc181ad1ec21e740ca4207846201c405593490b2e16540c3914301ce3384b0441878462039c04d871901564d243a68187090506b67e68ffb035a3ba20c3c71904621d340cd80ab08f64d22073c4f10e3202ac9a4859500b20f44229874d0fe20d8c2a98207036a0c5204dc4f10e3208c405593490b2a165c2c9857300e2061c3a7962f0c5e450c3f788312c1218843c082d519c2039c04d82a7194a0abc74d41878e3208c405593490b2a164c0388299030e1294317845f23f6129c34a96090fee1fd492082a7017a5e0c23084d51492306c3ce803d1d463ba403183fe894f13c41ea834b20de47b2252c18704621c64055934909471d34241c20710a25822103c4f10d2a18b410383d4830f08c405593490e3202f40c384818e9611ee428831589e258244f786950c5a47c43c0802f01a206420c3c23101564d2405e82990e3201c43a6862f08be47ec153818730a253947fd41878c5e0a9c67081872c1212343fb87f51f9a49041348ee9062a30320c3c5930c5e0a9c01e8ce12c121fdc3fa924108c24b644c0890d08f609b4906818688f73f34bab8ee888c33ff4bc194e4854f5e0c6a140e78e320f442ca9609228618843c082d501ce136403180c911c2238c4cf88cf21863ff41538ffa81cf3a7c7518ea1091a2614153409b807a12242218965219620c404d82a70a5a14d40738f03227639ea22fc6590c9a1086b0493488807100c3a6436387a20d8cb04433189aa13646f283311b85107e2568cf2856315ec47c423180e203920c3d0c3091a08c2038c18701ae01c47d98421290a01c420f8e2705623dfc13581fd0c7e420a20fc18700e21084056841f1eb91086210807180e23cfa228c0411dad01c60c380d700e1107e20f845e80e31144714804300064d0c46b896300e252147c444518006061c0568451083e3d7a228c4610005107e029841e830f3de4742845d290a3e2426c818723123cfa0c3c45d01c2061c23d8e9c830f) (q (ReplayFast.packedGroup 6 0x394a200d51d2da2469a1ffc60b1bfd0fce03c85230a3e31e401a43e1853e566a13cc4e130ba09e209bd1992c4a04da0d3c2d9034d0f3e1668afc8763499ca968657205e016405581c321ce4c241d843c98c7a540a1e2c0e32ef21244ac843c380c63f8a0dbc4e112f6266c2f396652ba506a60d481b6877f1c348b443b989c6367a1dbc1ed05b90ea664c90ea874b48146b643a1a1d6579cbdb862125350e7e0b7951926b905b633580790fea47840b6839b80f243ec92481db2f890b76070849300a602b405384f305ba5eda169c54b0a860b4a1c5c4910d1e13c4bfe8fde870f124487595e72a3a193c1b1c67102c50d569db81dc86631e6c159864500510c1616f941e85e313cc248807f08e61a34bbc80592b21050624f8053302a0502170c6410a5e1c2cb5042ddab0a0a3a163d3c10577239c60142a98cca1d320bfc2a902fd0abe01f84892bb109f615a81a30172236c48f840084f711fc997427386e6274a122c713048a5692136c01d1d65094e1b98980848b4ae43b5423981ce0e2c05781d88023162400840ffaf0603fa11bc39d30cd06b63cb81ac83ef02bc0fb422b80b63082112c2a1128d011e023890e84070d5449a41eb8e4a0b820d8c4c90e7d06b624397fa833f1c3475d419598da43520c5c0af03d5059eb7491b880eb094c3bf407186da0e1a00ec3f31eda01c400e81670f4213c438c868f225a36a432e92550caa221c44188890ee601d413e82450aca38920b3c01d0f421c64038865d0e9900768af8071003a1c64932858b0b1255cc1074077a7de01da07ac7190ad6149493240a5a9fe3d7a00ec071003a0b0cbec40a3b03215aa015c4112cbd007600e807102ce02ac9a482c5077201c405582c501ea53dc27880792692093c0529573045600ac29280a323c105ae1a0880c82cf059c00e80e30f4601c433480ab26920b1427887190ea2093cab9852518c1059e00e807101eb0b141fe401d8f460072052c07900a200d411c9348803b029438c84f127de47ac07a8071003a199c89080e500f20144334862f0caa38840e8835108520384101827b06e208ec054847902ce0e2c136861d03ea469c0b588890efa11a45fe81ac82d7074471082a711561de470e818b1f99059e03880e10cce1954139960920fe05ac20d40a58f4601c407a80e5003a02940288667065e0d141158c4701c207440d88273058d02963d184f101ca01e40388051003a199c38c80e1015a065405288ff23c2055c86f80710caa06c442281672ae5029607280a500e2038405680f503a2388400e86670caa1c64112874b055e43f40cf8cf50c3a3f5418a82ba844b03d4072801d014a1c64070819500e2074471080510cce19540d8880d068a080cb17823b02d65c0415d81df04da0c547ea420380a2199c32a822904060b1a0abc07900a202a48f0822502aa5a0a07ac7a300e20074072807902ae01441158237108a55cc07a80e9006908de11b9466805701e402886670cd203d409a85212c560b74238802b014a08ea0abc07102ae007433386550406073a0abc7a3003a0394038866905e255e4782807102ae1c641a6819501c10bc6278807100a2199c3348229217a028c07088ff2a3a02b41df828e836322d40d888ac858f02b403f83c50525045e08b801b2cc5080e05784208143122c997401d84060074038865509e208c44288845231e039402880790142028c12088ff23c21f3c015816684e71e8c1638070840700740e887a3040608c4038865509e21c64428884501ca01e405288ff23c2038413d81950f9e159483c42038f46007403880e525c201e402880a908f208c41638d910406311c139420380e2039427887190462214432a88450f9e014416390fd003a364403c80a908f24b84120802b04064994076852505e2220c44d8899101a1e0c1a082eb01a22a045fe8c55062a409a178cd9104e709cc7978ef720723f6c4768ff4858f1954157c4f10e322144422960901765ce2118c7a32899088e9248034840f39dc05a419589e20b1cb2f416b8e32187462f887701a208c2095c0452c5103c60f39072803b1e8c00e408181e658240cb401d81ca13c438c801d00f20b1c178401d80e2007438c865501020ca418f8117025604743a691f100b6073c59680e12e6a5c1a040c07100b6039403c801d039e02bc079846d1772081c07881cf01e64b8427887190caa43a405d808081e300740e780af031a4d22040d7070fe21d3203bcdb105d61e0a03ac8b510e24b9a00ec4f10e320074163965f01c10076070807102d6039418f801d005e03c41a693952d061a5c03b401d815a01c40b5831f09e20abc040805b0caa00d400e807504461d540ca933716c605f41398d14857730bc60a830519150abe27887190caa4b4c201874d0a8a0abc50f878282d705ac38c84f1057505ae03880e525c205acb41815780f2016c0ab416b80b609040178203025e05ac9b742bb858e0d041a3834900e20aec03c82f1a0e60382163c419082a1e0a15dc05b05120904017977e855f1fc4887415781e2559c0b4961102ad09860748260854f0edc61c8c25184d09ce1e782730d8e5b82139cca10d7a3252136c719005603b2118c4f10efa11a4303407580b62ee41a680812ace11c403a84ac83bf077c6938b1d1aee0e7c6bc4207aa4e55dc8f341df883a60a469341ad9c5a) (ReplayFast.packedGroup 6 0xa747a74459886210fe27d8437803a3e32218c03f09121c9421684d70f2a545c15794a11302261c49489a9123656943f087130862146c4b9443185b6401c18586ab083d108670a85351cbd107e38789730ed61da440c861f12ed105635184ac877b16340dc82f4874b11dc36d847085ff070c17f943e86ab3c3409fcf87027e3d3a1a4c2a503fa4b2c7f3414d8f6a003207dc30700b201fc056849124de43acaf397b72a3a193c2a090a502c6159c01a881f050203ea04ec09d068a0d240a6835483130eb40c442a3a34a49c4a1f84790c5e0a644e44281837a50420c7d1a706965a120c6d7bb03f232b465541899a4219ac2a683a52879057e10498490779054e0a9841502be4edc98783470312611cc31415389e601fc05691a702a607d41a38281031346642b580350a8a4b4c235415fa76e13cc03f80ad05da0d0c12f82a2805f01640178189031a00d49878cad0e7211dc87c952c805f01640af80bf005e1cf401a818f261d07de02c815f036a07da20dcd3f2421105602e871d0e365fbca1e847725a646649eb8034854711dc8cc82a2882313ec3c4800c87b31c4c5fc428188ee1a6c3139847261d054e1a5815308ee1a6c31383d884730e344158238805f00bc6568437044105e619e8c6302f250f20fbc9d701e601fc0fb805d09e632b423b90e70a8a15ac1a481e505020642202c34506864c32201c48d1f110eb62a2938284db09b4746438b892243ac32795e701563f7c1c5833702c50bde2c982f686af0c8c0e0835707590dae9e988d32b79048e24980792e2e048c87142b5835e0ad405b88db11b2467c865836a87ff1ba4ac343cf91ce5cea1b5c1af2d7e5a041b541a58af60694a5a949e842f135410b43c5857222fa1dbc4d92ade15d46be897e876343b4b5f43a9854254ba1cfd3391ce604c21a9d6ed2a85088e23895850445012e025835286e718ec9cd4361867e4052129c2532fa50aee029933f0926438cac380790cca154c28f83f3098611c213cc34b0861085e26c8eb881970b7c2728713053e0dcc80288e1057500a696c898122e2267c30585750b660d840cd852d2b7e54b414c925a804f130c31091ba801b009c0068f5e804f3e2cc4380272dd63a12013cf87042e5bac7bc8c49004e0ea4c2f80030932521413f95ab0f3618247a78f8d056e032c014839f106218bc05e85cf0dfa15cc33c82788753617c30483a91f11009e7c382172dd63de4624802730bd031eb1c80c6804f000c30483a91e7e3e2432280268753135431d8487258e53844c0897f00022584846843f018e14b4a229638873f0134ad481f32c7232d21aec27f1a0d0d4e322967b27a907c664281f085fb29344e3800b2d2d085e10b8f8a857700048584217801a0aec7f882171f0e182c3cd83b70f3655bc4c0857509aa4f2215dc2172dd60aec743831530bd0aee10b8f870f3615d421684d525fa55ba10bc00d042e3fb214ac68f026e11da10bd0252dd63aa47c3842d09c615d438682a105b24a4c0058fe2840f10b415d928e83af126489388ff214a0a520dbc1d71af906ceaee871f09e2163405595ab24ce4f0c6b5801082db15241d8400d801a3e2a07fc29f040d0396305903a801b3de4001800d01ca3de406b95870c5e03fc0b68c75004f52143cd8e851f1a009c79f416da1c615049d080ab01ae5fb4ad595870c5e438c249879b1d0a3d3c0b682b700523e3207fc00d1ef23e1c26a83152f1a561a006c45d01ca0164006849121d6193c1e2400d854206dc072800d1f0e3de410b879b09aa03fc16595bf1a9a1714bc6952c81ff3e1c7bc80e5001a06dc10b84d5297a261c4d489811236038c1d0847909e602ac3cd81c70366553442d862f2a5a0bf463780ff2b4a426c80342fd8f362e9c1ae85ce83673e1c7bc80e5001a06dc10b84d5297a261c494898101c60a1c3cd830b05aa06cc8d3839f17b906ce1508ad10b3602c4668830b062202f416583f506b6306c1ca81b30845085e143879b09aa18246ea8f891e7e5e0c24683c9056618f466883a90a0a111c05e89811b12174a0ebd0670bc24f020d9c95512065a9c0d941b7836e00340728f790f363e1c26a81d7092243acaf3862f0716553430583ff1f7a09a484e89cf12560a84185822505b63ad20ebc00d036e3de47c3828703ae617c386879b09aa553410b8dc50c7a370a10bd78315a20e0c75541d78c160ffc7de9163207106de072800d1ef23e1c178879b050e0e8423c83150c3a2e9c68283531bc5003607180e5036e5de47c38f792b5601643cd84d51baa3e247a7848d04e20adc28289811306233c0498159042e3b2c01d8091001600340eb97a51f1906de7bc83151f0e18747c2879b174e135417e40e59ef206dc0728402876f18745d340e581c20394056840501ca06dc7bc8f87079e0384c0a849300a60edc72f43cf81c2182c2cd84930f361354ab7898712fe24a44bd840105aa0a8424997b7014e02b4029830b04ca5f1430e90fb1a9a4674114828e836f3de400180e11ef21e6c15c81b7079e0394202c1412fd90b7626a860b0aea55bc6c28981000e4f220dbcf790006038407284931ef23e1c053855b036e6054249805305ba07b47c241b7af6e19e415c879b09aa182c2ba956f1b0a26044c3897f000e2354a59892912f606dcad3870b0bca5744200840505aa46dc4354403867e))))) (q (q (q (ReplayFast.packedGroup 6 0xa8407d848d04e202ac3cd96a31e9e00a46398f87066e046c0c48eca81273e1408197cf1e1a565c0cd96b3072a082c07d8271003e1e6c76582a1012626044c388fb12524ab4b32830a812703ac01d801f0e1a0a842bd848d04e203043cd810128b6141418a84af02361ccc1d385a7012605740ad814d012a23ecba5810f22b60e0418b81e3120e24b20a6c01f054209c43cd88cd124a431418582110621024e01d88e90125046e4e389cf211624ac10f92870615040e07d801f22c63cfa07dc0fb1f11023e0018cff0666023c07d801f0f361c9427d810304160534a718f8d09ae057c23c95171302261c8b8891b1352063413882a10235063626b81ad067e007c3cd818e82bf0164279807f015643ac08cd7b70446437419d4103811e13ec00f8725035a03ec2cd87b50f360a1cbc183a115a211e408c82a32c9e545c0b78981130e260c8b8890d1182233c081815f07923cfa0afc70708f218bc223872f0da21b3467e87d3102a19ec1bc411b85b64732081d78317ba3f04159803d3022334400580bd0432306c0818ece8233007c39280fb09f61ed43cd8287011e411c7e283c906120032047ccff035a3d7c0478f8501f6007c7c684032a2e26044bf898322e2233cbf08f891e9e084c26b801f0e0e15eca0e94bf000e4312047c4fb003e1c9407d87b50f360a1cbc1808f0c3a0c54682408f82be007c39280fb074211e427d87b50f365e0c143807f011e0acc66880bd1836046426b8f8c823300f400f82b300fe1e6c28291cd1302261c4c182d511f6243449488cf234e0cec188981101260e641fa835b0016108c10e8219043e255c3218a88811f3f14a8b80fb003e5e0c3cd84fb0e4a1ed41438ad11f8a023c78d89871252046414c82b72b7e06ec79b4119803e1e6c568830b05aa0cec7a4808f1e1903ee8ed8cff066603ec4ae800281f706b47af80fb05e226c400f879b0232475423c8505130e26a44c0891b22e206b419f801f041603ec4d886a30f3606c208cc0fb05e2063207dd1db0666000c08c8cff2ef203ea08cccff0666000c03f80ab09de007c3cd872500b20e1c1c58491089a5de422783ad08e618bc32792630d261644127820903b200d4382882b02360464adf829905961cc41f489cf083a24ac188830d04d20b6c7e2418d867e007c3cd818c83630d840c7d09d2d761f6c131900703fe063a0c6c18d2029063e4de9560831b08347d5401f803e000a0bcc59303b1054e135815282cb0a7468c401f803e37520a9c1fd05365e920a1c2730285028e1388338813b0b6c136401f99fe007c7c54071ad52096a017c255059a5e0c1438cd0803f01fc279833309f6007400f91db00b25ea40178c2d0cd24b4c1628153197660240b284770a3e028c0fc402f89f6007402c97a92cb201fc27980ad005e027423b919900e250c42a0930f0ad617e49db80d480e3016403f80ad006a13cca968071260605e4c24409d845a016403f84f3015a429401a818d2a5a50c404e930e831b0164bd4965909e602b498190dd21b605e60de818e805f00bc27d801d02bf05e47c6402faf520a1c27d801d0b36054c7c684fb003a5ea402c83150c3a5e0cb2c847900fe13cc05687952a2e34144c389a9031a11dc8cc803502be10141a5834704b2077401781f4831b1e54b774153af52016403f84f3015a07dc0a94165995a419434d8241047e0d0c3fc82c3065d01c622993d90069007e19984fb003a01fc27980ad067a476c02c97a902ca30b49699307269a0b140c698191a7e106c8d3833b25660e4cb718bb9287a41940388d4b08ee007c2b19536831b4b4c33484f3015a0cf403f818c82cb476c19984fb003a05940e681b1207907360bc81b1860e185c0d841798f2a11620b2c4fb003a3e3416d84f3015a0ccc19e91db02ca469c0f7807f06760e4c3ca859b2f520a1cbc1805909f600740bc82ed19aa088cadf8479039a545c42c898719b624a4187841d003e30ec4ad8cd882cb1e5426b97a92f0613cc056833d09f6007403f82d502f20bb412f8981130e267c49489a906160c3c0b293a721ba32aa0b2d5bf0336034416a859b2f52016427980ad067a175400e807f2a5a14b4c04949508ee158c3e795370fa24aec382876b10ce0fe453186090b6216dc40c8a5f07660592176c79509ae0a643a09789239905e63ca84d70b3613cc056833d02f2318c1d6857327c214b4bf484792a2e47344c08299133e56fcb00819b2591097e2cd84f3015a0cf427d801d00fe545cbe984790c125edca8e825f0ac60bb404b98372bd2102422593ab2a6e22ba199c1ad1ebd050e26b879506660eba07dc0fb00b2050a19cc03b19010abe34784f12546532c2b541ad855e0ce2000c79509ae01ac00094a080db0b7c0d68795067e135c216951700d6593cb948987000201b44d495d92942419c32086332ac2146cb814113837a4d34089424585b65aac12285e10c690cce23c97b4855f3754001843f0f2a135c157862f0666122401f94a10a5a105439d91da882b1174218433399fe10fc01f84890e4a13ec21c842d09ae1e54a8b82af294226044c387e113520ccc22c820b05b61c4c80389730cf2146cbdb8415083d11661068f4086671224a8b879509ae260401f94a108b2476c771845f2f9e10b41998bf288bf12243ca803f09ae528429a8795041a3b6a22cc45908bb) (q (ReplayFast.packedGroup 6 0x5400e80071ed2324c79c4027802a13ec00e80271e7e00ec21a8f9c8077054c7c4402789f6005400e80071ed23ce40a98f64802b3e2c27d8015016231240494015802a035c0134015818601b420880150076007c00194851f2661ec7cc403b9f0e0edc7c24015814e01b4208802701860054ad5801f000652147ac8f99054200b416c985f011e3c3430489c72d7a027200ac027014e56ac26c806d0822005401d8093297a10b4304940f138e5aec418809d2c723c342c082c6802b0a8426c80071ec63f642168c7b30be0054b5d860901c9029e01380a701af007c06b8e84814f007c0618003290a3e34053809281cb20c4786809d8b1a0272071c24d117501b627d80c301265bac00f800309de52140018e8500da3e32061c4fb01265bac4e184871f1101b600f80c30cf223fc23c806c81870c144e989db1236239c18e8262814f0cc479f409d837a173a049c0071ebd009e35d8026811f423486996db1bdd009e725800789f6001c00e8f8b09f6001c00e809d011e104401382dd1f0d023e04e8093003e000c03c8493000e478464b94852ca2159c1a68027011e1e6c7c480a71e7e471476581ab027604e48d0408f804e007c0018007290a01e424991e10ace325c0499651069a023c2b1809d09e246ec34a80530c121e6c15a8f4f1092109c06140a78f36508c2598546804f007c001800709f6024c00e80271f09023e24980532902023a04ec01f2c6a024a013c493290a014c0f680268127007c001809309f6001c070809589e246ec34a807909264784a428053015643acaf3816307e60cdc87d95b102ad024e003801f09e246ec34a9485092613ec00e805302f5023e1bb97c4801b52140134007811e003419f8093000e4052049c095012603aa04ac09501d6001e003801f18ea13ec029849300f24e84871958701f6029c2a0822f2afe038433595a92e2e02ac071839a812b13ec00f800d000e014c08080b1012a127caa49237089a18bc296833f013a0392080c01f001a0254aa4862f067e040406b90491d661e6c26c8028820313ec00f800d000e396404ec09d01c1025600f800d0129023e04780ea81cb3ec47e98eef01ca06a207dd3a121c6561cbe2865700ad03ae0068360812b009c1b0400d867e00340478795000e03ac9838c2d012903ae00f800d267e023c80881531f5503960218450811f007c99f800700a613ec24980792742438cac392e1014e150432997c101c2038c02b97c52afe5c5c13c812280af124c029808f00ae1dec0a583430d36048a02bc0792e2e11c486d84c300ad025623c95551302235448d8c651ca5003600184fb003e001c029849300f24e8487195870a82025463a866b0f6a029c070800d01c702ac277824f0502088a053c0ad09e60464b2c4095812a3e2a049c01f000e438cac384fb004e027407085410c9e213c04980ab09964e8403c849300a613bc8dd847103b24294266828124910276ac384cb274201e42498053015a13cc05397b7028207642b390a52afe1a4c26697c5249205c48f2833a812b001c00f95870c5e009c04a809d01ae038c74c82ab06363a52071c78d09ae00a204ec01f15ca071c14c8cfb1b01025600f958721c61504249807909f6498c31784cb2742014c07080ad09e6029cbdb814103b242940f58825099a60c492486091d79023eac2940918f1009eac397ed004e5f52003c003012a007c970933f000e3e4c7c781531e81001e047801f0926014c27d809d0162001c99f965901c1001e04e808f000e3e5c7cf80e504a50276047801f0926014c075933f2cb2007c07592e1267e023c00384fb042e02741368f991e923e74305826b0f3a0f4c283409d8f2a007c07584fb01c2124c93580e3000e03ec0cd95bf0e8e1d2c177809d1882359204ec2df013903ee075801f21c64cfc047852d25c210ac7ca81531e8503ae047800709f6024c71840e3af0a023e0478095800e3e2a047c01f092601e427784710ac6023c27d82bb306e0384056833c80af0d0c14b400780ae13ec07080070e4a13ec049c00d003e124caf390eb00f213ec3da83ff0da646f487d971680af007c06b80070f36015c26b974f0126412a02bc01f0926001c06b80570286001c00f849301ae015c7c9879b0286024e16e8f9880af5edc33c879b00ae39ac0c096752ab9015ebdb86790f365d44a5e89871352401ca5e897f12f6260448d879b1ce21c341c180570801001e00384d909ae3a3c00f849300f213bc238856323761c94056926b21c618843fa957f02c6154c8de8591049e045408f812503b232b485295cb04520fb4b384007803e023c27d80e1003e023c27791bb0cf2001c04981431f19024e38682a10f3638cc80389d322e26174399859f1cbd001e38682a1003e023c27791bb0cf21e6c03c94bd1302261c46a9171123626a439990071cce3614a1b80b7033e001c16a89730676169479a408f892601e427784710ac646ec05590eb2bce1fd4abf8553237a047c08a93c72b7d015e16a985a8077261c4bf89a9211a06da014c2d905fa427200fcdd523b6000c27d80e3066603ec04784f1003e00a408195ab03660a8478680931e9e3b2c01d837d00ae26044c1891b119e529c00590c480af00a4081926701f6123404780ab003e1e6c28284d51f0e5efc2b180568127538c0b640299f0a007c04781030126) (ReplayFast.packedGroup 6 0x9ac8c541b18f5213ac347849508de1df4a6592d6835b375c64d8f9082d713ac34783eb01dd04eea4280de80af0a6402b411d815e16340ec40778346073a01ac01d09d61c6405581d9024208b4c23980b00aa01dcc1c887107b650f417995e7006a0444a6340778e3200742758121045a0474c0580ab03b2123cc018c970a8a1664438884502760bac0b58077115900d63be878107aa21c412e825907b600d20d4c719003a13ac090902910fa60da0d1c1210e320ff41f2874c83070074090871927ca435434a88592b861d341ef82c3030655dc974867282d3013c00e81210e324f9486a8497233204dc0b490f90d2a0c9c191885917621d320cfc5210311064e38c801d09d602ac0ec81210b8202f4a334187803a13ac30c818701d6037a0c3c01d2a72186443b819310b2214438c812101be21dc30c84eb183e60e40c387cd116620341a291652361064e00e84eb0e3204843be874d116222ac36b83710879063e6ca849d08664f920c6c01d092e5be20c4d5370552154a02bc62f07f9007e00f8056830f13ac1a88db30f5621dc30c97d70c02180c29298692519040e27583bc81cf040c0da80e714f906160e08055017e0374b5980f303aa343c10d837b078e074c38f812f304e0824266806103030b649fe915682ff138c2c0987d27ed05a602781692d0e4ce4b15417ba3ee440404e41798c2a0c920b9c4eb0a1e31bcaf34171892a363c0b6c4eb092a31fa0b2cca9109d025604a94852fd9042608488ac82c71c8438f943d08a5057e1e58999099225c41e7860282bb13d417b415b89d21854119849721aa1db428a4157a90a065208fc4a1243d044e0c381131dc6037407384e902ad039e07981b500aa047c1cf95192bae039a075c4a128c9007e02993e501d6007a0abcee305ed05562748178813f14b48fb409780b244c40558a4709ce123c961809f2b0a15140aa80970ad5039e0da80f30326039cacc415189ca0b947f782ad1b39053eb04983e803f123c961801f089d0216057808507ad05362788294823f06d408f40c789c6031a0a5c4e507b1050e0d1817e8203123c08041139dc6044a0a0c0dd003904fe1da801c823304641d5413b82324fe209cc1191b5104962ca953a8247590400e41218f4a007208fc0af0241041627b8104810b0514042411d8cca153493f411b829e4dd208cc4eb003904563c98707056e4962087c03f091645ea081c14909d20ef2080c4e708e65ffc00b92c281cb186c43040e185be43849d297f6813b185447b403b9f0a00ec04e9737000d02767148e85000e037404e8dd51eda4a3c47188cf12de03847c381031ebe11fc855846301ca040479f8f8b1d961ebc32e82ff301d040e9aa91811f1631f479f41019f0e4a3c471896f09ca3504a518f3f2b56460409f8f5f1e1a03940de934d1f1503862c384e90c2a51947c58c7d01c23cfc23f91811ebd027600380dd09ca11e424d850f0a22142c6ea8f6d1ebe00fc9478c811a82238c1328f3f12de56aca5195450cf202747c380e51f160b1432e943f02e608f204ec58701c23e2c162809c81f73db423f8f5e81d7126ca94815121aa1854369982c81cb4a3c47289a9040e177c83340e18f1e1c1c16f806f21c21584471886712de54442fe40018002184206bc0012055030e0008fec814f000481640a380023cf2036c0011d5100ee7c280071c5201b406e8f890eae023c7b6803b012737542458f5e811f12146ea406d9f1201b40358e29011e50fcc02829901263a046e0803f24ae3a3416281531cf9024e14c82df193a373c8f48ddd058a054c6e5408f8eae00ec7428dd504e2028c640803f1d8d00ee27380ab148e016404f848f25861fd4ac2854102aa15ac30a803b305e23f431195ab0cd64ecc4398847037a56848b28db3101a22ba036cf8900d638a4036943f1d0a0a648598c9d1ba101b60358e85216637440518ec880d703747144057a1aa478c87195872afe188402b97c4807713bc2c381d8804f291c04f80592586007ec048362802b000472d40079ef2000627d80010075000e32e8334800300040018143003e58d4000ce85002a13ec00e8f8d003e009c02880c1002a13ec003800300f203849a682c50002197413f835d047a04741b4947302e254fcafb814b074900060498015004e0b1400f859b1f12121c000806b0a5a53fc0048357030e09247a74007818213ec07080071f0a005401380c109f60384162806d011e027632e8da4811f0054013934d037a3c340cd84d91f123e1c0c292c680db005401380c109f603841628027002a215ca1583970a5a3e242438000800f005401382c5269a02ac27d801f0006030400e80071ec20b7c57281c3037a3d2c7638f0d21123d8c277833d05de5cb41c88164809b5e44657403b886e0052013c02700763cfc27d8015003a30047c6403b804e136427d8015003a001c7b483d91e71009e00a84fb003a3e343ca806d09b213ec00a801d004e0c5479f85071302246cad28f8c804f007c03680031c52009c27d8015003a00ec7c38f3f03ae13047c6842d09b200543238299048900ee00a8e29003e0134bf2806d0006009c24c807909b213ec00e80071ed23ce47b18f4b1f4200ec33c802d0c6a11d478681d3233206f487f406d802a13ec00e801f000601e42778027093211cc7c68f3f0cf21364649403b89f6))) (q (ReplayFast.packedGroup 6 0x24c70d406b80d60072028c18302d1008600c801d005a1a3c010955902723e2a010c02d003a125495180ef00420abc29293491f15007600e80d6803300b40608019016204ec1064019800e014400c8084809b5e0c701826b1bc1006600c804d00ab026c6ea404d805a1254beb80c1005a1ea40b58721099203bc0418061092a1c940088171055e05b40f982e30336070c0e080bd0a2e1f1c43280ab0eae030416c82a1030201340628cb1196e096c17588e1102e1f7465c83f1123621ac9de8a130402274200cc01100aa1c9401680c1013e02fc07380191ba902fe008818502b9027e0da8495300205c495185f12875021602883dc805b00b47b692851ebd00b6042809f005a001c0088e2901560cdc7c58f6d1e1a1c640908ee3194e3d3c0248f3f259a0b641be829d03fa6132042c09f005a001c00880c104ee0214732409f81820044003802d1c5202140bc8f6d1f0a3c3426f806f0631021602a80ab09d606d40798593031605540ae80dd017e065c38f83c7025e609c1048084805b001c714809f002203047c58f8702263b8c786802d1e9d027e7b6806f1c52027c00880c71fc63e12063c06f09be40dc9fd909306f615cc2bd938b1e59027e00880c10292027c7f48ff31e4200b404c8fc92b563e9204fc011287e0a640608149085a027c807817f1e51027e060801102920b8ca1f800701ba1d5c9e788e112c201bc14c809f2e4e3cb486381cd1f7e0b047ec409fa79e238c4b788cf11c2246c03784df085a05fc84993bd046a37242be800508fe5514a66812527e90126ab9980e803303040438149035a5acc00c83c3037500667cd835f1e8d00467af8ecb0022031c00c80eb04ee06740588087003a13ac090871902de027c2a881cb01d207642b980491f0903a60748a671442041c52b40eb802200640638063003a13ac38c80eb1c5202ac0ec857302b63db40d894ff24d23e220adc01d09d604840d38f8481d71c640eb8e28818f3b2c008815b018e3e1c0758f84818f00640ad8063002200742758719023a0674a4e88d3211a422c06082e3018e4dac796415b8032004400e84eb02421c640ad8e29015607642b994ff1f0a41a40d98f8882b7004400e84eb0e320474090815b08260d5200cc0191d9503ae2ba80498a6a4bc407594b680330044090801d0e32012413b8019033a027ca7f8f851e1a06948a880eb8c1211e4091409f816260bc23c8d3d22a2072404f401980320042061c0dd1ba90126008801d024201240618dd500d653fc7c38f851eda15d4bf88c1e8187030c008801d09d61c6408e8f871e1a0a7c50340c3802200742758719023a04840618dbf1c023724209802d1bd1030e06180108093004402480191baa00742758f871f0a15d41fd98571f12182407540c380d60072024c06f09be012400e84eb0e32030408e82e30032067484740199c5205046ea40119ebe3e2c765801101360062008c0c30f52004427a85d50032057c0e38f6d092a5f5a0e3c03f08fe4b6c4af8969211a0754468857b038d057e061801900221ea40af8f6d092a07b6c178f8482bf11fc0af41c7a79e42549ac8559299906ee64d8f94802300447c341ad835a3e3a008c01900220f0c7c241b383623db40d3c47f03aa0d62008c019002202c40ad40118032004404dcc9b1f11004600c80c30136056c7c387a909d610b4031808701823db434780ef092a05b40dd8083055e56ac1ea80110e0a4fdc786415b810e0f7204dc0191c523e1c94b847f09be00fc03187571e7e56ac7a782d92f2e42bc849809b11c2238c1bf857d12c225bc2218c11024b1904b5040c3803203045ff40199baa04947fb8019024a030c95e8fe8818707e4061412580a200649428f6c80a301ac003404b824a1f3a00cc0191be200647028051009600640ad8dc71bc20af46ff415b803237c400c8e05009600640fb80511bc219140dd81b31c05006602880191fee52147fa8fa504d61e640d3401980a2012c00c94851f865ba40d99044803352140288f45009607dc0ba801929fe0f1200cd4851e8a00640ad81fe809701440fb82111be201440fb82111c0a01440fb82111b8e01440fb8211038e37846ff85350095071e0248de10c8a07b40ddc7a903761254c1781c683db07b4701421181ba392c06e8e6501ba084406e8e1484230124a428f451cc638e40f6c26b00b101460f6805103f702c41ee405183ee07b410893e5290a3fd47738ff70f320104aa188db233e24a448f82130ace0ae424b807900a24ef484e83e103f618bc13280a928060902109c3b91fe508467c581ed290a0836b8888db233e59a20ffd71111b6467c6cf90cf09c640fa0fbc1ed03eb02c4bce41ed800e37540fa81f903ee521406e859b1cc6385421081ec83f3037472541f781ba39920fac49701ba5be472f41ed8c7601242228967233e433a0f5c1fd2779078e93d82d103b1075e055823282ff1c3416c817e83ab137c217893f0e0a4c7a0e6c37d030104063478100838f0abc3e392a48377125464b868f0f524d3c85186f880b30acc0fe8fb726a64ef201ac71909d602ac98780590242123c52392c31fd60f4401a819e82bf1eac0af41a180c609c416c879903420c2c4928923124e246c84688cf1cee02420dbc29f25ed057e27588770c32057a029c49d2f8e014c8988d9505761514beb818e8367) (q (ReplayFast.packedGroup 6 0x3cda037c0d100de3752068c0db001901be056806f04ea032e7c494d31f15031e14f80a11f11030e04382cd02ea0a1cbc18167199d01be056960311b6244414f861504ea1ea408f9801243e01bc6ea847929a24cbc296862f018603167c5965b1e7d030e8fb83e507c608f41328a8d1ed9030654695132a5502b6056800c817f0ae455940bd8072136c6088a8d252a14c4b5040158072005205bc7cd0f8a155204dc707013501ae035946480b3611c02c91ca815f1f0ca4140ab85ce254419580d103de0b3c3719633020902a638e80a7815a13b40ec40a3853e38a204fc00701b6027c23c9538813f027c6ea80a3234e0b54714829f259e3e32051c1d31e1a028c1238e28814709c41588e28813f0364003405184de568c028409b85725cac8da4099807e11fcb0c84672142490c22084430496608204bc36d1a96077a04ac48b2de1024ea4e92312499023e03697a707f9017e02f8453015a048438c874d07fa0a4c2cb8055287a03ccb7197a680bf048438c874d07fa015402f97a6810b2b6c0064083827a0a647f396f511ae13244b1838f0e9901e6276859303d20f02037c5870c2a60b423c96f480af02b41a681dd20f209443bf88772d95012623e827125ee015c024406da9b60a4a035c00700c713b4006401f89ee13a400f4055800e013606c800c800b122c002404980d20eea021c63b21a21e641d8403d815a0c0a005c2a1001500ee61a8c090f4e0a1a006c00d1d09009eb7d93850285007e006806c803b07a48aa40198572007a008c7b310161c0a006c0270022030401d800d004e0044060803b008601347c5801d00d602ac01e8dd51f1a424400c84eb024205cc91440439f1601ac0a080431f1900760138011018200ec00e403d9e7e00f47c58049009b009c7c24049a69a009c00880c1032600ec7c64043804e0044060803a807b004473280270022030401d8e5f1cce006438c81210cd24b9201ac7cb0b2200d4bfa85fc806b164441281d880531f343918ca6804f001c035859b0182009c0148f8b1f12602c3d780191ebe3e3421684e5006a3cfc162865d301e0bbc06e870505be375494788e1283a3c3408997cf29fe15447a7829d1a3500d60138f8900d6001c0148f8b301600647c684e51ebe10b401a8f0d0af65aaa01ac0271f1201ac00380291f16602c00c8f8d01ba37540318f5f09ca10b40608113081e3b2a014c0351ebe1c94021800700d600a479f80dd1baa4a3c10388e10af645c478697e1051900a63928043000e00a4035403580d6009c7c480070936475479f8725008600a663e80c2804f009c392802901c2010a014c029004e1a8c03580071ebe037402a4029804e1c94035800700863db4272878b0052291a013c027008600f4013806b000e166c06080491f1a00d47b64049804e012201ec02700f2012403786a300d6001c7c684eb02421c6409f81411e7e3754047804d007a31a203cc043004f009c7c580791ebe11f485940798cfa1394003879300f2023c8594079af8e324c79f40278eae1a8c03580070b363e2c03c8f6d012e009a03cc06b000e3d7c08780c280d7004471440298c5e00a2029c47f0885014683d911502c1007e05b90852975004600881fa80030ae441c80150b6a14bc21d85330e6a1c2c38493b100010046028801f087200447c64051af5e007e065801d003e032c02880431d9654a499f8d95093a478c2a28f8d00d6014c0d4406b89d6048438c95290ca65f1c99f818f274e0166438983880a300647fc40439f1600360068f8c8043130426482f4803f02c41ee804303ea03f49f284970042007c00c9485032a438c15d81230a3e18540c740218042007c0068f8a804300840fa8043092e4c1c024c0191f190106057814e80431d5c00fc01f1e7e052c7c6401f803e3e247c681f52302008200fc04303ea007c7c68f3f02a23e2c6518021af5e3d7a00fc6a3008607d407e820b009200846ea8195003e0aea010c0411f1a3d7c27282e526364d4c010404997ae3e32021cf6d00821032016c7090e165152010c2a512321b2469d86b72b1d0076053800d003900560d789a480170b6c3c7919f1252247c84f830b214e18bc6c9400584e2002c00297a480170b6c3c9827106165e94493800b22f9004e14f803909c215d498c9553002622e2006c00d0162030406f800d002a02c43928255004200640ab95290c5e00b40218352805b4af47d540218146518484b81ea802b00540fd800c802b003400c8015230254a43178f890f3242744e389cf211a434c46e80fe802b07d4006c021002a003400c80dd1baa3cfc01e826921220c4c02c400d804238e4392801901820264729800d01bd0056010872500320054051870d01560be404a82fb08b500860038e290032460402f872501ba3e246ea81a10f3209c494f822480333d7c008c011004202c4060809304ee061a008c02103f600840588019003a00b400880c1009e125ca4293e521aa1a54049804900a201ac0f982e32b9a073c521956701e901ae09087192332325c03c9485015e4d242ca96090ad6416c428834501521d340ed82848093024c0c6802c8043006400e8021010601ac04280ab066e024c38c8121194e37547c480490916424479f409380323e2a042c06b07b9020e0108019003a0044060806b1c523e2c08982e31baa3e1c7c4803f09c6) (ReplayFast.packedGroup 6 0xd2074c031007603a401d97d111ae233c030812b30223e9a086c0070f56008401b806d177a038401a40a9859e08c40678595000e02a4ab982c882171324b18410786a20dbcc1e410588f2122c90f8f88810f021c144404f809e375201dc03b1ba9026697a809881371e3c04d40978682025a016c707005902ee018814c80b3006c0bd403580b202ea00fc01f0069037e06f80068207040c003410180c6483a07fc05f220503de02c8780815f02bca198554815b122c7c4407d80c6007202bc49500f9003602b800c814f029c006409f813e003201ec03d0019007600e800c806b02b401a4027804e0032078c0ad03c503be078800c81db02b4169402b80560032075c0ad01d9039e056811081a7034c00640d9815a0b5a06ac0ad04a103460568144819f0a4c00640cd815a0a3a05ad141001902aebdb800c811f02b4b71408daa3a0032044d1c9001901fe8d3800c80fb55f4006407b815a093a03ac9ef001901ce0f3800c80e30354006406d819e003202fc07d0019017603d800c80b313e4006404785d2003201dc073001900de066800c806301fc006401b801a03446ea80ab003600c47c491810c5e3cfc134918a806306dc01b80311f1100de006801b0c5e196c7b68f8b12ba03ba018c2710162006c31780a31eda00c47c5866923163cfa018c00d091e547401c801b0c5e1e6405a88db21b2467c16a951f234e1c142fc80a680370034a948dd5003603640188f891c523e345ab8f6d091e482c0a98f3e8063003406c801b2a523754276849b245e483c009cf851c523e340098f86805f34247c4401b805e013404780ad001a13b4036824f0f561c644f7829307fa0a6442c820f006e006c90a848f08f20134c0380ff2a52375468f819f00b207c41ed805f00c203348ff819104ca066c0188e28806f003400d9215091e0134c03817d005e01b4428888321ca046404797cd2f4500bea948dd50036601c0269215091e3e2c7148f8922d63db200dc00d01b2042c006803b2a52006c2e285bb1a3e112c149849b0a1a00ba00dc00d2a5205bc01d819b01fe07440e587ab072a068c02e86a309364604633810108960b3400d8017006e386407880470e061bf400888a7113230ec34895ef2215011e296816f1baa09940f0807104aa0b3471497d111ae233c03a8f6d008e428203ac8eb119e2f845f4808d021a2ada023c0891eda10bc76580471e7d0176a94805d00ea0a1a02ec03b03a2068c3d5952900ba05f407383cd047a00be7c48dd51f161e6401740e783a2229c0be889907ce0b3403ac50f241501763d58105020e1124089403b820a045c01d805d02c500ee00681170e32186c3d580ff2a523754276816f0236126c8c08c67059a095400d801700761c0c07b88a7187622641f78e208077078401d807181d60dd44468075050500ee00693eb04ca1c6412a82cd0d46132437c87750d22035414180e706da08841ca816f00e23e2c01d92511c523b2c0d58f84807700ec6ab8d251aa234dc32182028237045c38c87ab0a1e54a40b7861b1baa482c1668255050e03dc710961d19de229c61d889907dd045e006861b0f56029c290850f089e01740c495370aa61fe43f58f8b089e017490587ab2a52045c37c8703059a0954348828306da0fbc71094de822f0a1c089ccef1f11023e047800c821f342c7c440ff8c3203fa085c05d020f143c22741058a1e112a07fd529300e5f5c2478dd5009a3e2471480a325ee3db207bcc091856022c5ed40f580023e12077c0bf1f1903ae12b86e1232903a67b3847f1ee9039e1a288b681c3003427c88710e421e0a06dc00d03ca03da00acf871c5215d400a40a9801a165c05440c7835e00e486640b9808a53fcbd5844080f3003403c800680e32f9c5ef830117c900a6006852d00e200a4a7f957b13ae5a8c0cd800d003201e47c640718a5a01c430a94451c5101c600694ff24da38a2014c00d015a02c406d8dd5007e164c0f484f70c2a4e1c8fb95a1023a50a4418819b037e1c1405c91af11ae1e244b1982f21a2046c03f8495234e01c40704001801a3c3427b85d50072091c2bd80b911b6235c46c919f12c6432c7c590d11f1200a423c847f00023db47a7807f08e611c430c87b30d261a342b1856710f610948d640298072091c05c88d712c63e2c86888cf11b6467c00780b125b64cbc09590c71d9618bc2968f3f00523db4546952b01830304132815906460b3c97d8117045500a60068f8900fe12540778f8d29761e3c2d386190f66362a007c5d50b3600a4007800d007e00f43828f0d1f1a0b6cb7d8349259e3d3c79f8f8910c61ebc085402980de031c01440e19f3a00647174029809a00a47a780df838a0372014c00d005200f405784390aaa4e1c8fb885b039100a605687cb0051037642d809c818f3c3403780c701af003406d8dd4818f003401f80d91f1a09f4714406f801a3e147c3800f00de02ae06c8e2880df02b400682750515003e056800d04ea5bac056800d01623c3413a84f9087208cc38280d11baa01bc14f9603059e236c46988d7123e422c46780ab018e030c31780d727d23d54007967281af00340228fdd1f36009c245930a815702b413a8f8b015a0034058806f053e3c3430a921f08f2534429691f7039203446ea932f0c5e1ea4b0188d32116236c48f827527da254405581d30286)))) (q (q (ReplayFast.packedGroup 6 0x104003804d1c5200d4012842d1fce236c46989111f0e032c7c5870d018a40ccb6c832300b63db405d8f8c8033001c02680192b9238a200cc00700c6011c01a802501e2309c002801b1e1a287422b80370ba620c400c91c7008220c400c97d111ae258c86880070b365be423c802c808f0104003802500c603c46138005003614b4023803708ae012e08294d0808f14b4003804d1c5200940258041006a0094be888d3000e018c0788c27149e006c0238dab00321e3c3838831186a027428985cf0ae624fc2708f628097001c02094d1009311e424581011f11011e7938fce805f00bc0184045828e60f201ac0350f62001a020c0d7000d00ee0688604806b00d401bc61b000d00d642b80070036013404284791c52020c7af403181623e1c00080d6805f580c469861b005d00b67c48f8501ae02c4000960311ae258c46788d3053e040424a80352c2a099c7c3896b142218cca6887e1085a00c426d94a32a8a24fc28c802c806b040424a8f6c806353443f0857f0afa25e44c687e11eda02f429e402f808a10b404d84e1273d00a63cc87930f1200747c58f8d1f0a38a40518719019e53a406b80751d964ccca688049265e3cfc2968f6d0c5e016c04680ab192e0ff41c280cd0a4a416c113834e803b1e643c986a30036018c0268e291f163e347c280a30e32033ca7480d700023b2c999960329a25d749978f3f11ae14b432a862f119e08c4926807b10a205641ed80410455003e13890d923860b540308070801348140534005809a38a2000c6191c520a7c0008009015a5344296859300fa02e42e58857000900263d98009001e11e40f6400f853e1ecc007800529a1003e0318085003a11e4b7980b880131ecc031859b010a007423c80b8800b00a47c54001853e003c0048511005e0014000960311ae233c09080311f1248247b64031813e3e22002c29f0baa01bc0028f92805f01ac14f800f01e9002614f800f1e1a580c46b8963119e234c4b5908b0baa021423c94d10012125405c8f852b9a3db407e80010af601a4a9590a10e4a00c2004c479053e003c017803500125e0c5468f6f1e763dcc1238094806b0a7ca688035036e03e201acf6f0a6a3b22004d60311ae233c004803526be48247ba4035853e4cbc31794d10a5a580c46b88cf1ee654ac06090a0801303f414f94d11e1a580c46b8963119e234c4b5908b0baa1c940048bf51f1e3dcc2bd80692a564284018c0510131002614f932f0c5e53442968f0d2c06235c46788d3211600fc1389209249a02447b781590012091c1fb92c506fa3d32017c29f08f24cbc31794d10a5a003c05c8f852b9a3e240008093012a027c03b81591e7e1c640998655065203aa002c0051f1d00ae02a8e28804b0154051401f807a185400d801f0e46216c06f80b7270d008602b8f88801b040c003801b01e61eac05494f71c523f741d48021001a331c0ba8057005657d4017807300ea13240128198805f10a41c681de8057001c00d8175198e18bc1a18341101661241c6802b009e3fdc13d901280570d0c1a28fdd012e001c00d81750c5e3d5c07983d701d214b401581df0fee5bf423c93571fed00ae1a091eb2269003601080a929ee001c0818e2907523f7400d80f300b600341a0831f005644741c687c30f9243a4336813501ae041c922402b863e0d041a1834500b618bc7ab8fdd000e006c04b81df047647aca93852d1caa3d9a006c0f3004a003421481df04c2017402f834c801b001c3d5800d00e9009600387ab223a00c41a3802b008e101c084877e8043001c3d580a929ee3f740128021223a00bc0188347008e03bc20380d70efe48fc45686e1010d00c60898006805f001c1a08112804303cc017805b29ee00841a28343063e025c268402180b6001c3d580f3001a01d401884290652077a006c05b000e1eac081806301e61324010819901b6012c05a8089001a039c07f4031ae0e02d404480e701ed00be02d871f23ae0814b60808f048608fc073803b063e021a012c0a929ee001c3d581031c523d5c1d48fdd02ee00bc3e287c90e3e00d40128c3918620a9c3ed832d06ca046a012c007005e040c00d9845000e1eac01787c9015253dc0818e290e3e00d403a83a91fba03cc08b8025006247ac214836500da013c09a40318f8a077caed832d266a049c1a183d70c52105c08740258e3e53dc1d480070036009401d862d0d16030a017c0a929ee001c3d581031c520ea47ee8111022e00bc02e805f00760434018804b00da077c01b80f327025c1a036c1190851012e039810b00e900c602f8025002e00c43d58079223a01b40238389080e1dfc456869d019a2024025406d8f560e3403680e0805f001c0818111022e53dc7ab80ef022603bca7b8fdd000e1eac0798177010210a40ef95db065a22d43e8811b024e0f5c10490a50a1e0354380802e823730e46148237184d020607794f71fba0d0c10483d7009e04640ef81270642020208cc343068a53dc7ee809701fa47ac1b283710232047c1d18beb1ab6334c08d8d54823f2f8c6658d2d1a62046e10a968c82335b0c6644117a9ee3d5c7ee801b1a8e03a407781131a560e741d18d352402348a089c06304710446a7b8103000e3d5c7ee801b0a5a03a408880ef08524c8c9e881de8223001c3d5810300360d0c10483d7025204b401082a721d2) (q (ReplayFast.packedGroup 5 0x38cb64400d8012035c14f8fe711ae258c46788db118200e405880051f12434424582712582028497b924d29a20244317863106b60194033800d1f223d041c28f92801b0024138848b00020324840912511de26ec34480290d9d00160038041000a0094016400580363d7c0048041007e001430480631e9e18640268e292c060a7c46d88d3123e422c00f81af1f0e00542ba80c7250214fc4188ecb0a5a00340e78f0d002e009a002c041003600147af8025809a0076000800f8012004a002c041000a0094042804d005a38a414f8479265e18bc1188845019e1c940048e292c06235c4678479053e534499787e10002006c03180a51f0e0f6c0118f892666493400e8f3f02b2003c02d9799073d008eb0188d7119e234c4b587570d46015c7b690ab00464b8a012c02d1e9e0134714801f053e473c46d919f004a00bcbf08f8c805f00940268e291e9e007c000842d00360a447cf92d51f2d00960268e29053e3d3c00f81af004a02b47c583731f1100963ab804d1c520a7c8e788d712c63d3c00f800111b2432c469896b00360a4402b8f871eda45a4971805309b630447c581af10720b8489440058012006c7a787890f621eac3d980051f223d847c981151f1d00167a78025000a3e2a012d8af00363d9c7b497e1139e23748e7802a800b00fc0218f9d057e0012011c4db2d6a3042010cd8317de022c674401f80123e1200cc2b900650026003801b1ebe00ac00f8041007e00240cd8007016202cc0008018803f010401f842d0012066c0038035037a06e4714829f0166234c46b896b12c6007c01894d1265e1f847c5802f00423db476584db017a15fc1b540218082001c00481bd1c520a7c00f8063023a1c149f4802f00423e3200fc0070092010200bc023002e0174b7b983d02610026003802d000e018c004811d0b1a00d4012801b008200ac00f80370b9a14b402580ae803f002400380e501a50026003804d00363d7c004801f1c5100260048007003600d401e85870c2a47dc02c92af015d007e0128fe70033234c2168007008200d478680cb1f163e1c38690332db2002e7b680571f190026003804d1c52001c026803500320b3402d82cf064600940238fe711b6234c004800b1f12125406e81370119002e7f388d7119e0104926848b02b2534429694d4801310b4003804d006a0064166805b059e0c8c020800b0012032a005c007006a007c00590491e625a24820400b80163ccc80a8367208500268eb805b19520c8c003806302ca013c00480d929aa5c54328803b048100262a585b90011013e03180ed0ba5011e003802d80363d7a00cc0191e1a037c003801b1ebe) (ReplayFast.packedGroup 3 0xc42006c7b3000d002e24a80068013001c00480471f16002c058829f001a09c47c48f6d0002015c009400d9eda001c00480b1001a3e2424a80572a72004a006c003000e0024b0188db12520c44058848b000200a2005c00508aa06dc7af8005000e002414f80fb0162000499794d11f0e3e243f080230025001600d80068007001c015801b1ebe002406b8005001a3e1405880010016003c02b8f8b1eda000c97a8f3e801702c40008015053e3e1c3868fe711a645a400540158eae02c400e400d81ae00347c4829f1fce235c46788db118200e40028395091609c4967924d0f26534404883f506b60194211895713ea))) (q (ReplayFast.packedGroup 2 0x3e32004c02b000e00647c44003800e1c1c3c7800b01561a4c046800d246a02fc5f888db0c5e20c4494800f0026099416a801100fe0114af884190816000c4584007801200aa001c0070006008200cc00300310006000800680230044003401780ae001a002c0051fd100560028ff28027000c186400f8006) (q (ReplayFast.packedGroup 1 0x38a491a88d3003e00040048005077e0052004c003000e48d4469801f085a3e1c7b684db0aea4f4a000c001008d000e0038009002e015471482b90006) (ReplayFast.packedGroup 0 0x104001800700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39756 : (runProg 6 (evenMask 217) (s39756,get4 s39756 0) p39756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3074 u59 59) u64 64),(R (R Z7769 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3868,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1570 27),Z5069,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2431,(R (R Z6864 u44 44) u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u65 Z129 65),(R Z3263 u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z4182,Z1035,Z1035⟩,⟨Z1824,Z5162,Z1824,Z1824⟩,⟨(R Z2615 u59 59),(R (R Z7072 u16 16) u80 80),(R Z2615 u59 59),(R Z2615 u59 59)⟩⟩,⟨⟨Z469,Z3449,Z469,Z469⟩,⟨(R u24 Z1210 24),Z4358,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2032 u38 38),Z5388,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2698,Z7281,Z2698,Z2698⟩⟩,⟨⟨(R Z640 u5 5),Z3690,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1461 21),Z4588,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2291 37),Z5703,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2855,(R (R Z7465 u16 16) u80 80),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z3137 121),Z7792,(R u65 Z24 65)⟩,⟨Z909,Z4050,Z909,Z909⟩,⟨(R u24 Z1617 24),Z5087,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u121 Z2516 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z184 72),(R u128 Z3306 128),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4228,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z1863,Z5187,Z1863,Z1863⟩,⟨(R Z2646 u123 123),Z7132,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z499,Z3525,Z499,Z499⟩,⟨Z1349,Z4412,Z1349,Z1349⟩,⟨(R u121 Z2096 121),Z5432,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2740 101),(R (R Z7355 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z678,Z3746,Z678,Z678⟩,⟨Z1506,Z4650,Z1506,Z1506⟩,⟨Z2333,Z5805,Z2333,Z2333⟩,⟨Z2886,Z7512,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3182 u64 64),(R (R Z7824 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z933,Z4116,Z933,Z933⟩,⟨(R Z1734 u38 38),Z5106,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2558,Z6983,Z2558,Z2558⟩⟩,⟨⟨Z300,Z3326,Z300,Z300⟩,⟨Z1138,Z4276,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z5283,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2662,Z7182,Z2662,Z2662⟩⟩,⟨⟨(R u27 Z529 27),Z3578,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1379 91),Z4468,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,Z5475,Z2148,Z2148⟩,⟨Z2786,(R (R Z7405 u16 16) u80 80),Z2786,Z2786⟩⟩,⟨⟨Z714,Z3789,Z714,Z714⟩,⟨Z1527,Z4690,Z1527,Z1527⟩,⟨Z2365,(R (R Z6733 u16 16) u80 80),Z2365,Z2365⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7548 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3203,Z88,Z88⟩,⟨(R u91 Z982 91),Z4148,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1786,Z5133,Z1786,Z1786⟩,⟨Z2582,(R (R Z7017 u44 44) u108 108),Z2582,Z2582⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3384,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u21 Z1160 21),Z4322,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1972 37),Z5354,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2682,(R (R Z7241 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3633,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),Z4528,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5555,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2823,(R (R Z7447 u16 16) u80 80),Z2823,Z2823⟩⟩,⟨⟨(R Z748 u16 16),Z3829,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1544,Z4953,Z1544,Z1544⟩,⟨Z2398,(R (R Z6799 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u57 Z2954 57),Z7721,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3089 128),Z7773,(R u1 Z9 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z3876,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1584 91),Z5073,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2435,Z6879,Z2435,Z2435⟩⟩,⟨⟨Z150,(R u128 Z3294 128),Z150,Z150⟩,⟨(R Z1040 u88 88),Z4194,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1831,Z5172,Z1831,Z1831⟩,⟨(R Z2620 u59 59),(R (R Z7077 u16 16) u80 80),(R Z2620 u59 59),(R Z2620 u59 59)⟩⟩,⟨⟨Z478,Z3463,Z478,Z478⟩,⟨(R u24 Z1219 24),Z4366,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5403,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z7297 u16 16) u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z645,Z3696,Z645,Z645⟩,⟨Z1489,Z4604,Z1489,Z1489⟩,⟨(R u101 Z2307 101),Z5759,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2859,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3144 121),(R (R Z7799 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z916,Z4064,Z916,Z916⟩,⟨(R (R Z1653 u80 80) u88 88),Z5091,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2529 121),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z191,(R u128 Z3310 128),Z191,Z191⟩,⟨(R u21 Z1103 21),Z4240,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1868 u108 108),Z5191,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2650,(R (R Z7145 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,⟨Z1353,Z4428,Z1353,Z1353⟩,⟨(R u121 Z2109 121),Z5443,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2766,(R (R Z7363 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z688,Z3756,Z688,Z688⟩,⟨Z1510,Z4660,Z1510,Z1510⟩,⟨Z2342,Z5813,Z2342,Z2342⟩,⟨Z2891,Z7531,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3188 128),(R (R Z7830 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u27 Z941 27),Z4127,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1753,Z5110,Z1753,Z1753⟩,⟨Z2563,Z6990,Z2563,Z2563⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3341,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4290,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z5314,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2666,(R (R Z7193 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z546 91),Z3593,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z4484,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2161,Z5480,Z2161,Z2161⟩,⟨Z2794,(R (R Z7409 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R Z718 u80 80),Z3811,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1532,Z4704,Z1532,Z1532⟩,⟨Z2374,(R (R Z6772 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u121 Z2939 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3232 u59 59) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1001 24),Z4156,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1799,Z5137,Z1799,Z1799⟩,⟨Z2586,Z7024,Z2586,Z2586⟩⟩,⟨⟨(R u1 Z408 1),Z3413,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1194,Z4332,Z1194,Z1194⟩,⟨(R u101 Z1986 101),Z5369,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2686,Z7253,Z2686,Z2686⟩⟩,⟨⟨Z593,Z3641,Z593,Z593⟩,⟨(R u91 Z1423 91),Z4540,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5579,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2829,(R (R Z7451 u16 16) u80 80),Z2829,Z2829⟩⟩,⟨⟨Z765,Z3839,Z765,Z765⟩,⟨Z1549,Z4963,Z1549,Z1549⟩,⟨Z2405,(R (R Z6832 u44 44) u108 108),Z2405,Z2405⟩,⟨(R u121 Z2974 121),(R (R Z7734 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3106 57),(R (R Z7778 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z894,Z3881,Z894,Z894⟩,⟨(R u91 Z1591 91),Z5078,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6902 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),(R u128 Z3298 128),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4204,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1847,Z5178,Z1847,Z1847⟩,⟨Z2627,Z7084,Z2627,Z2627⟩⟩,⟨⟨Z485,Z3495,Z485,Z485⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4384,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u72 Z2056 72),Z5409,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u37 Z2714 37),(R (R Z7303 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z665,Z3718,Z665,Z665⟩,⟨(R (R Z1498 u85 85) u89 89),Z4616,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),Z5775,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2865,(R (R Z7476 u16 16) u80 80),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3158,Z7812,(R u65 Z32 65)⟩,⟨Z924,Z4080,Z924,Z924⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5096,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2544,(R (R Z6943 u16 16) u80 80),Z2544,Z2544⟩⟩,⟨⟨Z247,(R u128 Z3314 128),Z247,Z247⟩,⟨(R u24 Z1107 24),Z4252,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1879 37),Z5213,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2654,(R (R Z7155 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨Z507,Z3566,Z507,Z507⟩,⟨(R Z1357 u89 89),Z4440,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2126,Z5451,Z2126,Z2126⟩,⟨(R Z2776 u38 38),(R (R Z7380 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z694 u16 16),Z3763,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1514,Z4674,Z1514,Z1514⟩,⟨(R Z2351 u38 38),Z5857,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z2899 128),Z7537,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3195 128),Z7840,(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4132,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1762,Z5114,Z1762,Z1762⟩,⟨Z2571,Z7001,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z334 72),Z3359,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1146 u85 85),Z4299,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,Z5323,Z1958,Z1958⟩,⟨Z2673,(R (R Z7199 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u91 Z555 91),Z3613,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z4496,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2165 u108 108),Z5495,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2803 u102 102),(R (R Z7438 u16 16) u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z723 u80 80),Z3818,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1536,Z4720,Z1536,Z1536⟩,⟨(R Z2380 u102 102),(R (R Z6784 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z2946,(R (R Z7698 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3239 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),Z4166,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1813,Z5151,Z1813,Z1813⟩,⟨Z2590,Z7029,Z2590,Z2590⟩⟩,⟨⟨(R u65 Z434 65),Z3433,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4340,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z5377,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2690,(R (R Z7265 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3651,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z4556,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2222 u123 123),Z5587,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2839,(R (R Z7456 u16 16) u80 80),Z2839,Z2839⟩⟩,⟨⟨(R Z771 u80 80),Z3858,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5057,Z1553,Z1553⟩,⟨Z2415,(R (R Z6841 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u121 Z2978 121),(R (R Z7748 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3117 57),Z7785,(R u65 Z20 65)⟩,⟨Z904,Z3885,Z904,Z904⟩,⟨(R u91 Z1598 91),Z5083,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u128 Z2469 128),(R (R Z6917 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z175,(R u128 Z3302 128),Z175,Z175⟩,⟨Z1095,Z4212,Z1095,Z1095⟩,⟨Z1854,Z5182,Z1854,Z1854⟩,⟨(R Z2641 u123 123),(R (R Z7121 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z492,Z3517,Z492,Z492⟩,⟨(R Z1330 u25 25),Z4398,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u57 Z2067 57),Z5419,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2729 101),Z7312,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z670,Z3724,Z670,Z670⟩,⟨Z1502,Z4636,Z1502,Z1502⟩,⟨Z2325,Z5783,Z2325,Z2325⟩,⟨(R u24 Z2872 24),(R (R Z7481 u16 16) u80 80),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3178,(R (R Z7819 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z929,Z4096,Z929,Z929⟩,⟨Z1712,Z5100,Z1712,Z1712⟩,⟨Z2552,(R (R Z6952 u44 44) u108 108),Z2552,Z2552⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3318,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 Z1111 24),Z4260,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1885 37),Z5221,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2658,Z7165,Z2658,Z2658⟩⟩,⟨⟨Z511,Z3572,Z511,Z511⟩,⟨(R u27 Z1365 27),Z4452,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z5462,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2780,(R (R Z7401 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z704,Z3783,Z704,Z704⟩,⟨Z1518,Z4682,Z1518,Z1518⟩,⟨Z2356,Z5869,Z2356,Z2356⟩,⟨(R u57 Z2917 57),Z7543,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3199 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z973 91),Z4140,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1771,Z5128,Z1771,Z1771⟩,⟨Z2578,Z7007,Z2578,Z2578⟩⟩,⟨⟨(R u72 Z383 72),Z3376,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4312,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1962 37),Z5337,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2677,Z7207,Z2677,Z2677⟩⟩,⟨⟨Z565,Z3618,Z565,Z565⟩,⟨(R u27 Z1399 27),Z4508,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2169 u108 108),Z5504,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2811,(R (R Z7442 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,⟨Z1540,Z4732,Z1540,Z1540⟩,⟨Z2388,(R (R Z6788 u16 16) u80 80),Z2388,Z2388⟩,⟨(R u57 Z2950 57),(R (R Z7713 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3246 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4174,Z1025,Z1025⟩,⟨Z1818,Z5155,Z1818,Z1818⟩,⟨Z2594,Z7047,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3441,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1203 24),Z4350,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2000 101),Z5383,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2694,(R (R Z7275 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z621,Z3666,Z621,Z621⟩,⟨Z1446,Z4572,Z1446,Z1446⟩,⟨(R u37 Z2284 37),Z5661,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2850,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z775 u80 80),Z3862,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1560 27),Z5061,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2421,Z6852,Z2421,Z2421⟩,⟨(R u121 Z2982 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3075 u44 44) u59 59) u64 64),Z7770,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z3873,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5070,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2432,(R (R Z6865 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u65 Z130 65),(R u128 Z3291 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z4184,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,Z5163,Z1825,Z1825⟩,⟨(R Z2616 u59 59),(R (R Z7073 u16 16) u80 80),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z471,Z3452,Z471,Z471⟩,⟨(R u24 Z1212 24),Z4360,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5389,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2699,Z7283,Z2699,Z2699⟩⟩,⟨⟨(R Z642 u5 5),Z3691,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1470 u25 25),Z4592,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u37 Z2296 37),Z5713,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2856,(R (R Z7466 u16 16) u80 80),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3138 121),Z7794,(R u65 Z25 65)⟩,⟨Z911,Z4052,Z911,Z911⟩,⟨(R (R Z1629 u16 16) u64 64),Z5088,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u121 Z2519 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z185 72),(R u128 Z3307 128),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1100 21),Z4230,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1865 u108 108),Z5188,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2647,Z7133,Z2647,Z2647⟩⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,⟨Z1350,Z4416,Z1350,Z1350⟩,⟨(R u121 Z2100 121),Z5434,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2748 u85 85),Z7356,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z679,Z3747,Z679,Z679⟩,⟨Z1507,Z4652,Z1507,Z1507⟩,⟨Z2335,Z5807,Z2335,Z2335⟩,⟨(R u128 Z2887 128),(R (R Z7515 u44 44) u108 108),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3184 u64 64),(R (R Z7825 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z934,Z4122,Z934,Z934⟩,⟨(R Z1735 u38 38),Z5107,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2559,(R (R Z6985 u44 44) u108 108),Z2559,Z2559⟩⟩,⟨⟨Z317,Z3327,Z317,Z317⟩,⟨Z1139,Z4280,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z5305,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2663,(R (R Z7188 u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u27 Z531 27),Z3579,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z4472,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,Z5477,Z2150,Z2150⟩,⟨Z2788,(R (R Z7406 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨Z715,Z3792,Z715,Z715⟩,⟨Z1528,Z4692,Z1528,Z1528⟩,⟨Z2367,Z6734,Z2367,Z2367⟩,⟨(R u121 Z2931 121),(R (R Z7549 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3204,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z4150,Z985,Z985⟩,⟨Z1787,Z5134,Z1787,Z1787⟩,⟨Z2583,(R (R Z7018 u44 44) u108 108),Z2583,Z2583⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3385,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u21 Z1162 21),Z4324,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1973 37),Z5359,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2683,Z7242,Z2683,Z2683⟩⟩,⟨⟨(R Z589 u44 44),Z3635,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1404 27),Z4530,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,Z5557,Z2207,Z2207⟩,⟨Z2824,(R (R Z7448 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R Z749 u16 16),Z3830,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1545,Z4954,Z1545,Z1545⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,⟨(R u57 Z2955 57),Z7727,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3096 128),Z7774,(R u1 Z10 1)⟩,⟨Z883,Z3877,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5074,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2437,Z6881,Z2437,Z2437⟩⟩,⟨⟨Z161,(R u128 Z3295 128),Z161,Z161⟩,⟨(R Z1041 u88 88),Z4196,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5174,Z1834,Z1834⟩,⟨Z2621,(R (R Z7078 u16 16) u80 80),Z2621,Z2621⟩⟩,⟨⟨Z480,Z3465,Z480,Z480⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4368,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u72 Z2044 72),Z5404,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u37 Z2708 37),(R (R Z7299 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z647,Z3708,Z647,Z647⟩,⟨(R (R Z1494 u85 85) u89 89),Z4608,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2310 101),Z5770,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2860,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3149 121),(R (R Z7800 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z918,Z4068,Z918,Z918⟩,⟨Z1659,Z5092,Z1659,Z1659⟩,⟨(R u121 Z2532 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u128 Z3311 128),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1104 21),Z4244,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1869 u108 108),Z5192,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2651,(R (R Z7152 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z504,Z3551,Z504,Z504⟩,⟨(R Z1354 u89 89),Z4432,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2112,Z5445,Z2112,Z2112⟩,⟨Z2768,(R (R Z7370 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z689,Z3758,Z689,Z689⟩,⟨Z1511,Z4664,Z1511,Z1511⟩,⟨Z2345,Z5841,Z2345,Z2345⟩,⟨(R u128 Z2893 128),(R (R Z7532 u44 44) u108 108),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3192,Z7835,(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z4128,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1759 u102 102),Z5111,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2565,(R (R Z6994 u44 44) u108 108),Z2565,Z2565⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3351,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4292,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1902 101),Z5315,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2667,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z548 91),Z3595,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z4488,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2162,Z5487,Z2162,Z2162⟩,⟨Z2797,(R (R Z7434 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z719 u80 80),Z3813,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1533,Z4708,Z1533,Z1533⟩,⟨(R Z2376 u102 102),(R (R Z6779 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2940 121),Z7691,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3233 u59 59) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1002 24),Z4160,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1801,Z5141,Z1801,Z1801⟩,⟨Z2587,Z7025,Z2587,Z2587⟩⟩,⟨⟨(R u1 Z411 1),Z3415,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4334,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),Z5372,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2687,(R (R Z7258 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z605,Z3642,Z605,Z605⟩,⟨(R u91 Z1424 91),Z4544,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5582,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2830,(R (R Z7453 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z766,Z3840,Z766,Z766⟩,⟨Z1550,Z4964,Z1550,Z1550⟩,⟨Z2406,Z6837,Z2406,Z2406⟩,⟨(R u121 Z2975 121),Z7737,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3110 57),(R (R Z7779 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z896,Z3882,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5079,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6906,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),(R u128 Z3299 128),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4206,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1848,Z5179,Z1848,Z1848⟩,⟨Z2630,Z7087,Z2630,Z2630⟩⟩,⟨⟨Z488,Z3496,Z488,Z488⟩,⟨Z1307,Z4388,Z1307,Z1307⟩,⟨(R u72 Z2057 72),Z5410,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7304 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z666,Z3719,Z666,Z666⟩,⟨(R (R Z1499 u85 85) u89 89),Z4620,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),Z5776,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u24 Z2866 24),(R (R Z7477 u16 16) u80 80),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3166,Z7813,(R u65 Z33 65)⟩,⟨Z925,Z4084,Z925,Z925⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5097,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2547,(R (R Z6944 u16 16) u80 80),Z2547,Z2547⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u128 Z3315 128),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1108 24),Z4254,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1880 37),Z5214,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2655,(R (R Z7156 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z508,Z3568,Z508,Z508⟩,⟨(R Z1358 u89 89),Z4444,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2134,Z5452,Z2134,Z2134⟩,⟨(R Z2777 u38 38),(R (R Z7381 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z695 u16 16),Z3775,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1515,Z4676,Z1515,Z1515⟩,⟨(R Z2353 u38 38),Z5863,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z2902 128),(R (R Z7539 u44 44) u108 108),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3196 128),Z7843,(R u65 Z65 65)⟩,⟨(R u91 Z967 91),Z4134,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1763 u102 102),Z5115,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2573,(R (R Z7002 u44 44) u108 108),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z335 72),Z3372,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1147 u88 88),Z4300,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1959 37),Z5325,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2674,(R (R Z7200 u16 16) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u91 Z557 91),Z3614,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z4500,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2166 u108 108),Z5496,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2804 u102 102),(R (R Z7439 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z724,Z3820,Z724,Z724⟩,⟨Z1537,Z4724,Z1537,Z1537⟩,⟨(R Z2381 u102 102),(R (R Z6785 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2947 57),Z7703,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3240 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1013,Z4168,Z1013,Z1013⟩,⟨Z1814,Z5152,Z1814,Z1814⟩,⟨Z2591,Z7031,Z2591,Z2591⟩⟩,⟨⟨(R u65 Z437 65),Z3434,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1199 u88 88),Z4344,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1997 101),Z5378,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2691,Z7266,Z2691,Z2691⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3661,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z4560,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z5596,Z2276,Z2276⟩,⟨Z2841,(R (R Z7457 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z772 u80 80),Z3859,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1554 27),Z5058,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2417,Z6844,Z2417,Z2417⟩,⟨(R u121 Z2979 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3118 57),Z7787,(R u65 Z21 65)⟩,⟨Z905,Z3886,Z905,Z905⟩,⟨Z1603,Z5084,Z1603,Z1603⟩,⟨(R u128 Z2475 128),Z6921,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z176,(R u128 Z3303 128),Z176,Z176⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4216,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨Z1856,Z5183,Z1856,Z1856⟩,⟨(R Z2642 u123 123),Z7122,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z495,Z3519,Z495,Z495⟩,⟨(R Z1331 u25 25),Z4400,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u57 Z2070 57),Z5422,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2732 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z671,Z3739,Z671,Z671⟩,⟨Z1503,Z4640,Z1503,Z1503⟩,⟨Z2329,Z5784,Z2329,Z2329⟩,⟨(R u24 Z2875 24),(R (R Z7483 u16 16) u80 80),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),(R (R Z7820 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z930,Z4100,Z930,Z930⟩,⟨Z1726,Z5101,Z1726,Z1726⟩,⟨Z2553,Z6953,Z2553,Z2553⟩⟩,⟨⟨(R u72 Z285 72),Z3319,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1112,Z4264,Z1112,Z1112⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5233,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2659,(R (R Z7173 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u27 Z518 27),Z3574,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1371 27),Z4456,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2139 u44 44),Z5469,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2781,(R (R Z7402 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨Z705,Z3784,Z705,Z705⟩,⟨Z1519,Z4684,Z1519,Z1519⟩,⟨Z2359,Z5871,Z2359,Z2359⟩,⟨(R u57 Z2923 57),Z7544,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3200 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z4142,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,Z5129,Z1773,Z1773⟩,⟨Z2579,(R (R Z7009 u44 44) u108 108),Z2579,Z2579⟩⟩,⟨⟨(R u72 Z386 72),Z3378,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4314,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1969 37),Z5338,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2679,(R (R Z7208 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨Z567,Z3619,Z567,Z567⟩,⟨(R u27 Z1400 27),Z4516,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2170,Z5506,Z2170,Z2170⟩,⟨Z2813,(R (R Z7444 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨Z742,Z3825,Z742,Z742⟩,⟨Z1541,Z4906,Z1541,Z1541⟩,⟨Z2389,(R (R Z6789 u16 16) u80 80),Z2389,Z2389⟩,⟨(R u57 Z2951 57),(R (R Z7714 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3247 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,Z4176,Z1029,Z1029⟩,⟨Z1819,Z5158,Z1819,Z1819⟩,⟨Z2595,Z7048,Z2595,Z2595⟩⟩,⟨⟨(R Z455 u89 89),Z3443,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u24 Z1205 24),Z4352,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2011,Z5385,Z2011,Z2011⟩,⟨Z2695,(R (R Z7276 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z628,Z3668,Z628,Z628⟩,⟨Z1447,Z4576,Z1447,Z1447⟩,⟨(R u37 Z2285 37),Z5673,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2852,(R (R Z7462 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z830,Z3863,Z830,Z830⟩,⟨(R u27 Z1564 27),Z5064,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,(R (R Z6856 u44 44) u108 108),Z2427,Z2427⟩,⟨Z2998,Z7755,Z2998,Z2998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3076 u44 44) u59 59),Z7771,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z3874,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z5071,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2433,(R (R Z6866 u44 44) u108 108),Z2433,Z2433⟩⟩,⟨⟨Z139,(R u128 Z3292 128),Z139,Z139⟩,⟨(R Z1037 u88 88),Z4188,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z5165,Z1828,Z1828⟩,⟨(R Z2618 u59 59),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z472,Z3456,Z472,Z472⟩,⟨(R u24 Z1214 24),Z4362,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5399,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2700,(R (R Z7293 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z643 u5 5),Z3692,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1477,Z4596,Z1477,Z1477⟩,⟨Z2299,Z5754,Z2299,Z2299⟩,⟨Z2857,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3142 121),(R (R Z7797 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z913,Z4060,Z913,Z913⟩,⟨(R u128 Z1636 128),Z5089,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u121 Z2523 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z186 72),(R u128 Z3308 128),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1101 21),Z4232,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1866 u108 108),Z5189,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2648,(R (R Z7138 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,⟨Z1351,Z4420,Z1351,Z1351⟩,⟨(R u121 Z2102 121),Z5439,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2753,Z7359,Z2753,Z2753⟩⟩,⟨⟨Z680,Z3749,Z680,Z680⟩,⟨Z1508,Z4656,Z1508,Z1508⟩,⟨Z2339,Z5811,Z2339,Z2339⟩,⟨Z2888,(R (R Z7524 u44 44) u108 108),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3186 128),(R (R Z7827 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z935,Z4124,Z935,Z935⟩,⟨(R Z1737 u38 38),Z5108,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3337,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1140,Z4284,Z1140,Z1140⟩,⟨(R u101 Z1898 101),Z5308,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2664,(R (R Z7191 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u91 Z541 91),Z3589,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),Z4476,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2152,Z5478,Z2152,Z2152⟩,⟨Z2790,(R (R Z7407 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z716,Z3799,Z716,Z716⟩,⟨Z1529,Z4696,Z1529,Z1529⟩,⟨Z2368,Z6744,Z2368,Z2368⟩,⟨(R u121 Z2932 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3209,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z4152,Z989,Z989⟩,⟨Z1788,Z5135,Z1788,Z1788⟩,⟨Z2584,(R (R Z7019 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3388,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u21 Z1164 21),Z4326,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),Z5361,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2684,Z7246,Z2684,Z2684⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3637,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),Z4532,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2211,Z5568,Z2211,Z2211⟩,⟨Z2825,(R (R Z7449 u16 16) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z761,Z3833,Z761,Z761⟩,⟨Z1546,Z4955,Z1546,Z1546⟩,⟨Z2403,Z6801,Z2403,Z2403⟩,⟨(R u57 Z2956 57),Z7730,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3102 u108 108) u123 123),(R (R Z7776 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z885,Z3879,Z885,Z885⟩,⟨(R u91 Z1586 91),Z5075,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z162 u8 8),(R u128 Z3296 128),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1044 21),Z4198,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1837,Z5175,Z1837,Z1837⟩,⟨Z2623,(R (R Z7079 u16 16) u80 80),Z2623,Z2623⟩⟩,⟨⟨Z481,Z3489,Z481,Z481⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4372,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2054,Z5405,Z2054,Z2054⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z648,Z3713,Z648,Z648⟩,⟨(R (R Z1495 u85 85) u89 89),Z4612,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2311 101),Z5772,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2862,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3150 121),(R (R Z7801 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z920,Z4072,Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5093,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,(R (R Z6941 u16 16) u80 80),Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u128 Z3312 128),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1105 21),Z4246,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1870 u108 108),Z5197,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2652,(R (R Z7153 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z505,Z3563,Z505,Z505⟩,⟨(R Z1355 u89 89),Z4434,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2117,Z5448,Z2117,Z2117⟩,⟨Z2771,(R (R Z7378 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z690,Z3760,Z690,Z690⟩,⟨Z1512,Z4668,Z1512,Z1512⟩,⟨Z2348,Z5853,Z2348,Z2348⟩,⟨(R u128 Z2896 128),Z7533,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3193,Z7837,(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z4130,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1760 u102 102),Z5112,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2568,Z6997,Z2568,Z2568⟩⟩,⟨⟨(R u72 Z331 72),Z3352,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4296,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z5318,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2670,(R (R Z7196 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u91 Z550 91),Z3596,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4490,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2163,Z5490,Z2163,Z2163⟩,⟨(R Z2800 u102 102),(R (R Z7435 u16 16) u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z720 u80 80),Z3816,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1534,Z4712,Z1534,Z1534⟩,⟨(R Z2377 u102 102),(R (R Z6782 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2942 121),Z7693,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3234 u59 59) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z4162,Z1005,Z1005⟩,⟨Z1811,Z5148,Z1811,Z1811⟩,⟨Z2588,Z7027,Z2588,Z2588⟩⟩,⟨⟨(R u1 Z417 1),Z3417,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4336,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),Z5373,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2688,Z7259,Z2688,Z2688⟩⟩,⟨⟨(R Z612 u80 80),Z3644,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1425 91),Z4548,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5584,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2833,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z768,Z3841,Z768,Z768⟩,⟨Z1551,Z4990,Z1551,Z1551⟩,⟨Z2409,Z6839,Z2409,Z2409⟩,⟨(R u121 Z2976 121),(R (R Z7741 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3111 57),(R (R Z7780 u44 44) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3883,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5081,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2463,(R (R Z6910 u44 44) u108 108),Z2463,Z2463⟩⟩,⟨⟨(R Z167 u8 8),(R u128 Z3300 128),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4208,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1850,Z5180,Z1850,Z1850⟩,⟨Z2632,(R (R Z7088 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z489,Z3512,Z489,Z489⟩,⟨Z1324,Z4392,Z1324,Z1324⟩,⟨(R Z2058 u102 102),Z5412,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7305 u16 16) u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z668,Z3721,Z668,Z668⟩,⟨Z1500,Z4624,Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z5779,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u24 Z2869 24),(R (R Z7479 u16 16) u80 80),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3167,Z7815,(R u65 Z34 65)⟩,⟨Z926,Z4088,Z926,Z926⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5098,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2548,Z6948,Z2548,Z2548⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u128 Z3316 128),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1109 24),Z4256,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1882 37),Z5218,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2656,Z7161,Z2656,Z2656⟩⟩,⟨⟨Z509,Z3569,Z509,Z509⟩,⟨(R u27 Z1363 27),Z4446,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z5455,Z2135,Z2135⟩,⟨(R Z2778 u38 38),Z7386,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z702,Z3776,Z702,Z702⟩,⟨Z1516,Z4678,Z1516,Z1516⟩,⟨(R Z2354 u38 38),Z5864,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z2908 u88 88),Z7540,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3197 128),Z7844,(R u65 Z66 65)⟩,⟨(R u91 Z970 91),Z4136,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z5120,Z1765,Z1765⟩,⟨Z2574,Z7005,Z2574,Z2574⟩⟩,⟨⟨Z352,Z3373,Z352,Z352⟩,⟨Z1148,Z4304,Z1148,Z1148⟩,⟨(R u37 Z1960 37),Z5328,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2675,Z7204,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z558 91),Z3615,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z4504,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2167 u108 108),Z5497,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z2805 u102 102),(R (R Z7440 u16 16) u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z737,Z3821,Z737,Z737⟩,⟨Z1538,Z4728,Z1538,Z1538⟩,⟨Z2382,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2382,Z2382⟩,⟨(R u57 Z2948 57),(R (R Z7705 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3241 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z4170,Z1018,Z1018⟩,⟨Z1815,Z5153,Z1815,Z1815⟩,⟨Z2592,(R (R Z7038 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z441 65),Z3437,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1200 u85 85),Z4346,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),Z5379,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2692,(R (R Z7272 u44 44) u108 108),Z2692,Z2692⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3663,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1429 91),Z4564,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z5602,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2845,(R (R Z7458 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z773 u80 80),Z3860,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),Z5059,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2418,Z6848,Z2418,Z2418⟩,⟨(R u121 Z2980 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3132 121),Z7789,(R u65 Z22 65)⟩,⟨Z906,Z3903,Z906,Z906⟩,⟨Z1606,Z5085,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z6926,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z178 72),(R u128 Z3304 128),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4220,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨Z1857,Z5184,Z1857,Z1857⟩,⟨(R Z2644 u123 123),(R (R Z7130 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z497,Z3521,Z497,Z497⟩,⟨Z1344,Z4406,Z1344,Z1344⟩,⟨(R u57 Z2076 57),Z5427,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u101 Z2734 101),(R (R Z7346 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z676,Z3742,Z676,Z676⟩,⟨Z1504,Z4644,Z1504,Z1504⟩,⟨Z2330,Z5796,Z2330,Z2330⟩,⟨(R u24 Z2878 24),(R (R Z7484 u16 16) u80 80),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3180 u64 64),(R (R Z7821 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z931,Z4108,Z931,Z931⟩,⟨Z1727,Z5103,Z1727,Z1727⟩,⟨Z2554,Z6955,Z2554,Z2554⟩⟩,⟨⟨(R u72 Z287 72),Z3321,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1114,Z4268,Z1114,Z1114⟩,⟨(R u101 Z1894 101),Z5278,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2660,Z7177,Z2660,Z2660⟩⟩,⟨⟨(R u27 Z520 27),Z3575,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1372 27),Z4460,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2140 u44 44),Z5471,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2783,(R (R Z7403 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z706,Z3786,Z706,Z706⟩,⟨Z1520,Z4686,Z1520,Z1520⟩,⟨Z2361,(R (R Z6716 u16 16) u80 80),Z2361,Z2361⟩,⟨(R u57 Z2924 57),(R (R Z7546 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z979 91),Z4144,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1775,Z5131,Z1775,Z1775⟩,⟨Z2580,Z7012,Z2580,Z2580⟩⟩,⟨⟨(R u72 Z392 72),Z3380,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u24 Z1156 24),Z4316,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z1970 37),Z5341,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2680,Z7209,Z2680,Z2680⟩⟩,⟨⟨Z579,Z3620,Z579,Z579⟩,⟨(R u27 Z1401 27),Z4520,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2181,Z5508,Z2181,Z2181⟩,⟨Z2815,(R (R Z7445 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R Z745 u16 16),Z3827,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1542,Z4948,Z1542,Z1542⟩,⟨Z2392,(R (R Z6790 u16 16) u80 80),Z2392,Z2392⟩,⟨(R u57 Z2952 57),(R (R Z7715 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3251,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z4178,Z1030,Z1030⟩,⟨Z1821,Z5159,Z1821,Z1821⟩,⟨Z2600,(R (R Z7068 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u24 Z1206 24),Z4354,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2016,Z5386,Z2016,Z2016⟩,⟨Z2696,Z7279,Z2696,Z2696⟩⟩,⟨⟨Z630,Z3670,Z630,Z630⟩,⟨(R u21 Z1455 21),Z4580,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2287 37),Z5676,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2853,(R (R Z7463 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3864,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1565 27),Z5065,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z6859,Z2429,Z2429⟩,⟨Z3052,Z7759,Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3077 u44 44) u59 59) u64 64),Z7772,(R u1 Z7 1)⟩,⟨(R u65 Z872 65),Z3875,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z5072,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2434,Z6870,Z2434,Z2434⟩⟩,⟨⟨Z141,(R u128 Z3293 128),Z141,Z141⟩,⟨(R Z1038 u88 88),Z4192,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,Z5171,Z1830,Z1830⟩,⟨(R Z2619 u59 59),(R (R Z7076 u16 16) u80 80),(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨Z475,Z3460,Z475,Z475⟩,⟨(R u24 Z1216 24),Z4364,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5401,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7296 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3694,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1483,Z4600,Z1483,Z1483⟩,⟨(R u101 Z2304 101),Z5757,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2858,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3143 121),(R (R Z7798 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z914,Z4062,Z914,Z914⟩,⟨(R u128 Z1645 128),Z5090,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u121 Z2525 121),(R (R Z6938 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z187,(R u128 Z3309 128),Z187,Z187⟩,⟨(R u21 Z1102 21),Z4238,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1867,Z5190,Z1867,Z1867⟩,⟨Z2649,Z7142,Z2649,Z2649⟩⟩,⟨⟨Z502,Z3547,Z502,Z502⟩,⟨Z1352,Z4424,Z1352,Z1352⟩,⟨(R u121 Z2106 121),Z5441,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2764,Z7360,Z2764,Z2764⟩⟩,⟨⟨Z681,Z3750,Z681,Z681⟩,⟨Z1509,Z4659,Z1509,Z1509⟩,⟨Z2341,Z5812,Z2341,Z2341⟩,⟨(R u128 Z2890 128),Z7528,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3187 128),(R (R Z7828 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z936,Z4126,Z936,Z936⟩,⟨Z1752,Z5109,Z1752,Z1752⟩,⟨Z2561,Z6988,Z2561,Z2561⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3339,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1141,Z4288,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z5312,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2665,(R (R Z7192 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z544 91),Z3591,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z4480,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2160,Z5479,Z2160,Z2160⟩,⟨Z2792,(R (R Z7408 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z717,Z3810,Z717,Z717⟩,⟨Z1531,Z4700,Z1531,Z1531⟩,⟨Z2371,(R (R Z6757 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 Z2933 121),Z7559,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3211,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),Z4154,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨Z2585,(R (R Z7020 u44 44) u108 108),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3390,Z406,Z406⟩,⟨Z1193,Z4328,Z1193,Z1193⟩,⟨(R u101 Z1985 101),Z5365,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2685,(R (R Z7250 u44 44) u108 108),Z2685,Z2685⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3639,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z4536,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2214,Z5570,Z2214,Z2214⟩,⟨Z2826,(R (R Z7450 u16 16) u80 80),Z2826,Z2826⟩⟩,⟨⟨Z764,Z3835,Z764,Z764⟩,⟨Z1548,Z4962,Z1548,Z1548⟩,⟨Z2404,Z6804,Z2404,Z2404⟩,⟨(R u121 Z2973 121),Z7733,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3105,(R (R Z7777 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z892,Z3880,Z892,Z892⟩,⟨(R u91 Z1590 91),Z5076,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6901,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z163 u8 8),(R u128 Z3297 128),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4200,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1845,Z5177,Z1845,Z1845⟩,⟨Z2626,(R (R Z7080 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4380,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u72 Z2055 72),Z5408,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u37 Z2712 37),(R (R Z7301 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z657,Z3716,Z657,Z657⟩,⟨(R Z1496 u89 89),Z4614,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2313 101),Z5774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u24 Z2863 24),(R (R Z7475 u16 16) u80 80),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3155,Z7810,(R u65 Z31 65)⟩,⟨Z922,Z4076,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5095,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,(R (R Z6942 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u128 Z3313 128),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1106 24),Z4248,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1878 37),Z5208,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2653,(R (R Z7154 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨Z506,Z3564,Z506,Z506⟩,⟨(R Z1356 u89 89),Z4436,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2122,Z5450,Z2122,Z2122⟩,⟨(R Z2774 u38 38),(R (R Z7379 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z691,Z3762,Z691,Z691⟩,⟨Z1513,Z4672,Z1513,Z1513⟩,⟨(R Z2350 u38 38),Z5854,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2897,Z7535,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3194,Z7838,(R u65 Z63 65)⟩,⟨(R u27 Z956 27),Z4131,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1761 u102 102),Z5113,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2570,Z6998,Z2570,Z2570⟩⟩,⟨⟨(R u72 Z332 72),Z3353,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4298,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5321,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2672,(R (R Z7198 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u91 Z554 91),Z3602,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,Z4492,Z1394,Z1394⟩,⟨(R Z2164 u108 108),Z5492,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z721 u80 80),Z3817,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1535,Z4716,Z1535,Z1535⟩,⟨(R Z2379 u102 102),(R (R Z6783 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7695,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3236 u59 59) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),Z4164,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1812,Z5150,Z1812,Z1812⟩,⟨Z2589,Z7028,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z424 1),Z3432,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4338,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z5376,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2689,Z7263,Z2689,Z2689⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3645,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z4552,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5586,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2837,(R (R Z7455 u16 16) u80 80),Z2837,Z2837⟩⟩,⟨⟨Z770,Z3854,Z770,Z770⟩,⟨Z1552,Z5008,Z1552,Z1552⟩,⟨Z2414,Z6840,Z2414,Z2414⟩,⟨(R u121 Z2977 121),Z7744,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3112 57),Z7784,(R u65 Z19 65)⟩,⟨Z901,Z3884,Z901,Z901⟩,⟨(R u91 Z1597 91),Z5082,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2464 128),Z6911,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u72 Z172 72),(R u128 Z3301 128),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4210,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1851,Z5181,Z1851,Z1851⟩,⟨Z2639,Z7093,Z2639,Z2639⟩⟩,⟨⟨Z491,Z3515,Z491,Z491⟩,⟨(R Z1329 u25 25),Z4396,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2064,Z5413,Z2064,Z2064⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7310,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z669,Z3722,Z669,Z669⟩,⟨Z1501,Z4628,Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z5780,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2871,(R (R Z7480 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z35,Z3175,(R (R Z7818 u44 44) u108 108),Z35⟩,⟨Z927,Z4092,Z927,Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5099,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2551,Z6949,Z2551,Z2551⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3317,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1110 24),Z4258,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1883 37),Z5220,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2657,Z7163,Z2657,Z2657⟩⟩,⟨⟨Z510,Z3570,Z510,Z510⟩,⟨(R u27 Z1364 27),Z4448,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2137,Z5460,Z2137,Z2137⟩,⟨(R Z2779 u38 38),(R (R Z7400 u16 16) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z703,Z3780,Z703,Z703⟩,⟨Z1517,Z4680,Z1517,Z1517⟩,⟨(R Z2355 u38 38),Z5866,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2915 57),Z7542,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3198 128),Z7849,(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z4138,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1770,Z5125,Z1770,Z1770⟩,⟨Z2577,Z7006,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z380 72),Z3375,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4308,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z1961 37),Z5331,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2676,Z7206,Z2676,Z2676⟩⟩,⟨⟨Z560,Z3616,Z560,Z560⟩,⟨(R u27 Z1398 27),Z4506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,Z5503,Z2168,Z2168⟩,⟨Z2806,(R (R Z7441 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z738,Z3823,Z738,Z738⟩,⟨Z1539,Z4730,Z1539,Z1539⟩,⟨Z2385,(R (R Z6787 u16 16) u80 80),Z2385,Z2385⟩,⟨(R u57 Z2949 57),(R (R Z7712 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3245 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z4172,Z1019,Z1019⟩,⟨Z1817,Z5154,Z1817,Z1817⟩,⟨Z2593,(R (R Z7046 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z443 65),Z3439,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1202 24),Z4348,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1999 101),Z5380,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2693,(R (R Z7274 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨(R u91 Z1430 91),Z4568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2281 37),Z5606,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2847,(R (R Z7459 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z774 u80 80),Z3861,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1559 27),Z5060,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2420,(R (R Z6849 u44 44) u108 108),Z2420,Z2420⟩,⟨(R u121 Z2981 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3136 121),Z7791,(R u65 Z23 65)⟩,⟨Z908,Z3915,Z908,Z908⟩,⟨(R u24 Z1608 24),Z5086,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u57 Z2490 57),(R (R Z6932 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z181,(R u128 Z3305 128),Z181,Z181⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4224,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z1860,Z5185,Z1860,Z1860⟩,⟨(R Z2645 u123 123),Z7131,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z498,Z3524,Z498,Z498⟩,⟨Z1347,Z4408,Z1347,Z1347⟩,⟨(R u121 Z2093 121),Z5431,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2738 101),Z7347,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z677,Z3743,Z677,Z677⟩,⟨Z1505,Z4648,Z1505,Z1505⟩,⟨Z2332,Z5800,Z2332,Z2332⟩,⟨(R Z2880 u64 64),(R (R Z7486 u16 16) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3181 u64 64),(R (R Z7823 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z932,Z4112,Z932,Z932⟩,⟨(R Z1733 u38 38),Z5105,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2557,Z6956,Z2557,Z2557⟩⟩,⟨⟨(R Z298 u102 102),Z3322,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1115,Z4272,Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z5281,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2661,(R (R Z7181 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u27 Z522 27),Z3577,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4464,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2143 u44 44),Z5474,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2784,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z707,Z3787,Z707,Z707⟩,⟨Z1525,Z4688,Z1525,Z1525⟩,⟨Z2362,(R (R Z6724 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u57 Z2926 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z980 91),Z4146,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1784,Z5132,Z1784,Z1784⟩,⟨Z2581,(R (R Z7016 u44 44) u108 108),Z2581,Z2581⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3382,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 Z1158 24),Z4320,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1971 37),Z5348,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2681,Z7213,Z2681,Z2681⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3632,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z4524,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5552,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2817,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R Z747 u16 16),Z3828,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1543,Z4952,Z1543,Z1543⟩,⟨Z2394,Z6796,Z2394,Z2394⟩,⟨(R u57 Z2953 57),(R (R Z7716 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z4180,Z1031,Z1031⟩,⟨Z1822,Z5161,Z1822,Z1822⟩,⟨Z2606,(R (R Z7071 u16 16) u80 80),Z2606,Z2606⟩⟩,⟨⟨Z462,Z3447,Z462,Z462⟩,⟨(R u24 Z1208 24),Z4356,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2028,Z5387,Z2028,Z2028⟩,⟨Z2697,Z7280,Z2697,Z2697⟩⟩,⟨⟨(R Z639 u5 5),Z3689,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1456 21),Z4584,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z2290 37),Z5678,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2854,(R (R Z7464 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3866,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1566 27),Z5066,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,(R (R Z6863 u44 44) u108 108),Z2430,Z2430⟩,⟨(R (R (R Z3073 u44 44) u59 59) u64 64),Z7763,(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39756 ok39756)
