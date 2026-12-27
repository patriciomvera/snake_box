import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s26708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 105014032031887) (lf 8117261023746805940236) (lf 105014032031887) (lf 105014032031887)) (lf 106115557187757) (lf 125909316706469)) (node (node (lf 756683911430455428) (lf 8265006119719660945432) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 99517413499043) (lf 7231970441589584003104) (lf 99517413499043) (lf 99517413499043)) (lf 125358554259588) (lf 16980549845)) (node (node (lf 1269907) (lf 8412724189696705167388) (lf 1269907) (lf 1269907)) (lf 1351112876781576228) (lf 1531287651155091538) (lf 3211529)) (node (node (lf 837756402579759250) (lf 882803944261713956) (lf 837756402579759250) (lf 837756402579759250)) (lf 93091568025198314593337380) (lf 139103053717661) (lf 3195205))) (node (node (node (lf 1335431) (lf 1008892088102420508) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 8117504218126684389388) (lf 53328528793625) (lf 53328528793625)) (lf 4362592315) (lf 131956832239784)) (node (node (lf 918820095555379332) (lf 6420223628153316507676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11342766243) (lf 120957285662756) (lf 11342766243) (lf 11342766243)) (lf 1925325) (lf 8389615723)) (node (node (lf 954862087519273092) (lf 8264898036627138740254) (lf 954862087519273092) (lf 954862087519273092)) (lf 3154436111) (lf 16443416773) (lf 3358995)) (node (node (lf 10478164998020239958042) (lf 13153894451) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1515671) (lf 123710025195735) (lf 3375445))) (node (node (node (lf 13221601413) (lf 864783497096069160) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893785) (lf 8117414147233648443406) (lf 106113677893785) (lf 106113677893785)) (lf 35738222010417) (lf 13503584177088205996110)) (node (node (lf 927837191354318991) (lf 8855211860285916020764) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 10920724719606218145828) (lf 8191291225207982391364) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 778319) (lf 16980599005)) (node (node (lf 1261025489527685128) (lf 9127223304) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11215908654132681343016) (lf 123159665344664) (lf 3211553)) (node (node (lf 121508719763613) (lf 8117197971152999383048) (lf 121508719763613) (lf 121508719763613)) (lf 3825541145) (lf 123710025212113) (lf 3424613))) (node (node (node (lf 1171591) (lf 105562780532800) (lf 1171591) (lf 1171591)) (node (lf 1859747) (lf 8117414153830718210074) (lf 1859747) (lf 1859747)) (lf 106115288670369) (lf 2007219)) (node (node (lf 114909770817677) (lf 837755300651417628) (lf 114909770817677) (lf 114909770817677)) (lf 6789194545579406164104) (lf 132505178579089) (lf 16980385985)) (node (node (lf 1515673) (lf 9530433550) (lf 1515673) (lf 1515673)) (lf 132504104607889) (lf 16846151899) (lf 3375413)) (node (node (lf 52228882915351) (lf 90169080578056) (lf 52228882915351) (lf 52228882915351)) (lf 16845873339) (lf 15101206689) (lf 3408249)))) (node (node (node (node (lf 90119) (lf 131951059927107) (lf 90119) (lf 90119)) (node (lf 122608365592719) (lf 6936696424625011425292) (lf 122608365592719) (lf 122608365592719)) (lf 106115557138605) (lf 134705543946405)) (node (node (lf 106507) (lf 6346391615862070296604) (lf 106507) (lf 106507)) (node (lf 125906229469349) (lf 8117450185926272122912) (lf 125906229469349) (lf 125906229469349)) (lf 14362984582) (lf 16443416757)) (node (node (lf 14161240211) (lf 9298167905236374257692) (lf 14161240211) (lf 14161240211)) (lf 12684992677) (lf 1745107) (lf 3178765)) (node (node (lf 981886983952621714) (lf 16577232932) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685090997) (lf 9298167940976811278492) (lf 3342661))) (node (node (node (lf 872488965) (lf 1134992877669023772) (lf 872488965) (lf 872488965)) (node (lf 53330676293657) (lf 6493947546356924235790) (lf 53330676293657) (lf 53330676293657)) (lf 4228243487) (lf 16107995304)) (node (node (lf 1171471) (lf 7822176177757792567324) (lf 1171471) (lf 1171471)) (node (lf 11745419427) (lf 8191237171017337569328) (lf 11745419427) (lf 11745419427)) (lf 128657491869900) (lf 16980599019)) (node (node (lf 5838725143) (lf 7084387486198430908456) (lf 5838725143) (lf 5838725143)) (lf 11879702671) (lf 1540295949585891350) (lf 3408153)) (node (node (lf 121506840682651) (lf 13959299123) (lf 121506840682651) (lf 121506840682651)) (lf 1564839) (lf 8265145767599913156766) (lf 3178845))) (node (node (node (lf 1105927) (lf 92368641392680) (lf 1105927) (lf 1105927)) (node (lf 7084274890716363292816) (lf 120955809267726) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238511067168) (lf 13503584173789402480686)) (node (node (lf 97316511015053) (lf 6862972507520915324956) (lf 97316511015053) (lf 97316511015053)) (node (lf 11342766245) (lf 122058944790596) (lf 11342766245) (lf 11342766245)) (lf 14966989007) (lf 16980549821)) (node (node (lf 1261038684137005064) (lf 1112477078286237708) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 11216124835161333661736) (lf 1794139) (lf 3391779)) (node (node (lf 121508719730829) (lf 5903597689503081414664) (lf 121508719730829) (lf 121508719730829)) (lf 12416622761) (lf 1843423) (lf 3260783))) (node (node (node (lf 40133852209159) (lf 131951059927112) (lf 40133852209159) (lf 40133852209159)) (node (lf 55528357404707) (lf 8191237158922709663770) (lf 55528357404707) (lf 55528357404707)) (lf 7121298999747529801888) (lf 1859763)) (node (node (lf 114910844559497) (lf 8265006121918684200988) (lf 114910844559497) (lf 114910844559497)) (lf 15772115117) (lf 8855446076609906966672) (lf 139654889996480)) (node (node (lf 12416393353) (lf 1112485875318915098) (lf 12416393353) (lf 12416393353)) (lf 8855301943827497320592) (lf 9224371956933029675162) (lf 3424567)) (node (node (lf 52231030431759) (lf 103363220307976) (lf 52231030431759) (lf 52231030431759)) (lf 16845856923) (lf 15369789603) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 756690508969213980) (lf 286739) (lf 286739)) (node (lf 8191210140627843104910) (lf 90169349013516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472877) (lf 1892579)) (node (node (lf 1206980094170578948) (lf 7822131141761518780444) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6641602578041397330052) (lf 120957017227296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120437257) (lf 974935)) (node (node (lf 12147957893) (lf 9298185919634883772444) (lf 12147957893) (lf 12147957893)) (lf 97318390243469) (lf 14832804037) (lf 3293453)) (node (node (lf 51129505521691) (lf 11812134960) (lf 51129505521691) (lf 51129505521691)) (lf 12685058213) (lf 69825498701855) (lf 3260747))) (node (node (node (lf 4630618117) (lf 837756401773658142) (lf 4630618117) (lf 4630618117)) (node (lf 10625756967207516225560) (lf 6936696425724523053070) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 17114341567) (lf 1925347)) (node (node (lf 9961593105864873598986) (lf 9297915703657241051164) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15503515783) (lf 120958090969136) (lf 15503515783) (lf 15503515783)) (lf 14832738501) (lf 17114816731)) (node (node (lf 10671546515) (lf 1080987063925211232) (lf 10671546515) (lf 10671546515)) (lf 12819226767) (lf 14967038103) (lf 3162395)) (node (node (lf 103914386186381) (lf 14764703795) (lf 103914386186381) (lf 103914386186381)) (lf 2023591) (lf 9371950412022486253726) (lf 3162463))) (node (node (node (lf 1543626759) (lf 94567664255020) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671624741008) (lf 8117288053041151606810) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953575601) (lf 1974449)) (node (node (lf 114908697059465) (lf 8412499009715336232988) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318121808009) (lf 122060555403356) (lf 97318121808009) (lf 97318121808009)) (lf 14966972559) (lf 2089087)) (node (node (lf 88520954929289) (lf 999876091076919308) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783057) (lf 6376087579) (lf 3326245)) (node (node (lf 18144022454287) (lf 7674539163777948139528) (lf 18144022454287) (lf 18144022454287)) (lf 12416524441) (lf 1843421) (lf 3359091))) (node (node (node (lf 9740205143286557491204) (lf 1080989264559079524) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88253503491431971867082756) (lf 120956614574106) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 8121131061)) (node (node (lf 7674638247921714299016) (lf 1134992876326420508) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128655344124076) (lf 5704933395) (lf 3162371)) (node (node (lf 50029859659795) (lf 792721503333777440) (lf 50029859659795) (lf 50029859659795)) (lf 483379) (lf 53332555767837) (lf 3440955)) (node (node (lf 105014166282395) (lf 120955406614536) (lf 105014166282395) (lf 105014166282395)) (lf 35738222026797) (lf 55531981545509) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 837755302262030364) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 8117414146134136815628) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808194401697964) (lf 15504023721)) (node (node (lf 95118293082253) (lf 711654511084814364) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 103365099356196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 876635) (lf 206716307161204)) (node (node (lf 954848893111255172) (lf 9372026939125384740892) (lf 954848893111255172) (lf 954848893111255172)) (lf 1433647) (lf 1745093) (lf 3244303)) (node (node (lf 33537319477261) (lf 12617932860) (lf 33537319477261) (lf 33537319477261)) (lf 466967) (lf 105784551419033653416149022) (lf 3211601))) (node (node (node (lf 11074084997) (lf 1134993977180651550) (lf 11074084997) (lf 11074084997)) (node (lf 88521357598865) (lf 90169483231246) (lf 88521357598865) (lf 88521357598865)) (lf 12819226783) (lf 8523751471)) (node (node (lf 113811198697607) (lf 7822194192156302082076) (lf 113811198697607) (lf 113811198697607)) (node (lf 26940786663433) (lf 114361826410556) (lf 26940786663433) (lf 26940786663433)) (lf 1695823) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 846775145363636232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416622125) (lf 15101255893) (lf 3293467)) (node (node (lf 12684894365) (lf 14899634270) (lf 12684894365) (lf 12684894365)) (lf 4362543157) (lf 53332689952801) (lf 3342687))) (node (node (node (lf 11208302727) (lf 1080959577745129518) (lf 11208302727) (lf 11208302727)) (node (lf 11208532131) (lf 8117360110635189665818) (lf 11208532131) (lf 11208532131)) (lf 12953559225) (lf 958563)) (node (node (lf 88520417976457) (lf 7822257242551085383708) (lf 88520417976457) (lf 88520417976457)) (lf 11342749833) (lf 1513262256791076936) (lf 1148555360443547838)) (node (node (lf 12416458905) (lf 16577036300) (lf 12416458905) (lf 12416458905)) (lf 97318390276241) (lf 14832853203) (lf 3440941)) (node (node (lf 34636831121423) (lf 6936696422425988169736) (lf 34636831121423) (lf 34636831121423)) (lf 11585104751532957909018) (lf 15101304993) (lf 3506547))) (node (node (node (lf 84122371432583) (lf 8264843990133075312664) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414894044227608580) (lf 7674638256163890004000) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 11953940565910645915652) (lf 7852564565)) (node (node (lf 1204243) (lf 954848890963263516) (lf 1204243) (lf 1204243)) (lf 33538393350181) (lf 981902380739747986) (lf 3326211)) (node (node (lf 85232590957989897410068490) (lf 10737836064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1532083) (lf 12839366271999406669852) (lf 3375425)) (node (node (lf 105014166282383) (lf 5903651734897633214476) (lf 105014166282383) (lf 105014166282383)) (lf 68723570860077) (lf 1603336999258325028) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 92368640737291) (lf 90117) (lf 90117)) (node (lf 122606218076303) (lf 8191048000041778364428) (lf 122606218076303) (lf 122606218076303)) (lf 103916399665325) (lf 16443547845)) (node (node (lf 756688309476966532) (lf 8855446045267516456984) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 8117414157129253093408) (lf 125906229436579) (lf 125906229436579)) (lf 1026937276964839556) (lf 16980549813)) (node (node (lf 1728659) (lf 8486511165991677591580) (lf 1728659) (lf 1728659)) (lf 11879686309) (lf 1531287651155091524) (lf 3227913)) (node (node (lf 981871590655615122) (lf 11006271524) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363716799950966136882) (lf 9298167940976811344076) (lf 3227973))) (node (node (node (lf 1335443) (lf 1026906486611935260) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 114358605185036) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 131956832239784)) (node (node (lf 918828891648401540) (lf 6862945485923151052828) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745435815) (lf 122056797306916) (lf 11745435815) (lf 11745435815)) (lf 1794255) (lf 8389615675)) (node (node (lf 1677910035) (lf 7084324435803647606824) (lf 1677910035) (lf 1677910035)) (lf 4228243471) (lf 1761367) (lf 3391763)) (node (node (lf 10805813403) (lf 13154803780) (lf 10805813403) (lf 10805813403)) (lf 1564851) (lf 122610245099679) (lf 3391829))) (node (node (node (lf 1351813) (lf 92368640999464) (lf 1351813) (lf 1351813)) (node (lf 123705863938201) (lf 103363622961166) (lf 123705863938201) (lf 123705863938201)) (lf 35738221944865) (lf 13503521123394619293742)) (node (node (lf 927837191354310790) (lf 774704905868115996) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 10920724719606218145800) (lf 114362363281476) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6375989263) (lf 16980598973)) (node (node (lf 1261038684137005078) (lf 12013600776) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11216124826914795126824) (lf 14363033752) (lf 3244321)) (node (node (lf 12684861581) (lf 8190984947447971807240) (lf 12684861581) (lf 12684861581)) (lf 8120639529) (lf 15101321437) (lf 3457381))) (node (node (node (lf 1237127) (lf 1026926277821235264) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 103364428267546) (lf 1351717) (lf 1351717)) (lf 12953526449) (lf 2056439)) (node (node (lf 114910844559501) (lf 9297996768450533867548) (lf 114910844559501) (lf 114910844559501)) (lf 11745468579) (lf 1080987069898670284) (lf 16175079617)) (node (node (lf 101715631349897) (lf 16577052686) (lf 101715631349897) (lf 101715631349897)) (lf 7084346957107568115856) (lf 14967070875) (lf 3391797)) (node (node (lf 34636696870927) (lf 8117360100739585015816) (lf 34636696870927) (lf 34636696870927)) (lf 138001394393243) (lf 6913040483) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 123151745351691) (lf 155655) (lf 155655)) (node (lf 7010483411371519295630) (lf 8117288045344570212364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557138589) (lf 1099004218327990436)) (node (node (lf 122891) (lf 6420178592157042720796) (lf 122891) (lf 122891)) (node (lf 125905424130181) (lf 107762877497376) (lf 125905424130181) (lf 125905424130181)) (lf 15436726406) (lf 991351)) (node (node (lf 12147957907) (lf 9371954881531346681884) (lf 12147957907) (lf 12147957907)) (lf 11611185293) (lf 121510330785989) (lf 3195149)) (node (node (lf 1286173) (lf 1112511165563125808) (lf 1286173) (lf 1286173)) (lf 12416622757) (lf 9298154428528259072156) (lf 3375433))) (node (node (node (lf 2483101701) (lf 1144000076923781148) (lf 2483101701) (lf 2483101701)) (node (lf 10625612834976808796184) (lf 84671925010446) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953575611) (lf 1925227)) (node (node (lf 9961448981879698046982) (lf 8264898035527627112476) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15503515811) (lf 107763951239216) (lf 15503515811) (lf 15503515811)) (lf 14027432133) (lf 16980599003)) (node (node (lf 10268893331) (lf 1008898683561574440) (lf 10268893331) (lf 10268893331)) (lf 97318524477583) (lf 14967038163) (lf 3473689)) (node (node (lf 10537361549) (lf 13960110160) (lf 10537361549) (lf 10537361549)) (lf 1564823) (lf 9371954918371161194654) (lf 3195229))) (node (node (node (lf 1006706695) (lf 810742500590780460) (lf 1006706695) (lf 1006706695)) (node (lf 8264866511433774596240) (lf 122055320911886) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421873) (lf 1974385)) (node (node (lf 114908697059469) (lf 7822203199355556839452) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653543) (lf 8191345275000580702288) (lf 11879653543) (lf 11879653543)) (lf 14027448463) (lf 16980353213)) (node (node (lf 10805780631) (lf 1112492471449255948) (lf 10805780631) (lf 10805780631)) (lf 97318524526761) (lf 6376104027) (lf 3195173)) (node (node (lf 8117414157133615939724) (lf 8190993954647226564616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12416622745) (lf 15101321377) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 1008922874427998292) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528357437477) (lf 107762474844186) (lf 55528357437477) (lf 55528357437477)) (lf 565315) (lf 9224480056518695862450)) (node (node (lf 114910844690577) (lf 8855301932278463594524) (lf 114910844690577) (lf 114910844690577)) (lf 12550791331) (lf 1080987069898670224) (lf 1144052859925168320)) (node (node (lf 1269787) (lf 12013748250) (lf 1269787) (lf 1269787)) (lf 8855301943827497287824) (lf 1810525) (lf 3506487)) (node (node (lf 86441664369572614550765582) (lf 107761266884616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9224227824150620029082) (lf 15772475619) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 774704907478728732) (lf 548883) (lf 548883)) (node (lf 8191210140627843072142) (lf 8117360102938608271372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 1892519)) (node (node (lf 1206988890263601156) (lf 8264852999531353325596) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8412526040113757855906) (lf 122056528871456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 180324806459400) (lf 2089207)) (node (node (lf 14295670937) (lf 9371972895929856196636) (lf 14295670937) (lf 14295670937)) (lf 103915728511117) (lf 16443482325) (lf 3326221)) (node (node (lf 33537051025421) (lf 16577331248) (lf 33537051025421) (lf 33537051025421)) (lf 16443220149) (lf 69825364451359) (lf 3293515))) (node (node (node (lf 4630814725) (lf 864777999537930270) (lf 4630814725) (lf 4630814725)) (node (lf 10625756967207516209176) (lf 8117288046444081840142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12819325103) (lf 2056427)) (node (node (lf 87420906365063) (lf 9371702679952213475356) (lf 87420906365063) (lf 87420906365063)) (node (lf 1384489) (lf 122057602613296) (lf 1384489) (lf 1384489)) (lf 13758931085) (lf 17114816699)) (node (node (lf 14429642899) (lf 806221308240166920) (lf 14429642899) (lf 14429642899)) (lf 855780697969049742) (lf 1761431) (lf 3195163)) (node (node (lf 121506572230797) (lf 14765416540) (lf 121506572230797) (lf 121506572230797)) (lf 2023575) (lf 1843297) (lf 3211615))) (node (node (node (lf 2617368583) (lf 1008900884195442732) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671490523280) (lf 87971265249306) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953575585) (lf 16174948529)) (node (node (lf 97317584773263) (lf 783712105122873372) (lf 97317584773263) (lf 97317584773263)) (lf 11879653541) (lf 1712209) (lf 14093884496544902398014)) (node (node (lf 10805780631) (lf 9395658764) (lf 10805780631) (lf 10805780631)) (lf 132504104607919) (lf 6107586587) (lf 3375401)) (node (node (lf 52229017165851) (lf 8117261021547782684680) (lf 52229017165851) (lf 52229017165851)) (lf 864792845361676440) (lf 15101304993) (lf 3391859))) (node (node (node (lf 9740205152082650513412) (lf 131951059992688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88255274378863047984037892) (lf 122056126218266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11953940565910847266882) (lf 8389566565)) (node (node (lf 7674638256168252850316) (lf 1144000075715379228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 128655344107682) (lf 14430150867) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 1112485875721568288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 417827) (lf 68725987057693) (lf 3522875)) (node (node (lf 122606352326811) (lf 122054918258696) (lf 122606352326811) (lf 122606352326811)) (lf 68723839311931) (lf 64328208785445) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 864776900026302492) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 103363488743436) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 16175128745)) (node (node (lf 112710479126669) (lf 9297870667660967264284) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526040113757855876) (lf 7674728330355460833316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12175328519692063621130) (lf 1693419988264583224)) (node (node (lf 954862087519273106) (lf 1134992876326813724) (lf 954862087519273106) (lf 954862087519273106)) (lf 3288719399) (lf 2007253) (lf 3260687)) (node (node (lf 51129505521677) (lf 12617441340) (lf 51129505521677) (lf 51129505521677)) (lf 93696104730989123072213014) (lf 105785658228184424664121374) (lf 3244369))) (node (node (node (lf 13221568645) (lf 774711504548495400) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 8117360104038119899150) (lf 106113677910169) (lf 106113677910169)) (lf 17114325167) (lf 7583948847)) (node (node (lf 783713206245908614) (lf 8264916049926136627228) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339370061861) (lf 120958896275516) (lf 31339370061861) (lf 31339370061861)) (lf 6376005711) (lf 68727731888189)) (node (node (lf 1253401) (lf 882803942382665736) (lf 1253401) (lf 1253401)) (lf 62125695688749) (lf 14430150809) (lf 3375389)) (node (node (lf 14832378013) (lf 16577708126) (lf 14832378013) (lf 14832378013)) (lf 8120639541) (lf 53332555735073) (lf 3490145))) (node (node (node (lf 1122439) (lf 864790094165835828) (lf 1122439) (lf 1122439)) (node (lf 1351843) (lf 8191147086930162090010) (lf 1351843) (lf 1351843)) (lf 106115557105825) (lf 111830139851395718072385586)) (node (node (lf 97316510998665) (lf 8264979100320919928860) (lf 97316510998665) (lf 97316510998665)) (lf 12416589993) (lf 1513271052884099144) (lf 17114833137)) (node (node (lf 1319065) (lf 1112485874513608718) (lf 1319065) (lf 1319065)) (lf 106114751766673) (lf 16846135515) (lf 3178801)) (node (node (lf 52229017165839) (lf 8117288043145546956808) (lf 52229017165839) (lf 52229017165839)) (lf 12819341499) (lf 1843409) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 8264898033328603856920) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119098552483) (lf 8117360113933724549152) (lf 95119098552483) (lf 95119098552483)) (lf 125358554316997) (lf 7852564533)) (node (node (lf 1812127763) (lf 9298113862040845713436) (lf 1812127763) (lf 1812127763)) (lf 26941055082509) (lf 1744981) (lf 3514795)) (node (node (lf 102815008792731) (lf 12013797408) (lf 102815008792731) (lf 102815008792731)) (lf 1466531) (lf 12839492374438441861148) (lf 3522881)) (node (node (lf 122606352326799) (lf 6493947545257412608012) (lf 122606352326799) (lf 122606352326799)) (lf 68723839311917) (lf 1603345245796859940) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 92368640958504) (lf 155653) (lf 155653)) (node (lf 122608365592731) (lf 84671790792716) (lf 122608365592731) (lf 122608365592731)) (lf 139100906021045) (lf 16443547813)) (node (node (lf 756688309946753158) (lf 1008889887468552216) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 99517413531813) (lf 103364830920736) (lf 99517413531813) (lf 99517413531813)) (lf 15503908999) (lf 16443547861)) (node (node (lf 10403111059) (lf 8855446047466539712540) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 14832804051) (lf 3260681)) (node (node (lf 981886983952629915) (lf 12013830180) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363716797751741530148) (lf 8265136760400524181660) (lf 3260741))) (node (node (node (lf 89070240841860) (lf 1080949682140479516) (lf 89070240841860) (lf 89070240841860)) (node (lf 53328528777241) (lf 120955675049996) (lf 53328528777241) (lf 53328528777241)) (lf 4228341807) (lf 15436906664)) (node (node (lf 918828892453732493) (lf 7084306414808068325404) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766215) (lf 103365904662576) (lf 11342766215) (lf 11342766215)) (lf 1925327) (lf 8523833403)) (node (node (lf 2080579607) (lf 7084360464600666636328) (lf 2080579607) (lf 2080579607)) (lf 11879702695) (lf 1540295950055694418) (lf 3490067)) (node (node (lf 88521223397517) (lf 13154312260) (lf 88521223397517) (lf 88521223397517)) (lf 1466535) (lf 140202699579551) (lf 3490133))) (node (node (node (lf 1613957) (lf 1026913083681701928) (lf 1613957) (lf 1613957)) (node (lf 106113677861009) (lf 107761669537806) (lf 106113677861009) (lf 106113677861009)) (lf 35737953509409) (lf 13503584177088205799470)) (node (node (lf 79724190736521) (lf 9297933718055750565916) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318121824421) (lf 8191345268403510935620) (lf 97318121824421) (lf 97318121824421)) (lf 647183) (lf 139105067049149)) (node (node (lf 1261038683667218440) (lf 9127780360) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 11216124835161333678124) (lf 15034138776) (lf 3277089)) (node (node (lf 14832345229) (lf 76974940848136) (lf 14832345229) (lf 14832345229)) (lf 8120639513) (lf 123710025212065) (lf 3359079))) (node (node (node (lf 1368199) (lf 117657408553032) (lf 1368199) (lf 1368199)) (node (lf 24741763391523) (lf 7674728324857902694426) (lf 24741763391523) (lf 24741763391523)) (lf 12953526433) (lf 2023651)) (node (node (lf 97317584773257) (lf 9371783744745506291740) (lf 97317584773257) (lf 97317584773257)) (lf 15772016813) (lf 1008921229322190992) (lf 139654890127584)) (node (node (lf 10805780617) (lf 792718200235491354) (lf 10805780617) (lf 10805780617)) (lf 8855301943827497320616) (lf 14698569883) (lf 3359031)) (node (node (lf 52228882915343) (lf 96766150443016) (lf 52228882915343) (lf 52228882915343)) (lf 12819325083) (lf 6778806307) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 1080947483117223960) (lf 286727) (lf 286727)) (node (lf 8191075032088930599054) (lf 8191075021639542636556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 1892455)) (node (node (lf 221195) (lf 6862900449926877265948) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 8117504229121800667168) (lf 125906229502117) (lf 125906229502117)) (lf 15436791942) (lf 1040503)) (node (node (lf 12147990675) (lf 8855464061865049227292) (lf 12147990675) (lf 12147990675)) (lf 12684992653) (lf 14832804051) (lf 3244301)) (node (node (lf 18143888236557) (lf 11811577904) (lf 18143888236557) (lf 18143888236557)) (lf 134702591025317) (lf 9298167940976408625308) (lf 3162443))) (node (node (node (lf 4630585349) (lf 774706006990356510) (lf 4630585349) (lf 4630585349)) (node (lf 10625756950164884652056) (lf 6051252710184853962766) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953575599) (lf 876643)) (node (node (lf 9961593097067773902854) (lf 8855193845887406506012) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745419399) (lf 114361021104176) (lf 11745419399) (lf 11745419399)) (lf 14832771277) (lf 16980598971)) (node (node (lf 10671562903) (lf 8855446057362144362542) (lf 10671562903) (lf 10671562903)) (lf 105015240155279) (lf 1761491) (lf 3490073)) (node (node (lf 12684861595) (lf 13959618640) (lf 12684861595) (lf 12684861595)) (lf 2023615) (lf 9371954918371161129118) (lf 3277149))) (node (node (node (lf 1543577607) (lf 837764098355052588) (lf 1543577607) (lf 1543577607)) (node (lf 8265006124671624773784) (lf 6936696432321592819738) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575613) (lf 7583965233)) (node (node (lf 88520417992841) (lf 7895990175650529263644) (lf 88520417992841) (lf 88520417992841)) (node (lf 11342766217) (lf 120960238452816) (lf 11342766217) (lf 11342766217)) (lf 1827023) (lf 139104664395965)) (node (node (lf 10268893321) (lf 936847138179645452) (lf 10268893321) (lf 10268893321)) (lf 106114751783081) (lf 6241869851) (lf 3227941)) (node (node (lf 1302559) (lf 78074452492296) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 15101321425) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 1135023663994601556) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894308389) (lf 8117504225823265783834) (lf 55528894308389) (lf 55528894308389)) (lf 811075) (lf 8121131109)) (node (node (lf 6493974569610265067656) (lf 954848888547246108) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102266259734690) (lf 1080987069898653840) (lf 139654084690112)) (node (node (lf 17044376608787) (lf 16577151002) (lf 17044376608787) (lf 17044376608787)) (lf 8855301943827363070096) (lf 53332555816989) (lf 3522871)) (node (node (lf 88521357615255) (lf 114358336749576) (lf 88521357615255) (lf 88521357615255)) (lf 1548349) (lf 1053968771944571042) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 783712106733486108) (lf 548899) (lf 548899)) (node (lf 8191210140077751713934) (lf 8191147079233580695564) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971885) (lf 15504007335)) (node (node (lf 1206988891270258698) (lf 8412426952121298173980) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412490009117514285188) (lf 7674638258362913259556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 180325276262408) (lf 2023655)) (node (node (lf 14295670941) (lf 1080949680529866780) (lf 14295670941) (lf 14295670941)) (lf 103915460010125) (lf 1810645) (lf 3162383)) (node (node (lf 51129237069837) (lf 1112510066856788028) (lf 51129237069837) (lf 51129237069837)) (lf 16443154597) (lf 69825364418591) (lf 3342667))) (node (node (node (lf 9463472261) (lf 1008893187614048286) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 87970459942926) (lf 88521357631641) (lf 88521357631641)) (lf 12819325087) (lf 8523751531)) (node (node (lf 96217938927759) (lf 6420241642551826022428) (lf 96217938927759) (lf 96217938927759)) (node (lf 26940786663461) (lf 8117450201319434911804) (lf 26940786663461) (lf 26940786663461)) (lf 14832738445) (lf 16846119099)) (node (node (lf 10671546503) (lf 806232303356608520) (lf 10671546503) (lf 10671546503)) (lf 1450033) (lf 14967038163) (lf 3244315)) (node (node (lf 121508719730843) (lf 14764925020) (lf 121508719730843) (lf 121508719730843)) (lf 9076653869361316282518) (lf 53332690051153) (lf 3277151))) (node (node (node (lf 9597689991) (lf 1080958478233501740) (lf 9597689991) (lf 9597689991)) (node (lf 1335331) (lf 6493992588950267789338) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 16174948529)) (node (node (lf 114909770817679) (lf 9297942725255005323292) (lf 114909770817679) (lf 114909770817679)) (lf 101716168319113) (lf 62128917192777) (lf 17114816703)) (node (node (lf 10268893321) (lf 12013633548) (lf 10268893321) (lf 10268893321)) (lf 132503030849681) (lf 8255135771) (lf 3408169)) (node (node (lf 18144022421519) (lf 8191047997842755108872) (lf 18144022421519) (lf 18144022421519)) (lf 1531963) (lf 15101305041) (lf 3424627))) (node (node (node (lf 9740205152083657170950) (lf 6198808653873847435288) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 88255274414891845003001860) (lf 7674584212968361459744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 11953868501719538221060) (lf 8389566549)) (node (node (lf 7674638256168252850312) (lf 8265096193911231774748) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 128655344124066) (lf 14698586323) (lf 3227907)) (node (node (lf 85232590957989897477251082) (lf 1112492472791433248) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 417811) (lf 68725718556701) (lf 3309885)) (node (node (lf 88521357582479) (lf 6493893502061884063756) (lf 88521357582479) (lf 88521357582479)) (lf 33539064504349) (lf 1603345245797105732) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 85771571232796) (lf 1335429) (lf 1335429)) (node (lf 53328528793629) (lf 8117450174931155845132) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808193998979228) (lf 16175112361)) (node (node (lf 112711552868493) (lf 9371657643955939688476) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782947) (lf 107763145932836) (lf 2751782947) (lf 2751782947)) (lf 1695949) (lf 206716307161144)) (node (node (lf 954862087250788484) (lf 1144000075715772444) (lf 954862087250788484) (lf 954862087250788484)) (lf 4228259887) (lf 134705007206597) (lf 3293455)) (node (node (lf 51131384602653) (lf 16577429564) (lf 51131384602653) (lf 51131384602653)) (lf 1515699) (lf 105785658228184424395685918) (lf 3293521))) (node (node (node (lf 1155205) (lf 810740301567524904) (lf 1155205) (lf 1155205)) (node (lf 106113677910161) (lf 8191147080333092323342) (lf 106113677910161) (lf 106113677910161)) (lf 17114325151) (lf 8523702319)) (node (node (lf 927828394321764486) (lf 8412490002516081475612) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26940786647049) (lf 122058407919676) (lf 26940786647049) (lf 26940786647049)) (lf 663631) (lf 1711436586065756252)) (node (node (lf 18143619768329) (lf 990890333439754248) (lf 18143619768329) (lf 18143619768329)) (lf 62125695688745) (lf 15101255833) (lf 3440927)) (node (node (lf 103914654638221) (lf 5682227753418909384712) (lf 103914654638221) (lf 103914654638221)) (lf 4362543129) (lf 1585320401457348640) (lf 3514795))) (node (node (node (lf 10134610055) (lf 98965710766132) (lf 10134610055) (lf 10134610055)) (node (lf 15235063971) (lf 96767358402586) (lf 15235063971) (lf 15235063971)) (lf 12953559217) (lf 2023669)) (node (node (lf 114908697043081) (lf 8412553052910864777244) (lf 114908697043081) (lf 114908697043081)) (lf 11879653513) (lf 1513271053890756686) (lf 17114734785)) (node (node (lf 12416393353) (lf 9529876494) (lf 12416393353) (lf 12416393353)) (lf 132503030833297) (lf 14832853147) (lf 3211569)) (node (node (lf 52231030448159) (lf 8191075019440519381000) (lf 52231030448159) (lf 52231030448159)) (lf 105016045559963) (lf 15101206689) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 774702703623634968) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063587) (lf 8191147090228696973344) (lf 99517145063587) (lf 99517145063587)) (lf 116561924366468) (lf 7852433461)) (node (node (lf 10109185075051814371347) (lf 9371900838335818137628) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 33538393350157) (lf 51132995625029) (lf 3383707)) (node (node (lf 102815008776339) (lf 10738393120) (lf 102815008776339) (lf 102815008776339)) (lf 1466515) (lf 12839492372788973043740) (lf 3547567)) (node (node (lf 122608365609119) (lf 6936669403027247153164) (lf 122608365609119) (lf 122608365609119)) (lf 95507501207548606221221916) (lf 15369789637) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 131951059927051) (lf 548869) (lf 548869)) (node (lf 122606218043535) (lf 6493974566855176880140) (lf 122606218043535) (lf 122606218043535)) (lf 103916399599773) (lf 15369543845)) (node (node (lf 756688309946753156) (lf 6198817663272125448220) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 95119098552453) (lf 7674728328156437577760) (lf 95119098552453) (lf 95119098552453)) (lf 15436792014) (lf 16443547829)) (node (node (lf 14161207443) (lf 1008892086491807772) (lf 14161207443) (lf 14161207443)) (lf 11879686285) (lf 14295916741) (lf 3326217)) (node (node (lf 981886983818403986) (lf 11006828580) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447589) (lf 9298167940976811344028) (lf 3293509))) (node (node (node (lf 1089541) (lf 85771571626012) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 122055186694156) (lf 53330676293661) (lf 53330676293661)) (lf 8523341883) (lf 16108011688)) (node (node (lf 918828892453707908) (lf 756690504137375772) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503532199) (lf 7674728336952530599984) (lf 15503532199) (lf 15503532199)) (lf 1925339) (lf 17114833147)) (node (node (lf 2080563219) (lf 8264952085320225423400) (lf 2080563219) (lf 2080563219)) (lf 12819243183) (lf 12618104422856248672278) (lf 3375385)) (node (node (lf 103914654638235) (lf 16577495108) (lf 103914654638235) (lf 103914654638235)) (lf 1466519) (lf 9371954918371161194702) (lf 3408215))) (node (node (node (lf 13221798021) (lf 1080956279210246184) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454617) (lf 114358739402766) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779568176) (lf 13503584177087937364014)) (node (node (lf 88520417992845) (lf 9371720694350722990108) (lf 88520417992845) (lf 88520417992845)) (node (lf 92919941079177) (lf 120959433146436) (lf 92919941079177) (lf 92919941079177)) (lf 1712335) (lf 16980549853)) (node (node (lf 10330428900450345598984) (lf 16577003528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11216124835161333678120) (lf 15034122392) (lf 3326241)) (node (node (lf 14832607389) (lf 5682236760618164142088) (lf 14832607389) (lf 14832607389)) (lf 12953526453) (lf 15101321425) (lf 3162479))) (node (node (node (lf 1122313) (lf 123154966773832) (lf 1122313) (lf 1122313)) (node (lf 55528088969251) (lf 8117450182627737239578) (lf 55528088969251) (lf 55528088969251)) (lf 12953460897) (lf 2056371)) (node (node (lf 114909770817673) (lf 864776895194464284) (lf 114909770817673) (lf 114909770817673)) (lf 12550774947) (lf 1080978823360118928) (lf 139654890127552)) (node (node (lf 12416458905) (lf 792718204798894106) (lf 12416458905) (lf 12416458905)) (lf 8855234388183685070992) (lf 16846119067) (lf 3408183)) (node (node (lf 52228882882575) (lf 8117414143935113560072) (lf 52228882882575) (lf 52228882882575)) (lf 16845889723) (lf 15504023779) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 711654512695427100) (lf 548871) (lf 548871)) (node (lf 8191210140627843104918) (lf 87970325725196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 1612353544697692198)) (node (node (lf 1155085) (lf 711654507863588892) (lf 1155085) (lf 1155085)) (node (lf 125906229436549) (lf 114359947362336) (lf 125906229436549) (lf 125906229436549)) (lf 126458200178822) (lf 974951)) (node (node (lf 12147990681) (lf 1026906485001322524) (lf 12147990681) (lf 12147990681)) (lf 103915728511141) (lf 14295916741) (lf 3260685)) (node (node (lf 33537319477275) (lf 12013928496) (lf 33537319477275) (lf 33537319477275)) (lf 16443187381) (lf 1826911) (lf 3195211))) (node (node (node (lf 2483134469) (lf 810734804009386014) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516225564) (lf 6493974567954688507918) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953575583) (lf 1007723)) (node (node (lf 9961593105863866925062) (lf 756690507358601244) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15503581351) (lf 8191345257408394657840) (lf 15503581351) (lf 15503581351)) (lf 14027432077) (lf 17114816747)) (node (node (lf 10268893319) (lf 1080987063388209224) (lf 10268893319) (lf 10268893319)) (lf 11745419407) (lf 1827031) (lf 3522841)) (node (node (lf 14832345243) (lf 16577593424) (lf 14832345243) (lf 14832345243)) (lf 1368215) (lf 9371954918370892693662) (lf 3342685))) (node (node (node (lf 2617319431) (lf 864785696119324716) (lf 2617319431) (lf 2617319431)) (node (lf 8265006124671624773776) (lf 7231844337501482516506) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691323553) (lf 1974481)) (node (node (lf 97316511015049) (lf 8264925057125391384604) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716705222821) (lf 122059750096976) (lf 101716705222821) (lf 101716705222821)) (lf 1695887) (lf 1139548161054572732)) (node (node (lf 1253527) (lf 1112510063635562508) (lf 1253527) (lf 1253527)) (lf 97318524493969) (lf 8255168603) (lf 3309861)) (node (node (lf 18144022454295) (lf 6936669400828223897608) (lf 18144022454295) (lf 18144022454295)) (lf 12953526425) (lf 15101305041) (lf 3482023))) (node (node (node (lf 9740061028098481635332) (lf 1135030261064368224) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 55528894341157) (lf 114359544709146) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 8121131093)) (node (node (lf 7674566190327676371080) (lf 1008892084880998428) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128654538801314) (lf 5839167571) (lf 138554573062336)) (node (node (lf 50029725442067) (lf 792721498770374688) (lf 50029725442067) (lf 50029725442067)) (lf 434227) (lf 68725987057749) (lf 3359035)) (node (node (lf 88521357615247) (lf 8191345235418162102280) (lf 88521357615247) (lf 88521357615247)) (lf 35738222026805) (lf 1876069) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733704497758236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 96766418878476) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 16175128805)) (node (node (lf 9887652997285959254020) (lf 8855148809891132719132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412526037914533249156) (lf 96768029491236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 876623) (lf 2023639)) (node (node (lf 810733705035399300) (lf 9298239962830412316700) (lf 810733705035399300) (lf 810733705035399300)) (lf 846773498580074636) (lf 16443416773) (lf 3211535)) (node (node (lf 51131384569883) (lf 12616958003) (lf 51131384569883) (lf 51131384569883)) (lf 9002857885867424759972) (lf 105785658228184424664186958) (lf 3178833))) (node (node (node (lf 1122437) (lf 1080950781652107294) (lf 1122437) (lf 1122437)) (node (lf 106113677910173) (lf 8191093037137563779086) (lf 106113677910173) (lf 106113677910173)) (lf 17114325179) (lf 7584178223)) (node (node (lf 96217938911367) (lf 774704902646890524) (lf 96217938911367) (lf 96217938911367)) (node (lf 22542605918217) (lf 107764756545596) (lf 22542605918217) (lf 22542605918217)) (lf 990906280989720716) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 806234502379896840) (lf 14429708439) (lf 14429708439)) (lf 26941189365801) (lf 122609976631447) (lf 3277083)) (node (node (lf 10805813389) (lf 16577691740) (lf 10805813389) (lf 10805813389)) (lf 1515577) (lf 53332690051105) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1135001673762045996) (lf 10134560903) (lf 10134560903)) (node (lf 10699552943005363372067) (lf 90170288537626) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 106115557171361) (lf 1007733)) (node (node (lf 114910844559503) (lf 9371729701549977747484) (lf 114910844559503) (lf 114910844559503)) (lf 12416524453) (lf 12396716473473078771784) (lf 17114587327)) (node (node (lf 10805780617) (lf 9396215820) (lf 10805780617) (lf 10805780617)) (lf 106114751766697) (lf 14967087323) (lf 3457321)) (node (node (lf 52229017165847) (lf 84671522357256) (lf 52229017165847) (lf 52229017165847)) (lf 11585104751533025091634) (lf 123709890896033) (lf 3473779))) (node (node (node (lf 9740205152083657170948) (lf 702645109585575960) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 88255274414894044026257412) (lf 90170691190816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11953940559313576148996) (lf 8389566517)) (node (node (lf 7674638256168252833928) (lf 8412670146501176623132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 14698602707) (lf 3252619)) (node (node (lf 85232590957988797898440714) (lf 1112510064977739808) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1482931) (lf 12839492374438441861204) (lf 3350935)) (node (node (lf 122606352326807) (lf 78074720927756) (lf 122606352326807) (lf 122606352326807)) (lf 68723570860085) (lf 1603345245797105700) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 954848892573876252) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 107761535320076) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 16108011748)) (node (node (lf 774704907479523460) (lf 6346436651858344083484) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154452519) (lf 114360215797796) (lf 3154452519) (lf 3154452519)) (lf 1794253) (lf 8523849851)) (node (node (lf 954862087519223940) (lf 9372080982320913285148) (lf 954862087519223940) (lf 954862087519223940)) (lf 3288719375) (lf 14832804037) (lf 3326223)) (node (node (lf 51131384569869) (lf 999906881429028932) (lf 51131384569869) (lf 51131384569869)) (lf 1564857) (lf 105785658223678075989245982) (lf 3342673))) (node (node (node (lf 11074117765) (lf 837761899331797032) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954577) (lf 96766553096206) (lf 123705863954577) (lf 123705863954577)) (lf 1581121) (lf 8523669551)) (node (node (lf 927837190414786694) (lf 8486276978811053899804) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31338833158153) (lf 8117504248913009967172) (lf 31338833158153) (lf 31338833158153)) (lf 5436465167) (lf 1711436586065756220)) (node (node (lf 31338296188937) (lf 999897532694511624) (lf 31338296188937) (lf 31338296188937)) (lf 35737416605737) (lf 15034138836) (lf 3178785)) (node (node (lf 121506840682637) (lf 5903588682303826657288) (lf 121506840682637) (lf 121506840682637)) (lf 8120705081) (lf 15101321437) (lf 3391845))) (node (node (node (lf 11208351879) (lf 1080962876280012852) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 7231970438291049119770) (lf 1368227) (lf 1368227)) (lf 12953559201) (lf 2007251)) (node (node (lf 97317584773261) (lf 8855274910680699322396) (lf 97317584773261) (lf 97317584773261)) (lf 12416524425) (lf 123709085556881) (lf 16980517057)) (node (node (lf 1253513) (lf 12013649934) (lf 1253513) (lf 1253513)) (lf 106114751733905) (lf 14967070931) (lf 3309873)) (node (node (lf 17044242358287) (lf 87970057289736) (lf 17044242358287) (lf 17044242358287)) (lf 12685107355) (lf 1843361) (lf 3375481))) (node (node (node (lf 684626317392527492) (lf 8264952076524132401176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905424130211) (lf 96767761055776) (lf 125905424130211) (lf 125905424130211)) (lf 125358017388676) (lf 16980549861)) (node (node (lf 1237139) (lf 9371909845535072895004) (lf 1237139) (lf 1237139)) (lf 33538124849165) (lf 64327672045637) (lf 3178761)) (node (node (lf 120409073901723) (lf 16577200160) (lf 120409073901723) (lf 120409073901723)) (lf 1482805) (lf 139103053766869) (lf 3178821)) (node (node (lf 87421577519247) (lf 7674539165976971395084) (lf 87421577519247) (lf 87421577519247)) (lf 106115557187765) (lf 15369789605) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8e39280fc8de71c8c07e40178de6005a37cc6f9002d1bd637a80168de31bc400b46d98d261b62612c0d3065207bc06084a51249308e06987cb80c2133c57347c98f921ed63e587b485cf008c173818698430c0c4924c1f80b630760ab803700fd306e1da81590716045a60cc7810e01305e1818294982b18443354c1385a60a525ebc55b17ad2dce01c8b729823133458d4c0f893a128c2c24c0d86560ed23e6c7b70f99302e2fe86030cd53026181832904b60bb449284a50c660fac0604b5789a2155c2e28b5697ff055c5ff408781ca021a603c0430529301635682f29807022c380871700e202b409d81cd0495300602b8c0097fb03645fe4c0180b20ed25ffcbff02311d4e5b5807107821d4a5ffc01f00f92ff625a81bf006a0282383c7770e0d021e0b282dd010b021400c808697f712c4288804708f90a6e16b83b485270a6c00e829297e707fc1da4bd78ab219aa5d7c2df07691db61cd877d0ed91cce3f787328e8b08cc03a8bd70e892a0e01f829694c3008c08e4a4d8c622eba50cc4ab08f928262b1820317e527f65268a0913fa064450c4a4d949a06340cd8a60949b2a0c0ca8a4c97f31c04385c7ef0e1517562ea84e297ef171c27147ad808e11fa145c37905151e163d687cb0f092fd62ab858497e7060c00f80bc97e307bc5c14bef8bc213aa5f6caf50689282e19883b487d70de421a83ea940310bc23483a1041d27e64fc8199031e067450049f99416067c0cb89f89417282c0c98a5097d70de41f54be986fe04725f3c44306892f96319866a977706dc5dd4be386162f8612d82f297bf13cc33547d38fa6196a5eec03d0356040408f4bdb80420a525eccbc90cd52f5e3e5870497ab15e45e9c7ab0f3101de1018b8080eb01dc000807497a3193c25584e2979f147c0228482979b1c3c5e5cb8f04652f2631884a8978f18cc5e2c6310cd52f0e32784e29783015406280be967b155c59e47478eee1d1a5dfc443045d2ef65ae86ee9777056c1254bb9807611fa5dbc38b07692ed60e28b90976704ec08c4bb18ac606125d7c26105e92eb61ea82f0972300fc5c84bab861624925d4c25b05d92e9e12d8290973b06945ce80a0974b0f3c2344ba386fe09e25d0c38b02392e7e5ae8250973b127c0c14b9b887e0d125ccc01b030d2e3625a81b30aba2e325c5c03f04b62e2a5cbc56303111c4e3bb8712972b04ec08b4b938aae12d40e285c317192e4618580a6971f1f2c3a247ab8fde1eaa5c6c5150b092e2e185829097130304061805501ed2de62ab8b78970f015406280bc970b12cc020860708fd2e0e08088a4970304042b1818296ff12d406381bf01412df6014809296f71d7c3ce4b798b7e16b25bbc6970d26169a5bac4a1065e097c1774b7384b600925b8c2d501052dbe005807296db07041294b6b805201ca39bc7cb0e6d2da612d82f496cf00ec04146c98d861b243354b6580b6122a5b1c25b05292d8628c811896bf056c28c8101008a04625acc51916b12d76229846507692d6e1be837b00492d662d9815b0a8d1d7e3db875e96af07ec2d44b2980622ca25aacb53059a0ed25a9c2df02ba020a5a8c045169f12c45964b4d83ea07e41da4b4b8966029a2d7c047090116ae2d784a30b552d2625284a70b512d1e01d8480968b01c438ac7150fda1bfa5a1c15b04a52d06503819514f52cfe1d0839f04292cf62e285888f2b1e5424d4b3b8f021e6259cc0310126136459bc7130eee1e7a58ac0930e1a01cc381c7dd0e051fee58a87fa966b066c52c4b338ffa1fea598c55103ca05ca597cb2701251e063f78780965b144423e4b2b8e621c22594c09108ea2c9e38987770f112c961d7820a964713743fcc7b10fda1e5a3bdc77b0efa1fe2590c15f00fd1dbe3fe876e963f04a42778528963b059403f4b1b8a5e16a258cc16504992c5e282866a87031a2c1dd838095c3056c08b475385820e6c570875287070dbc1c147a38fea1e8a58ac7fd0fbd1f8e3f287e28df71bec3f443818d360e043b187e0962710f410542118a2a047a106c20d075608423e8c5cf0b091bf637e87d10cb51d8e3fa87628ecb1bf43b2839a8f8b1ff43e2475782861cae1cd8ae10e4d0b0e33383b4828f0f0416181470eae1f3c395472d82ca020a37dc6fb0e592c461bc86930d6619aa1cbc377072d2c3e0af808287af0dc41eb49298ba6056c0dd8252924b096c17748a58aba060a1fac8a5124a0fd449447798d021b3a224c42308920e6c5708778961b07cc585c10103052c2602080a0960f00fc56a4b05836e2c0e01e80a09603118c22883b495ff14bc24447838fba1e0a57ec4b5007a071405042cb80820b2a57dc0410966028a57cc02f05f6024c57bc34315eb1c2c3f7875c8def024c38686f70f0611da579c70f15e31f2c3d64aef82ae045a3a7c7b70e9d2bb61ee81f103012bae18f80ae8e9b00bc3a680938112024a574c0e315d102be04580ae95d30c1c56a4ae7865202fa572c2dd01012b8e32d87a70fea1f4a570c7fd0ec92b7e18c864b06cd2b7616c808095b71c2456cc7ed0e2905460a883b48e631fb43984ad78e661fbc38b4ad5895e028a3a6c2730e1a13b63ee874c89d713ac24e84ec8f771ef43dd4ad38d2a0a9c1da428b886e1acc1f5427f84fe0a2c01242cb896611fa143c2db05960ed213dc27b050e009234cc68b0d31) (q (ReplayFast.packedGroup 6 0x5c13a80f917d1352659b80909a8f2cdc0494d458a9a1da26a1cca70cd5350656c875a96e305745b84d3f8986076c0584d3d8c260ed269dc01f01053286650866a9a73158c1094d378f0211d23cac71f0f29347e3438d1e9a1b13146864bcf82c204623b3cbcf0ecd327e64f8598821b009408682989a6303246984d3585660d9a698c3071a6134ce2e48540840f081c05e4d318652028c05f84a100420bba697c78108ed340e005806e8ac315846814d2d807a12cc6284d2b8eda1faa694c5610951349e12d8ca29a4b14cc2444d23805a11d45d980709a4313140ac4bad8e622eb40ba4bb389f62eca68fc28d072d33f60d58cfc970f2e1c21c8bc09a3b166429184888f0b1e1423a4d1b80b61f02575c4c515d51e163c281629a330eec34d4d17839a05ca68ac1b30aba344e25485d11a2316242c286810d5219aa687c0610f8134360e681589a1710d40c34d098a5e14fa626c055099e3132683c1db0b6e333a682c16319861c7c3d74d038c6612a2680c6430f9a1c7267fc1d102b133f62598cfb860e029a596c04109662cb267cc0370a3e2d4c08c811f0d0e05741cb4cf78b2e18d43a44baf859a2eba663c169198d33d62608748981b02f460680be961f0b645874a0b865e282a606c439181933ce27d81638b6e058a678c1af0202061a677c7010e162d5229bc53709f133a62db854b19d133b62bd862f0fe31bf43f886be99d704ec116428385060092674c4c10b31339e30385ae99cb08b4671c0f9176533862e8854699bf074c66ec55102e52fce2e8858297430ca417747a582c22e822aac20117e5154e2a985550a021e3e3d2878e8a4f13bc29385010f461e9a66dc52f099a158c2e485a899b315340e88c5902e5335e0ae8c0099ab008414b4cd382c2053c1da4cd1839a02b2667ccc3199b08b4665cb8f0e35332601b8b0e8ffb06bc3fe4cc7829a0ed2662c0650769330e26181db015933060808037197f14540af81188a5714ac27c4cbd815a2b6c0484c1784b6305a65dc50d09f132e60258070964f2c9c0484cb785de0bcc1518433066532d601a80d9014132ce309848c99630bec0494caf863e32aa656c2610bd932ae26181e5016132a6080811704fa0092653c1170d120462356c6ad07d5329628a811a964f2c9c23b4ca3822e046434483969943040464e4ba389f611c45d1811a824304841384c9f8ed21eca64ec56707d2061a64dc4c316613266159807296c301145b04c9785f632565be8c938e12324656c8516991f097430885ec82430dfc08dc1210036046a646c16704a5322e2b2866a991307bc6184c8780860a540118118990b13d42b0866a98cb00ec6324c838bbe1bba640c5df18ff1bbc63ec6ed18f71a9c36c4c79886e1ace35986d88ed717dc3e1876a986f02f402e83b48a2f131461b45078a0e145c3354c778a9a05da0b1c54b0af105460b1815098eb1e24639c713012131c6384809098df09ac23b4c6d88662faa08ac115053131ae385809098d300f408f4c67807e0c4404f4c6580b601fa631c15b18c3177c2a34c5f818e2bf262ec6b507d504d609881350049316e56c80ac98b31cdc38d80ac98af056c2ef824a98ab007c03f427984f20dfc5ee4c5388fe11f428386850bfa19aa628c51908f9313e02d8024989b11f403f8c4b8a761222624c52f090d311e60c8476988b12740504c3f807e30fa621c5df049d30e606f8c389883300403e4c3f8616027a61ec307013d2c262598b089877119c1284c39860e2bea61bc04b15d530d62ef85449867148c29f4c3183462c2a617c54b0f2930b612c80249857068c5f84c298a9a05d2613c50f0cd530960d187fc8c13007417746018c0218243354c1b8bbe119c0ad824c97e3010c60d4bcf8f9a190a5b9c7310a9a2dcc0b94bc389f615e25b9c0130e911dce32d877307ad2d56014809096a712c45e74159809602b20a5c14b02b20ed2598c04b015d2ca625282ee963f133c03080c295ff1c2456c8a09863e02c23fec10102311fd60498001015d1fce16c80828f8f07943e387ef801602b23f6c4cf00c202f23f2c04b0e122b6405747db899a1f6a3eec05b16e51f6e2ab8b1a8ea700a43a947d9806e2d523ebc08916511bde01886f6870319c41c047d5860630923e9c5db17851f3e01b8b528d231a4458f47c7811a2cc23e0c4cd15fd183e347860e88eb11ac23a447988d611e2239c46b08e511de235847687b30dc41ec45258d221492293c6910a4d1a76345869c8d371a2c34d45298d2214a2369c68d0da505e6046817882ef02340bb4175811a05d20b9c08d02e502c604580b0870b0dbc1c240ab811602aa056c08b015902460448090812b022404a40978112025a3dec1a317e11df62688a088ee71df43b9472f8efa1cba3c6c7e50f191c963f287248eef1f943e046f98eee1be23a8c7770ea11c7e3bb871e8ed31fbc3b440178fde005a3a5c7ef0e951c8e3de87228f4b1ef43d247c38f9e1f0a3dfc7f50fa5095e3fa82568de71fd437947b78fea1fca3d8c7f50f7d03f63fe80fc8eeb1edc3ba46f58fba1bd23a4c7ed0e911bc63f686f08f271fb43e347918fda1ec232dc7db0cb51e3e3ec865a8f1b1f5432d476b8fae196a24dc79109351da63c7849a8ecf1e4c24d47498f1a126a1cdc76b07351c963b4839a8e431d9c1cd42578e92095a07ec72101f9) (ReplayFast.packedGroup 6 0x3a740688ac3019a031474f4ea385ee249274fca8b1cea287c750870b0f32194432584dd09763a7a750ce6f153a2dc601c8b709d3f372c5644e9d80c2133c4d189a71b121fb421c8489091614cc15783b5198e0b7c0424e5b80c21e7472d87cd0932190274dc4cd18913a662978e2c9d2f016c0404e9589420bca749c3d517c52f4e5e9857a9d232e0c5354e2996620a7c02580ad005201c409284291c51182618386089d1f343c56441d580a207540564e8d82be02126b1cd6300e13a2e09d824c9d132adc743c39108393a1621f822e97b700645ed4e838072305a740c4c716c939fe3dc871f015939f626384e49cf70bb473cc023030d39de25f804b09b6353c0394e758b7239ce68d8ac89ce315340e881749cdf00bc049809105fe062c0cd818d156e2b1c6b2ca6b07be04046b24ad5806a2b5257bc31f15ee0252736c1b904a52db622d8b6c820b04140f681829cd70c340de809e9cd306745df4e67806e0bdc17d82fd153a2adc12d82d91ccb0e441484e639cc60bdc17d89251539398e0498095005e067c54e8ab71cc30c244924e5f94d62b240d680769cbb06e422f841c95e706540b944198832105c35c818b0af62bcc04a4e5b899e1e743cb87cd0f22166c2cb81cd0a46030c24783190c1a191a11fc0c3047e02fa72cc1fb0a5e030c24785ab0632395e30686d10c8d39562da8e53897613720ecc1d902b1394624f856718a5393e1ef82f09a6312ac3d64b29897a136a3b5c62f0ed5182606483290c12028c00c801d165202fa304c329093a12843048d309c77110c1a44e178b8e385a6c3c03501ba131c6c38e3a9c9b15340c881729c9700d41868ad49b6b066404b4bc1805a124423a4b8797822e1c6da4e49806211d268ec54b0f222b642db8cc303b6012468e45d5895a1752723c25b07be0bca722c4ad0fa5094605e825100ba017c5ae4e418b8e3902721c5db09d5390632784ea9c7f176c2a34e3d8bb6139271dc4af01ba139271cc19b18e715ec63987ae9a13171c6844e378ac614d408484f89c6b031c6dec1fb0fd9140e5958090873336f404a41498ade19d4281414182920e640a04e338052359a659c065196533160318cc49c6312cc23e4d79836635e2717c7c70e11379e3258de69c5b155c26685a69c57124402584bf0e121c3456c8703015e02b40398df5024a10a414f8e2987821d5a713c1930f8d120e02084829acf012c25f8d6700e138960af85469c47013c3b24a618086298414c4d8b84b60a623b1c65309c50e161c287631b15388627785009b171f846c54e1f84d629da38ac04b097e056438a8df49c3b06346ce4e1b80c2133c24447b18d361ec43f04e198922136266ac01919a9385e26484e49c2b12f432684da9c2715742e98d8e9c2312fc26c4e0f83ca0562706c03f0616028a705c2ff012d3826258847a9047207440f84711045381e25a81bf014938160e3811a9c0712d40e480a690a7214c26a88509c03180402384829bff012c6b1807284230ddc1be82109bc3378c6f04dfd9bc6285a6fdc6c70ddd37e60e0841a9bef04b410a4c47805a311c6fa412f825e04ac0124df5892200b40384df38062024a6f8c4bf015d2d1625f804b168a02ba634c37706fa31a26f7c1c11bdb1b2c2c34deb8f2e13726f4ca45159229ac3e3c73115b2130c3e34de78e161e6426d44ed89da1cd2593c031164d379628a85869bc7378c55282ff152d378e17e82fb1531378650d8ddf85f22842055c04b015537762898bd69bb712fc0584dd9897e136a68cc6711a31375e0188b2f08e9375602580729ba7129c24f80a71ba300741794dcf8086045a37bc46b0ded373660080829b97346c3e0806101d937260258c5b98b61c226e3c1a71b4916760e685230b3937160e685a89b8706e422f824c9b831fbc0b94dbf806a036403f4dbd95e615e26ddc54b09761da22c6c70d0e161e0c3cc847509b213ec2d985878b0e127c2c64db9895e032c0504da78e162b646d380909b6f00c46b44db580fe02041518cc69b67132c2724c4d807631326d8c5df08be094a6d7cb3709b936b6014804b166202b45b580710852049419b829f0ea536ae0ae8da98712045a6d3c00101593696250849f07be061c6d1c02305e5368659d84749b3f06546cec03101210ba600c801f0aba06cc254818705d2029a622c035188a2f026cdc1011b330f7c0c34d9780420bca6cac66d0d310aa60128b5b05520ed2355c6a90d5612a26c9c01900420a626c8c4b10951363e25a81bf0b09363625685d709d1362e338869a97d710ac5f54d8980c2133c05f4d8780b6122429e807e8df719bc0a186fb0d350fae2558bb882f705ec1f544d78976135c3fc85969b0b177c2a04795811607942a887950159360e023825b0c0e304a6c0c001012130262da84d68fab1f546044d7f8622029a6bec19b1a9235426bdc43d0db1342e3818d228eab342c58542c185821d542fb4d798aba16123aac7b10ea935de25385849aeb00f46b9c1c5014d35c62b18d6f83562c2a6b6cd6b166e35426b5c0291ad3066c0484d679a9e13626b2c55d030d358e62d86fe961b068c5864d618dea1c326afc4d103f602f26aec46706d9356e62d87969ab316ec0e884bf1aaa13626abc71f0f3d35563cb8ad902b1354e0e880ac9aa316ec26c4d4f8e0e1e7a6a6c0171a971bcc3904be98e96))) (q (q (ReplayFast.packedGroup 6 0x388a114c13b022e04740c581b909f62a2c1148398877f10fc17b802907aa0f7c201840714d606540ba8177039a002c037813b043e046c54584fb049a16cc1cc4273958e0efc04d8a1f0bc6152425384a30fce194455580290c96111418c8419124a0bbc1788e4f1cc6291454e802107aa29ac384870d00960bec24481950e6237a438183490b4639c42d0806f087e09cc7458a8a888b026c50f85e30ca22aac325844515f200640108a9d07220a4430e8d928bc7194455582b3057a2a741c88043174d111604d8a1f0ca22aac014864b15f22a74021825b1c8e0bcc0128a6b07aa03e40ca850302ed1066030809b143e00a406181cd083206540488bad0e1110667278a6a877f026c50f8ac70fce1944555864b100a2a7415e82fb15f20d241398d9b14d6065444f861d0c3622f445f88c30bc60efc33687b10be909ce0148cb10e1a1c0c3848731057a062c0d681b914d62a2c2a6827307aa05d40bb821f1a0509ce222802919621c3438187110e9e10fc211831905f60af41f689a513420bb412a827304e219ec1bf8383063610643b082290eca013403748058722010c12d88049093018401248458d9639723f3c7e70136287c014865115561d74385825b01260bf455b82f70722010c402c2990c3a0a42401c38705ae0a423f3c75d0e161944555809b143e00a46588a9c8ecf06ac581475b85f238ea36ec2bd0db7145c18f821a867332443cb409b8ca22aac04d8a450672145a2f5c4c31c1d0ce619c8ac7013629143258ad90f2e193c56184bf1caa137456485bb15161076297815b18690ce601e81c5096a029c17b809b148a194455585170136291419c8b9115390ce638e875f0ca22aac32582bd063e0d0a10dcd4106850296070830d0149082601f86da8393072425a803d061a029a05ac5bb09b9026e05a8a6b013612bc25a821b158d02d60d580b48137026c10480cb04361744563421b86722a2c3288aab016a026c2d9864b013a1e7c3a3821b1cdd082674e856b1c1a082219cc1b7016b02d454580c7067230fc10443398ba6026a05ac0b50ba2026a05ac6511556026c2d9864b158e082401f8db9013a1e643cf87ab0e661d1c05a83391cd22adc20e83910322393411680f917290ce601f80a7093e07345858a6b0437074c2e48ac8816b0c2c104409b8ca22aac325821b007e17ac06580c715862a2c04d80b5039a0ce456385bb013a1e7c3a38e691cde2adc36dc315014d0ce604d8bb5043502d604d85eb043600fc05a8ac71ae6031c54580cb1586026418a86dd067216e456484d10aae2de436d85888dbb2adc545818f1d210ce6545865115562adc221889311d21b7c2c485570aba2b240e98a6a816b086c185864b0bd6032c0638a8b013a1e7c3a38ac30b76026c10d803f0ca22aac0538e6f1a1e2b240e981ab14d502765618e551d1d026e2f580c71516032c561821b093a127c25a809b013a2b1c2dd80b50672224c545865115562c2c53581d3159216b436d86dd11d2110c744433983222c2c53540b58bd6031c54580cb158612d456385bb013a026c10d86511556192c0e680b501663abc3cc879f0f561d1c7348ab7083a064445d88cf067208ba20eca6b1cbe152c01f839102022f7408b84fb027615dc11886b9087e10722f5c21b007e268c4d385eb093a12841858bab065e0cc412d87ed016e009409883b505ae0a5430b848a8bd7383410dc6511556192c54e820904360af425a8db31586133c0308d8909161f0424483190c1a2b2429684bd0bd6186c30b8803100a2124422866d1b2a1d9c3f3862d0f8617d210dc0c7151608242e880cb158601843e08ac9097616e426784890a5a148c245860d041212d43288aab153a0af432585eb124216640e681d30186086c53583190eb615743c984a90c56190a490cac30976192c59148758d8219aa2f5c4b51346269c2a48551095229ac2f581b31a21086e3288aab0c96030c18c8343068e0be430d8ab71242072410d88aa84132a743288aab057a192c5638ea1151608240658ac30b76133c030848b0912148c757879d0f2e1d7c3c887c110ea2b242a584bb0b32074c0e68a6b01860c641a1834705f2086c30d8ab7036222aa43ac4cf00c21224291848b158616ec3288aab0c961f0429e8ac90a9612ec2cc81d3039a29ac061831906860d1c17c821b043e186c55b81b110e93abe5618e551d5b1f04564420984122b0c26584af1c7908267508a8b158e192c2dd84bd09ba00f41044ea1958e192c0638e351592152c7508ac30b6a12ec72a8eab8f2e3aa63c88ea7899e01843f68489039a148c2cc4ea1818e132c25785dd09c93a7e2578e169d3b2bf456342098f3e1d1c3ce875f026627ac3288aab1b121fb418c81cd041239bc04f42098ca22aac32582f704120d0c15e8a9c9cdf062c5df81c3156d08263288aab0c960bdc18a8be7156d04ce0308e9d01a203140668a1f151604cc1048ac31cea192c25e84dd166e3a82099ce9d01a22b0c0668a8b1cea031450f8061099e192c25e84dd09121e64099870b0fba39ba104c2091346269c50542099d3a034456180cd151639d40628a1f00c2133c32589a3134e030c74f8ea71d520ed4100820914d62b240c684bb1d4b3a9426e4ea980c2133c309848a9cdf39bc54e4ea780c2133c09b84889d4b1e6438587330122001466f4e9f80c2) (ReplayFast.packedGroup 6 0x1c8e01b8daa8de7034c3ea40fd86ea03f21b9c3750e45095e1b982568d4b0dd4379438186de0e02050c0c70141109e21386a49c8f0c247234e3181ba392a6f7c5d91bdd31160628c449b070c0c6c1452b8abe14aa628c04518a135d625a8d7495ab103456a4cad808238c2241c4b309052b5e3188cac82f32b5c0bc4eb39d5a136a758c45b06d93abe2628b309d5b2cec23b4ea1835e330274fc12d04253a7602d8cc89d2310b41994e8f85b20212654c54b0b312bb631e859a8ff318e42cd47d98a9616d431b863d1caa1fe42cd41ed8c6e02ba09cc05b1992057c01b81010346329c65481170f9e0e5c57687d90a6607b409c47d980b61f3c3ec8ad30d2e1232745c10115da116c0d183b907be0c142538b2b05e6105c17881ed004200741c482a89d13073410f4ae581d22b92743c49f0fa536a60b08da89cff068c0f88b2b0856093273ac5711c3135861ba8373006235846ce4e6f891200dc080855d114a061c0128137086a0aac3e783b4843f040410f45c58b8a1612732c0431cc9399e2e4852f0a3214fa731c46b0fad397e01d8b470a76020a72ec4bf08d6022c1ba83730096124401684db0df21e7a5a5c04116952e0e0d78b8295db069c5764e57860a0f6c19382ec9c7713242ea4e23863e2be2663ccc7010517d60af85f49c1f01540668b1c9c1b00ec5724de9898e12226e4c4cd095136f601a830701b6027a6dcc183094602f26d9c77f0f122b643838dac9b37012c6014d99821600926c9c4bb0b6a1362667c4bb199d2ede4fe8bb69af3012c6614c138086304a6b9c54b0af5359625a8d75038a00f4080855d17ba04642c5868307960c2c1cb4d558092348a6a0c1ab0202348a69ac3191a6934c63038d30961b158c5864d1781a636f2681c4c31a3933d601d847c99df12fc6aa8d50867b1dfc3c4878315b21c1c3cd80af00e60cf426d4c5d896a35e20bfc17f18b9333e2dc84d8997f194c2ea467b83b6130c2db854b0cf531262e38c490c2e138a658c1010311324632980ec985b12fc6a84be7898602b25d6c65309d52e9e2a58cf4973b0bec04b4b9583b6333a5bcc0dd1d3d2cae080818093fb019461649f993f227f2591c3c30d352c3e1e1869c8f8b109c3e24af3826e08523bdc77b0d7d2b561e389a58d060e5a34fc69f0da5268625f89219b922d52474cd57195522fe36486e8913f15345798b2b0129201627d84788fcf1b2c2c446a58d4a1b4a3e4c029009633bc03947c58d4a164436947b185b203b2395c72b02891e4e58086e6814307bc0d28b9d0142007c24e80bc8ec3037456a474d806e2c8239ec34915ea0252392c2af0665005632780148cfb191c3e485968cf739fc2cc460f8e3e1ee22fac0371a7632fa249c0b11a820d12099c19b01290056561801513d6194455584bd0266291418f8493158e17d43cc879d0f2e1eac3af8ad90f2202c430781cd002a27ac0998a450ca22aac3258d1b1592076c2a58a8b0bbe059461a85470a4613ec2cb85790aee1b440c586b90dd2092c21f845f01b20d1433bcab705fa287a307c5b51ce517d600a89eb0c96395473944938ca22aac00a89eb0266291418f805b097a192c33b8a8b17fa287c33d84dd1c2a124c384809b153a00e416c872c89271944555801513d604cc522831f00b612f43258ad90f262bac0588053039a17d4564859109261914323878b0c5a1f14307467b802a27ac5fe8a1f0ca22aac0998a450f321e5c3858ad91cce1fd233bc651155600544f58133148a0c7c02d84bd0c9639d426e879d0f2e1f3456c80b1039a076c56485f5899a2de472b848a8bc70c3470145a385f22f9a222c2fd033e0252211c03500aa0314590441980722c3a04dc02f1961005604d8a1f0c9e2b0c00a86511556192c25e841905fa2adc3658423148a145c38b8ad90e161e5c5aa84dd031616cc6f244238136287c3288aab08320bf455b82fb153a0bdc00a8061088a108c54544458136287c3288aab08320bf455b8015088a1e643858b55031606346b245a18aba3662222c64f158612f432584dd0b723ab2211c6cb08be070474344198c9e2b0c25e86510136287c00a8aab0052192c4d189a701261c44384870b0f9a2b643cc851709ba29142e884cf00c21f0424584891592183430986110a6614b42dc8a8b080f2d741c183190c8e1b4437483bf8d8e21d21c1c061099e36240618239063714542a342738d9a19aa114c3b514160f6c176409d857a0bec1a440158c9e026c50f86511556005455b82fd16fa1c2456c8229158e026c50f86511556005455b82fd16fa1c2c3cc864b013908a628b8a44843f0f7c0c041eb857a0d0a00acac70ca22aac1398015057a0c2454e40158ca22aac04d8a1f0fce0bdc32583430692108c18c8b7d0e1e2bc438687030e121cc4388874f07da00a404489a513420c2454e841904520ee453581950a9a0efc17a84a50c562bdc18d8a45002a01bc024800b1a2e030a00ac54d0e620ef420387250eca1cf43b0838304e2004400a81730e92087c26081ea87070e0c33e86770af9101e07d812502e50ee60d68d9a84530fb401489a51342008c12a801d0e9a09c41bf83b90cf60e0c3b0840700de04ec11481170a9a06b4535441986122a7417b83ed005226944d084a70a920efc17a802304aa00743a6827106fe0ee433d83830ec208a40378407809a)) (q (ReplayFast.packedGroup 6 0x2664030830b04b62d8c14c8025079203fc5058ee299db00b43cc878108ee17bc3cd8703061632643e0478f805a1e643c084770bde2f0427d879b0e060c54530472b8a2a17446e945838d8e160a2f9c5b902d1000e00189de8aa700fc786431d8b6a2772001c00308d625044a289e10066193470a87990f3a1e7c3c0875f0e8e11dc23a85f10be6154c4f885bb09fa1e3c4f48443033a1d6c2d18e6904660aec15a831d024a1caa3c7c5bb0f5612f44a2894107da06c44eb808d0a9a06446768f148aa727840198e150f321e0423a84770be617c43cb879108d613ec77789d7011a15ac25e894512821e3c2a9862f0ed11e3e27d8eef13ae15ac4a28941172627cc2dc8b9909de1e3c7104f1988ee17bc23a84fb1e313c6e1598b63807e0c2c5b14003807e11ac25e8e150f321ccc78d8003000a0c2c12d8d7513e23c5424c862b17c60f5403080250202275c0c881769e3738543ce875f0f321e0432684bd007e11ac23b84750bde13ec78c89e908860c2c12d829505660d1c18c8bab1aea18ac25089f117223c540d5808d13ad3c6601f831503860e4478bc11f00460a6278ac7691b7615242a689f313ae080c6b7426f92b209ba789c48f02620404297820e90bb010c012426f818a03dc0d98a0f12aa271450b802d1e26284415e864d1c2a1e643ce87810ebe01842678d890fda11dc3ad83190872286c1a1832f04de21742448389026d3c4e06289c5005a285c50780f70366193470a87990f3a1e043af84770bde01846c487ed06320cc4197804304b625540128131076a3c4c50d8443068a0d1c17b82b305293c4e12d8309070e0a62062cb2101893c467238efb894e0ee20aec15d1df53c3e3988e4c8fe700e43f940c5818a108c5114f0d862a3c12785c37d06ee0472784c5bb155d3c1e0028e4c96f72dec1a14f058386027a781c037029a03fc08c4f01872203fc6e742d585aa0b1c1da4eff835a061a77ec6d10dcd3bee1c58dce9df301546644bb784b62eda77bc02501fe282a0bec13102f92ede1848e6482d3074c5db40c580aa03144aa81689deb15545c1447389f611ca69ec7cf1a7a122a779ca0b163d3bb61848d8a9dbb0e447024bb7831e2efa0ffc1af1706040408f81ff04022eda6b2cd65163e10bc21e86e89acb10ec21686e8836706cc590c4cf1db925362a68d64836706cc776894d00c200f45ad40c5818a00d45904eed8922250c02a8b5b006a25525dac4b5176937760d58101007e0c541c88209013e045c24f81611ade02cc3b94d65832215e25c3c5151ac91dce080803f093e00946b782590aa90b2618a8e6485370b2414d43bf89f604ec2a1427980aa1d320d9c06103662e1c51187c1099e018424586110912148c2358aad135227b454789ad159e130401685330a5a3bb454f82bd04f229bc04681d30aa20efc56685b70322327c2cc862d0c5e1ecc3dc87ab0e661d1c2bc8c291cd208bc27e84ff08421dca13cc061099e12242968acf09822a3c55681b11572110c17c8d15159a152c2db819d04f21d743d983490b3a0d0213cc7ab0e9615e427d847104f1374e6ee85849733074c2a8859883630c341ef81b11b4a374c5cc80a6877f0efc2e884b5038a1622778c1010356046268ac4b51a293b3e08081ad1b9d327e2a585b7193d2e1e0d984cf170e288a658c08d1d9d2e262b18cb0836712445c489c503662792777c5d118b93bb6185803f04b63bbc50582d707160a420d9c491099e018424586110c1a122429189df0f8214cc29684bd0c9a27cc2dc8e530f3a1e5c3af87cd0f223bb44f081b30b3207340e980c313ae0c6450585a313d20c34364845903620f7c20d41b38a9215442a589d7036627c2776c9f313be3bbc18c8a0b0c86126431585991dda074c4eb4eef80c20c2c01f825b1dc60092776c30b007e096c5f182d707d20a54775c6050cd5344e21a820e836712d40d98d129713133c5c38169942e133c5c380610916184c308860d0912148c5078d1b0a6614b425e864d144e16e472987971cb61e443688b89039a16642a485510a96281451285550ba205a42a385130cd618cc1f486c10d6d2e265c48ee98f9e282a773c06108313b960da85869dc72c7c176817d886a05f41074b8780aa031401a8b869bbb16243638bd68b1316246ee858699e30664117428f8aba33c2141c28f050532660248c9917b53b8665881ca840f01741034edf8a9a06542bd4c0d81a601843f681f518193b7634a869700c2123a05dc0d3065a07e405d4edb8a9a152c4ea4ed986da3b341294ed78062351e6a384da9dab1a54247459d899e0c6431c859c9da7066c0b1459d80c212242ce8b1e9d5b3ab46674ed189763b3e2a8874894c30e4453082931d9b04ec15980749d9715440e981749d930df41bc81869d8f02f40ff8c0c9d77193475d4ec5839a1b442cd4ec38aba0ee2760c101035a010c1c8811e9d7f159c6454c1d819a3072636c2f318da0bba75ec38b1415394e2dc8e529d7712f426e4eb98f3239526c5c0430722362a75bcdaf01213ad626881fb018139c63438396986f2d3461b41378d2e04dc1da46ff8de21bfa59dc4771676364a725c391052536d659b80b48fb3125c3ec479589861e5266cc19119b12dce0468b728feb12fc3fa489f832a227a174c4b505d1311e2488c468df70f1437d4dab832239c23eac0291b69) (ReplayFast.packedGroup 6 0x18bc27d84fd09fe1bf408d87df07921a6c457467d8be6000a32dc0c7160a12740db815b03ea07e45bf8acd014229bc4d789ab017e311400f805f13da045c5f88b4d07920e2454f8ab9057a065c45345898012288a268c4d103f6030a0f5c51b072a0472004c003001207ac2488953007a196a2bfc4b50ba606fc2c484a90afe151a32dc4911c1e12f45bf80a1018e275c4a1894713e219342a68061099e38d43f68d890e8612244f981cd03ea0c6430686130a4616d433e8ca91cd61b443d989e90f56065c2ef8b5d0cb615ea0f5c003001207ac3c246fb89f62f02103c1b7187d07ae0f58207156600f425e80c701422dfc52e8ab1011a15442da86fb0f321ecc3828c090c6a166c0e687ec8df739ac5528197042e1eac399857909f6056c0db81190bbe03e443c890702e6049437d4207931e264c06382069813177c063846b01422dfc52e8ab11da216d46dd877f0f662f0427d815b036e36141258b9f8a46073465441eb807a07aa5b1c0190036031c0f781a51b7107ae0638b9f0976193426d87970f2207ac2da854b1d4d07ae25d84db0f3a1d7c5bf80c71b120c640db809f187e0bdc0f58aa0840f13440fd8d5f040e3ad402f833102962d8a5cfcb9f018e39ac0508e3514e62af40cb81b710392e7e5bf8e3515a12dbe05e801f022e0f1c1244b638bbe2e7a5abc1b704a5255e0db81188f0b000c004878512a717cc4f24785818e17cc71a87ed097a19344f981ef18be275c4f885510b6a3aac38247738d2e1a4c2d5476d87120f4a2f9c0351c1d00260018009092217ca0a8c1f5175e054404245f392b225544e280cd02ca02143f68d8905be17ca004c009142d1dae0dd81188d5b056c0b4c1b90722046a004c16900061ab40044347899e172c72c4009944a018425e895312ae00b410b846b0eda284415e876b144e16d42a58d930f321e743cb879b0f021d7c3c88703178211dc03980750cf213f42f88009009a133c6dd84890c5e148c32687bf0b2e1ca431e8143077a0d1a3b5c4d10b96193470a876b0f391db64a98957005a11ac131876d1b261e643cb8781178211dc27d867909fa056c0218c25140a1d14658476d9a1e289a3b5c7cd1cb11ab60b486ad00051d0e267848a8d5b01843268743144e12ec2e984db0f321e6c3c08703178213ec3568a11057a01d409d85468d5b1d0c51384bb09b61e643c08bc109f61e5c4aa89590ba611ac3de81bb02b6010c1408a050236161c607811919620e2c01180ff0c56282c06186ad05e91d16316876a8e8714bc5ab416982d2271210fc1a7043d1c1625d8c088cb71ae437445f383ea282a276c6cb0ddd06ce16681370a8905a6001810d819a09e2062c9a50235000e0d980c50006196c5568a8f13da343c0168acf021a2a7c15e803d09da2b342db85f31572110c0ce878509f605a453781010356046409d874482d316dc0e981690e821d0c399870316de39322f9c4ed159a17cc0d88a6e8be7070c2db803d005a074c0c8878509f617cc38087050e662e3c6728e4c8be70af44d789ab00ea04ec67644ed807a0af40168515038a3bbc53781d30aa2072455c8443031e13b438087050e662e3c0b98ce3045513b603a8073027600340058b6309da337a086c9af135600b401f8bb5159a16dc3b68ab9088606743c284fb0be629bc08081ab17ba04641c5813b04661d043a187810e06348c0248773021a029a2f9c02d02d21d043a187330f021c0c66f8477001617ca3b6c9af135600b46ee8f190eda29bc3bf800b03a63c3a3b6c02d1e3230640398071056604ec164c1c307220b240118dce8cb7000c51144d78a12196a140c5151db909be5db8ab883ff010c0ff4003818a06cc137800314fe27940308281099e018425e898f13261e643cb87810f222f0427d87c11566122424585b90a4614cc29686111732297426b8ab11952073401e81ab02022f7458f81190796282a26bc98f13263452140cccf0f822aca086c2810049000e08680030eda29dc26b8e148b33040410744d78c9a1e6c38184cf005a0af403980090092003403a813b0f321e045e084fb0f3a1d7c3a5879712fe11ac6e98a910f822a4c24485b50a962e9c29184d70c7a16641a182f91509374e09d84fb057a00b45b1476d821a000c70a802d0f321e0423b85ef00c200fc4bd897f0616096c3e08025053203fc75e8ee28cb7040c29545f380e60bae2f78f1a821b2c84001810d0be60baa2ccc1c318d233b2175ce15005a1e643ce87970f361d7c3c8870305d60af403a80730012013c326813d027e04ec016878108ee17c415e8bc10cf21d6c68784cf00c213ec2358dd3097616e401e8b5b19da265c4cd8abb09fa152c6dd862f0912196c291876d03ba16626e9cad1157a0c340d8803d0386029c539811b16ea06441c482e1114d33b601e830d0386029c08d811916ea0e2401180ff04510bae5508d0f1546152c25d803d0b76133c03087970f2212242918b990b32295c0e681ab02022cac58f82eb004917ce08680031c2a00b43cc879b0f3e1d2c3c087030e8e2f0427d85f3057a01d4039813b001a2d8e6ba81c505ee04822f9cd751dde0c3452b8a990be62e4c551478f89422eaa086c0031c2a19343c7802d0f321e0423b85ef0f361c0c3ce875f007e33b46e984430616096c5b18c9905660d1c18c8bab094204340534dd3807e)))) (q (q (ReplayFast.packedGroup 6 0x125e3658ee484df06bc2c3423f8326063454240b7838e37b2001c0b700062ab202ac5df0dd9000e03080b70006015417b82fd05f62ae454f825b1b16399430c874280ab02dc001805504de27b44d58b21099e0184018808f08de024c38887090ebe1e440ad84990e86343c30984890a6608fc1988a0b092e0d0c1a282b3057a10fc1e9838b153d08fe2678061091214b42918d0f159e13043a1861102b626ac5908b1f1b1208fc0e681ef047a29bc2a885470b3e145428d86d1096e19ac35586e8893300c404987090f22133c030846b06322c7c26881cd03de2b3c53784c10172154431e8530892f192c2ef8b5d18fa2ef2137c055016e000c04780f704dd09fe07f859884df36243f68439099e0184018846b13da2a3c13782fd05f62ae454f8eed176e09fc30c8f1284df362418c87ed039a133c03080930e221c243af87910a06125c24c826f0c6a343c56785318b121222137c343068a0acc15e844304de2a7a281c089135636243f68439099e01843a18d0f0c262b3c2448ba7026e2b340b0851519c1115e2e98de4880f056c2e981bb0b0e093456a811a870f056c28a876a870705841e942e580861e9202ac10d016e015454741f98aaa2c7a02ac15f016e26ac2678055091214cc59081f91dd22c7a0fcc003016e01543f98a9f01361c3c57887090e621c443a782fb1a362b3c267848b0c2600c477c82b305be07e20b9c18d0a0605ca12ec25d00490b8e2e485310a8907e64d789ab0aaa29bc0b980f9002200dc0af827106fe047427d85151da62b320fac62f0a9e1d220b9c18d19bd02de0b9849103ea279402a8c1d000607d42358031099e0154245860d0912148c68d8089156629fc25e85b9016e024438887090e1e1c2c3e68791171e1e64729864b0b3a33dc24c854b0c922ac436885930ba23a1437641f58c9a000c0b982e5099e0184245860d091214b429987c1164207d4248803113e6250c25d86110c2607e44f0809b0e221c2c3e687991caa13744f885b3080d07e626780610916184c30887c113e612ec4a1860d091214b42998b2103f21c4438587cd0f32395426e89f10b662d741c183190662282c323814b05360f4c368838d10ea1ba20fcc94301260bdc17e825b13d20b8c114861902ce115c1c383d283eb01540fa80cd02ca021415984cf164212243f68d890a6607e418c8af9130a2eba19fc15f05010b9600181730922023c17280f713be362403084cf1a1e122c25e831913e618342dc8e530f3a1e5c3e687910c86126475342e5800600c402a82e505f6133c5908d1b0912122c2918ee7130a2a8c53b85b91ca61e643cb870b0f2236dc0488aa1031639bc25d8b9914ad0b9625e80030062024c385879909ba16cc17285b91caa081c54842e5800600c4049870b0f32346c26e85b3152602d4568820782be0c6a0b9c00302e6081c19f82e4868f151c7668628867f279419f864b131e264c03084cf0afd0cfe4c789930062023c25e84db1dae1e643cd82f70e161e0438180911c9211dc0c584fb0bde0184267833f152e37f413580750e8604ec30984890a66046c1c4867c867f13ec19f8ab1033e2984552433f89f61ef45308a5d03262a92172c20702e6000c04780f714fe279425e8d6d156217446878ab30b72219a103c64d00060cfc1038b21099e018417282fb1bc612f470a879d0f2e1f343c8834715461d0c30686110912148c296865b0c8e190418c8499163e07342cf465b930a1b442ef845f117d081e19f8173040e000a2bfc7431a1e177c30984890a662d7437786ed0d4e1b646bd843b163d081e2bf803105ca081c0488e1503160bf417b8b21099e018401887990f361e043818e4908ee13ec2f7865b13321d0c30984890a66056c64382d70cfb2d34779465b806211dc2f78e4909f629822f9c63305dd1626291859e85cb00c4172457f806238543cc870b0f02024c23b82fd0bde0b8a24dc14b04990cfe00181730062023c07b833f16423624172803105f6378c4f0898514ee0cbc25e8e151ada1e64550870b0f020244724818d09f6295c77a838902c2381219fc64d02e6000c04780f70fda362421c8b21099e018401882e505ee1d0c309848910d214cc30d861710860a4c19f837710c20f1e1e383b485cb081c04942e39dda27a20b9c10d000600c468d817314fe2acc05b8d49199d081e38587991c2905ce00184cf00aa122c59080311c2a1e64385809b0122062c7738a77130a36dc0c68aa11cde295a05bc18b031a066c52e8cc11561002601c8adc8007002455680030b1202840048a6f000602dc2c485f3018e00244d589af13da01842678e350e861fb46c4802d159e184c30881cd03f22d342a8814b040e2a7c15e82e5159a00f41038a9f1cd62ae417c81b71cd62ae40cb8207153e027c171802501f205cc39c87310e9e1ea45d185790b66119412942e59c0e0b942bf43c98712046a0fac0391c1d02865b180a08173130465840b78b1200f400489af1356000c2c480c7016e0f240fa805f0172056c0db8b6f049210b461b41f5818e07d405e43c9818e03040fac49d160902de00480030b122dfc56680a114de153404689af135626b44d48aad018e11ac0e681fb03ea2b3c0ad81b7013e130432d80b70cfa27b40168c3f153e0af47358a0b05c62ae41db8025032e03e40b987350e6e1e0c24d84750c5a) (q (ReplayFast.packedGroup 6 0x36120fbcad91de5049e25f82f700622a644f4812708ee1dfc3c4878315b21c1c3cd8b311baa376418c82b30c96119c1b24127897e00c4235808904d209ac3e48dd5080a049c3818a630f362c346c98abc81573524055416f9a5e3382055c16f03ee02ac3c346b39baa34d459840ab806211dc3c1879b0f121c1c3bf8ad905ee02ac4ef8a8f0096375425f8dd9015e0acc56f40ab806211dc3c1879b0f121c1c3bf8ad905ee06e422d80ab13da1bac3598b26908b15ec1ea86b908351e1e01884770f121c4c38387830f3628d44e68a4708b62d542fb8b170b661dde25e8e1883ef00c423b808f01de2c9c0fb87830f361e2438387810efe0bdc13a87770d6626bc5668e8b032a29ba359c7830f3637643258e110b6612fc0dc845b19821e24383877f15b200c435983651cd60acc6ea89f1032a275a3bbcad9006211ac04486eb13da012c6ea84c51d8602b41328a6f02da1bc2375cdd90c9638442d9845b09d91ace18c8325064e2cc40588947039a126a13aca9f097e2c420fbcb27011e03bc01884770f061e6c3c487070f0e1d3c17b89cd148e28e437f81f7056601cc006827506fe21120fbc5f712c606e422d8cc106ca0c94193814b0bb21b2c12686eb08362ef40fb86b28bef192c594416f8bee3c540b782f70062188425f80910e161e645888e1109b609ac2d9864b0f92277c4a389430372116c5b1881106d20c9c143416f8bee3c540c5803108d602240b7826904d61ddc4ef8a8f097e10146ff8e8914a51dde0b7826b04d2116c018846b098a3c6c3bb8c43128e3a2c4eb4c43831637fc0e68c429e37116c494416f94ee262419a8e8b02dd3c5678a8a350372207278aca3508b624a437f4b11930e260c67089e08c432a7c4f6826b0f91049e235804b024e01cc3808781002e13c423a45f78bee2c4417b85ef011e03bc310803101221c2c3cc870d0e0611ac3eb87091cea3c5413587c91e3313ec4eb87c713e634ce0ad852f1a653c5601883350eb139d651c826b006229244e68a4700e6364c02487c114952c4623587d709f6023c6f780ee8eb3261c4c1807113c11cee56c8b308343135c3354127809601cc38080171bfe101409381a101fa1cea2fbc08f01de17bc17b83350bee1d6431084c5006211ac0b7826904d61ddc53889d714de012c03987070f121e7c73a84748eef02240ca840513e118867458e6b0d2a0d3c1aa86208eb3023c07786ff92c629247458195145517de04780ef08b606e42f782f70ca237bc2ec8b10880b012c6ff807302da1bfa180c11b072633045eb84050836162c1f084a10cd60c04177440582360e4c36284050cd60bb4180c103003a04620b7c4c5006211ac0448301130e260c52b89e10eb2012c67087770f0211d433c85f70bca18b400b816f0ed12c463658dfb0a1a35543758b110835335e01b808119ae0212789c29116020db237bcc070ded30263c08c08990f11dc23a85ef09f6321a69ec5b31c4909e62668d3c819f033c13c4f0f835a2c2a786c2dd1d390a461bb837b052137b622e8dec9df31a543134c1d81d2307277ac45d09d93bce18c80b09ddf30b459b8db698fb0ca463e45a1836a1682774c43d0b4d3b9626385d49dc7035c32d4e79860a39aa727c3df1c9e0bb42538e789db30a1c31444e7898e139a767c5c709d50f1e1bb83c69d9b00c4049870d0e06375c27d86f70bde166275ec03117ca0e4473285ef004611dc6e7878902761c1c65c4eab89923aaa75ac65309cd3aae2e084e29d0b024c38587990e122b6425f8bf102b208847084e8384323762737c3e30cd539ae1dc84a71c9d39661948b1e9c972c043764e498ba231fa71ac6510c5121861698860843312fc3cc87970f361c2c56c870316aa056410c8cb89c43194422e83689c0f17246084e0586f20dec17a4a6d833e064c5364ded85a619441b64de5865230826eec0d30de6116c19483629ba7130c3a44db982ce18a43d2868707a5368630586249b17016c2464d738bfe35526b1c6c50d9a2f5c33585050a5a303c27c801f0911357e20282f29aab184456b4d4985a62eda69bc2d11d05348e0388090858b0b1419283629a2b17745a14ced8376115a055c04b19722dac09d82b3049202ac1b14ce58096358a2bbc54b0aed338e0a5854499c31c0438b8dac99830ddc1bc8416818b056c0dd8515018a115a63ec30306cd317e18182f2988b04041c34c1d806e306616e8e96981311dc603c5ef182d2fe62eb8d8d0376303a5f8cb7d17f232e25f2c30f1c952ec627d8c2497471a4c3764753897e351a0f9c1f3034e0f7c5d84071898a012c384870d15b21c0c05680af0ea601c25b1cb6304a52dfe66287c096c704b41274b1785ee062c76c4b05887a1bb256ec5df0cfe1bba530c31906c9254e75f8188915f159c33548759b42136a430c25b0606301a421c1cd182119fe3d2867f0c511ef627d8d368f4b18a431385e70c1502ae0e6831901551e160e6824c8ea7049421483210ea51dae18c830306c91ce632887378bc203ac27547358bfe19aa34dc1610a36151a33ec513162d196e3278e428c93193c31446438d7215bc377843f046519061c88ece8b3b1b5c37645998c9e176c1a3459385ea29345f24589897a351a2bfc1cd19d5048600681208a9f007c6aa453189822e62281c2d900721f74085808289a3066c24cc5b71ae5) (ReplayFast.packedGroup 6 0x3572134ca77154209a44f041278ca628d451c80eb05a6357203ec07105fe00c4093807d03322c9c04885ef0e1612e43cc8ccf1a6e089668d8aa280fb0b7417f82f7044a09d40188b27012217bc3858799097212fc6ec864b00fa34dc53b44b99a6e2a7a13ac2f705fe08940c9865104ea0b74262807d14a604043ee4275810e29da093c07104ea0664093427580e20bfc1808031164e02442f7870b10c209d2180ca390493010c1698c07164d049e03882ff0316064c0cf82490ca2049c4ef89e113ae02ac4f8412785fe0fb417b8031098a0c0456689b315422a444db89b513620b4c6d981268603131402582f700620c0402182d304b6305c2f784770efe2b640568b31039a0c645c18365124a0bb43198bea86031314025803114ee295c54f8b11051e2c345c18781039a11d40568ce509f62b6409d8797023638442d9858718f22b543764249946a28e45158a490157010c622407180e2092405582f7066a267452189990ca60c044f480e905ba13b2180c997133600c425c818b0336188455d407180e230740554071860202ac329824905ee00c42eb807114c217a44f886b30e46275c0d68e6b069e2072391c0910e121f1c4f986f9898e2fda359ca6101221c24398849f09420ee44eb87c71b5627cc1ea8d970f8117a653080910e1212b476189d70f8e3aac4f940718156092418082b305a6175c32987c90d6601c22ebc03108d6273422787d7164e024427d85ef0e1a166638185988603092417b85d70602010c1c882911cca2f9401185e90bde1814593818b031a066c75e811f13ae27c44a3850d1cde0a3a180c24901560c045308b270bde1922180c3350156092432985d7006211ac044804b0d6601c46b08b270f9209ac4c38d2280e3085c17b8335031606340cd8a71136626dc18080708d67071c310c5150b9e303c2ea45c18b822fd2038c9f100620ee4310870d0e061e0c6ea847704d6261c4c180708c4300c46db80910beb063453845d7806227342278b27012217bc3868be50e0628e413580730092002c3e088a7149606b40b98a2a89db0d9c1b6842d19ad115608081178346045a124c455049112e659387c9012209ac038424984922a1222ac739015509a6075803117f2363427d84b90d6611d2124c0ab183a0922127c45b1a290926055814d0492062c0dc89df0f922c9c15985ef04d62f9453b4249829a194c124826905661f2439b89de8493093c32982f70492115408083b91cd60f7c6d28c9d0946129c2b2834f069a0bcc20b84e9198209841c9866b0bc225fa22ac739080b2a441b1c19514a50926127865305ee0924548897b12fe065452983b9060339ac1ef8101094e15942b38563064e2cac1798213003a0996130812d1a85093e0a6865305ee099413482b30f92277c761824e84d30bdc12489df1d7a1f2470f8b2684cb0534018808904d20b4c761865305ee093c4ef826514ed093e075845b0bae36341b4824f16da13241938df684d3194c17b8031011209244ef8ebd14ee3b0c132ca53098a012c235826908ee1dfc3c48ad90e0e02b46ea816d04ca1be2134c26b04d21012124c0eb1d6105363298737146902ae055862104920b740a68ab91dde00c455d85f5031606bc0488a630e121f1c68d8abc829b00c4235814d031606b43eb809109f61c24385879908aa29bc3e38d1b159d053616e814d176e2c5c54f8301164d053616e82f700622edc1b1814d164e02443858799185a0c04550414d806e06340cd8a71136626dc08083b91cd60f7c64e8723094e1594193832505e60ed4130814d1a850d8e16e85f48493188412480aa84f3158c1dc4249849209e203ec037006203940ab836700fa0c6402480af0e2e1c2c3c0809108ea062c27d8bfe84f3021c542424985ba0bdc13c8037151e26ac4d781b901ca055c22d836300fa092400f805900ae10e439183b484f300c4235827901221f5c38584fb0f32115669e8e10860309ac453427985ba3a340c582dd05ee039413c8a91032a294c66483b907be008425382f284f303944bf897b05ba0bdc018830104f2112c22a8c01199109e67618a53097e0b741b28319064e09e470885b309d909e64bf897b0f321e5c3c08ad908ea32ac05784fb152601247818278860303944bf803705ee00c4325835506c237643cc878108ea13ec0af81190602008c31882ee8c4302ac3108a43148e0b74018844f164e02442f7870b0f3217dc3144621815608960438a34815702ac3108ab9044a098c52184bf0062266c4f489970f0e31ac670422581561884047821701de08945214787897e00c410c821d1c31089655c822513d11886047821701de0bdc6f6808f042e03bc3c38adf162e18845934b17831a066c5378ec315992b7e018846b044a298404887d70e1613ec3cc8c2d1c2227c42d980b694c306340cd89d71d8627c2112c4bf05ee00c474182190c9638443598477043a02443e4870b04d609d210ec21d044a33923c3c08f042e03bc3c380310316071c59380910e1a1c2c38187991ce91e1e40e844f831a066c5158ec31491049e23b85ef0086321c14a8259089d02ae055812715721e1c521444f82962984227836c94c304ec1228a6116891e1e25f804305a6098c018899b13d2265c6048ce0824f02ac0938a848d671dfc3c48ad90e0e1aca093c0ab1572049c52146eb8a5e))) (q (q (ReplayFast.packedGroup 6 0x35642488d2d1345113e01e86670cc20de41bb8831105e113c4cc86cf07ee20e2108c955007a0842499c3071ae9229e1d183a706f20df40c08d391d9108460e2821090fb0c0c14848778c0e1bfa148c2d1052112e625c897a90c30dec1be8853808a00923f7c5191e1512e625c8d0f137112e64c783a3074e163c25c820f0fde03243f647ef819e0dec1be896b10a61fbc03080270049214e4aa881b8b7200a40b947ef8b7205cc49944b9931e033c4a1898f0fde26cc25c84bb1ada0dec1be8061004a00f44aa44b986f60df425c849100c2009402289a28973033c2a585b909760dec1be8e1b00c2148c0128045007a24ec499846b1b6e0224384870b0f221d243cc84b90b2d1fbe1bc828e8fbb0dec1be8c4e8faf0dec1be8037189d1f461bc83771032205c1f7881a8f431574764478798a2127c1dc40b9831a1cc405c801319bd0f8e08083e31dfd1e161018e588eeb0a1c33f47599b6a35aa3abc22d19521d4e3c8873e849f0ca4182824e871b3bf42cb41098a5a0422149c38d0c0a0a4a3a2c555076a0cb406147238dda31fc36a866a88e717bc2394705865239e237fc0450a32120237bc18d14cd1b36021830f05a60e4408f80231cc91b16169860717c91ace01e844e8ccb36ec3cc87048213042465d46638d721b92224c4490e1917de35c85f58da21b922f8c6511de917a62dc81728baf1b2437745c58ca21bba2ccc1011dfd093e2ae81b5049d16361818ddc8a4f00ec707450180762d6a276c19308c105ce2a881d3031a022426081730122004c384870b0f223b443cc859b097318d47294461805e382a227c3131e090a4601c829088931e0c23c44258b7616d45064413833617d21fec97b12fe0ed2139c6c504e50f3e4298854877b1a5432e86651b410e6e18282ee8587198c16143739b5e024a02bc0571466066452042c18722010c160436b86d6064c0cf8a7086d7298c0ca8aba847f08fc531819914a5061e69c81868697104c08e414781d6051a191c1d10fde3932180c3010332067c5484301950a066c55d42c188ee11d42f784fb1e2d0a760ad828084eb14543e8427180b637a2134c67909fa1d12127c3df1cf509263298ee4809f099c02741d98aba07041ef8df9030e1b14366802302122f1417941d5832a1f1a0b8cc0518d9053626384e280a70f040258b31015a0a7c02941478372093a093c5570376171202bc19b033e28c2006cf0d0019013e14e85e50581003600682d30086015c37b400d80ae013c0068ecd0ca600c40498dd70e1213ec39c89df024e27c468489f30986131c68e41279c7618844f9818b035e1f1c4eb40718b8e131c58d405999fe07646a54053824a10a43ab400d809e015c018808f001a03bc02989ed13be024c25f8b391dde1c243868dd70b722b643c189f303aa11dc33c85270a5e2192029c03108d6023c0448bf116fa012c09d87110e121c346eb877515b21c0c3c184fb1baa11dc15983c10cf2014c742813d153e26b44d482b704da099c09386f11d5e13c418c836b06ce10fc02c80710ad6207420781cb157205ac1fe86a5084a1c82038c9a9135a14043d083230ec901660c581990236102455c405392f22a3c4be8e2a801b00c419a805913da024c384870b1bae1e640a6800d13e2364c4f98b0d1e31003619a814d1bae13ec01880930e221d3c4f082170376056c08d837f00e20034029805104e2051c43b416d84be0bd20a6cdd709f600c404987110e9e12fc59c87530c96278410b846f031615c44f8858d02b6046c1bf807115aa0034029805104e2051c1598db910fa10540624059806211ac0448b7d009601646b081270e1a1c0c6ea82b308de119c56e40718e161e643848ad900e1049e6eb803116fa1c343c184770cf22fc43818dd507821c2456c804b08d602243258753153e26b426282b704ce17c459880ad0de20c8c09284f107361c841b987bf02e218bc3a4405996fa0164018870d0f0611dc2f787031baa01f6159862880e312fc708858d015a16cc56a878480b300c45f88b7d0e1a1c0c6ea83c10f0611dc3848ad91bae012c23580890c961d4c54f89ad1352131415b8267166202b43788323024a13c40b68d4a809f015c4e68059009e00c404b870d0f0611d427d84770bde1662027c03100b2025c386878308ea13ec23b85ef0e161c0c4e68a47009e28d43cc85f700e2292425e8d6c80e31e646678a4b0b7e0d1a027c9cd148e00c402c80970e1a1e0c23a84fb0e161e6403e8127042e00c404b870d0e0625744b08335037601c4159835906960d5c58a807510362054027804d077a1122038c3050062025c38587990bee11bc038407d948e00c402c80970e161e64386878308ea13ec03e81279492364c6998a4a80fb06ec45b405980b205340cc844f148501660188a4701261c2c3cc85f71bae13ec0c5896312be11bc02c8a430332064c0cf8a351456292414783e50aba04141438071818a11846dc4059889e28d46f786fe80af01c417f82f700fa194c093803701d20b74572836706da3be4042805900ae10b41e78f13130a3002093c07105fe00c419a812703320c0459385ef10c21d64048412780fa01c417f81270492194c39b8a76824f01f4329807105fe0bdc0cf812704d20b4c17b8269008600c460b85ef08ee1dfc3c48ad90e0e09d44be897913be13146d6427581d6) (ReplayFast.packedGroup 6 0x1bd427886a495ef115c4f480a11486012c25f81a509a6305c06f8491005a300c3c08bc109f6056c01e8c249413040411f445788ae3c3455244579a362af426981fb148612fc3268457150a076c7298d571411115e22b8abb189a30ec5528c1f01b22bda626cc4d188a286a626c4571576134c0fd808f001a2bdc5524c4b8c9a2a9222bc1bb00b6115c32287cf0832269257bc3351436134c0fd8a43133215ac02d81391d3a10641b582b31bc6193457b4c4581b2307a621c4bf0096356c70c4c3d81be06dc01e8c3c9877124404389e897272aec5c98abc985718245214c17954a2ae400183391485210e3298ee31486012c2638ee51576305c0758a851ad61c2456c8cc3157a171c27184c5093e210c0564c1780963b3c5f78abd150a330c56d8d6a981b130c0458ad90e92003c661446588ca3232604c54b1ad616dc754870896e7065426281d116e61c246b48001000a33625c4c20507ca2e22603c301161a0daa5ffc0cd18992fe61688e9c97ef016c16c860716ce2ee45a3849d18952fd602d800897e303640b28e8e90c31e64430879697cf00ac15e807297c303240014bc589b6353c65c4bbd820618025cbc6b916df119c3288c8296db00b4381878318de37525b1c0291d092d6e12d8043098e12a435a8c6d13fb04044fe802500c630aa5a2c4c70fa52c6e27d847a95d300f45744a33808a28ca58bc4c514112c560e88d209623132c72249b18b9e12b428a89b09613131c7224b03807601fa57cc01b18a92bbe1848be095cb1b442cb4ae1839a062c1254adf85f62a8256ec43305e52b5621c8332950710e409b44498062112404b4a61806231d423c4a4182ca039c04285dd09d6186c740421b843602ba519c519143128c628a85cf1361283605e80c100320ab40a58b6f186d26c62ae81af0b092606769819b1a0a1ebc000893d8e2635a249dc30d16950f8e2b383e29273069465a4937925206ec3228ad508ad24d600180f09247158c6e4486395b21e5c05a48618e662b64191485b806211ac044854d0e92212638487dc9083070c581483f8f8200645a7483d832a2d5241cc22f07e61262418c029012d20be12d8ef6902f0364584481180860e4414c47f5817e10e405e47ef899e30323eec19501211f460c982fd012d1e8601f8d7e8f1317443f3473b80962f9a383c14b03fa3214608437b86f60de418182ec8cd301843a146458376056c6524117806e045a1bec37906fa07bc0d18180822f0ddc1be8157022d14061bb837d15c112e625f8b308673124419c8e1487eb0af457c43ef86f60df4424435783521e82113c16518c107de04c837706fa07dc4a1822712aa00d40db8aee844f07dc4a18099010e0fd44d1803109a607dc4a181fb12be12fc1d283a3131e0c7c25c809307de1c4438487cd15b202bc05880490666193426e8e050c5620c42c8864483f7033c00141f7897a19a44aa83f51346089c04c8491001a034c0fb818b1b3a1c2c3cc8e1906ae07ec11b89b90b6a24a44d943578cd225541fa89a3044e0264248800d04db034c3f6422789a6263c001850112be1c2425f831f0e7507de334895507ea268c248809906f20df400681f7044e25aa0fbc3f5134619a44aa8491001a02640fb89850de60de41bb845b061e105a0fbc3f5134619a44aa8491001a00b404c837906ee07dc049870d0f0611dc136899908b60c1420b426d86ee064c40b87d1102609b41ab88108cd319a44c787070c12257a383c0990cd2263c06f83f5134612fc02587dd0efe1e243c18ad90e0e1e6c0568df51c32073409d85b318751f7604c83f513462f0427d81b718d119a61fa89a3005a1244269837b06ee0cd4001895f097e012c18f80af0e2e1c643c0870308ee37542f782b3057a2a0c4c2450192aa2df425cc2f70521113e24f8c1087eb011404c815b0fdd089e0f7818083ef0dec1bc82f706520bb204cc4d303ee0cd404c800313462184030809992be026418f81f6813302640fb833505220bdc4aa897b12be193411343ef8f321e5c3858ad90fe9089e25f82270fea02c4388870b0ebe1e641a2822309b9089e38b871d15b21c2c3af8797012a0d1411384dc84231b6437240998fba0264186821081330264108c1f7066a113c148409983ee34b41fa84b904220cd41d1839d08d20e9417082f71332026415e898481330de41bb883d107e0fbc04c4211866a0e8c1ce8469074a0b84334866106ee24d449b8939088608443058862897307dc19a84d301ea113e0fb83351a5a134c00189a287eb34b44d181f7066a134c001830b05230e941d1837b06f20ccc176409986f20ddc49183f501322102108c84104da216a0fbc98f097225ec4af84bf0422113c0e8818d134220e40fb882f1b3a024449d8001000a2d4466c893c83ef0bdc1bd83790522016c0fb82ed0a020c644c080b115b636720fbc2f706f60de401780910e1207dc176493f8f32369c3cb48398422113c0c68095105e12fc0e8870915b202b4024803716b520c63e089b8905f113c0e88211031a1c2425f8ad9015a01243e389a10f8224fa227c96b0fae0844453818b105e1c2456c89430096268466181cd089d20be0c58b551285113e1bc837d12d62e5c4dc421192aa084422788a712d5113e0d5896a842308444aa83a3074e05ac105844e8fbb00d43ee444f83a226cc22780db1286)) (q (ReplayFast.packedGroup 6 0x3962608e5a80ef01dc55c80e501ce057606a865a81cf01dc55c80e50996057472280e682bb01dc55c80e501d3132c25780cb1c79039e55d8a8501ca01dc55c8a1b0602039c06889e91ad61c24387879115e201dc55c80e50c9e176c6878e1b157a148c260854b0b6e12642fb859681cf01dc32d8ab881cb039c03b8ab901ca12bc50d8a4301d227a40ae8843154905760ad8077157212ac55b84af143612b407489e9133a266461a8e3f0a5a146c28b87170e16026c6ce8a9903160dac6b98ca081d301dc5208ab881cf03945218077157212742568abb150a12bc50d84ab156e0c046ce87091a062af4262807715722b6424f80e7039a01c2073c1591a3627a2072ca4300ee2ae40ef8a1b01d22a940728abd0986039c54281db02ba2bfc11a415d860228c411f40e794362a9455e8077157209ac03b8ab90bba130c045899d133211ac01880e71b3a026c049818b15320bdc52089e90096145c38b815d0c56129c31887690f2a152c5318abb021234420aec25b05e624942198b5a81cf01dc55c85dd192627a40738e7c81cb077c50d8a4301d22a9403b8ab91c2e0a5c54280e713d2057455b8c9300ee2ae42e384c9133a26646ce80e516fa062c2ab82f71bc62cf42c28bc904b61a04282866b1a22301214bc0771572385c0ef80e9042e372a11ac0771572367413540e980ee2ae40748abd0992171c3b140e983be286c52180e9046a27a2135ca33156d08d60258077157208d40758a8519861c5c3858d6b04922aea11ac0771572078e2ed8e7c81d301dc55c85db00ee2ae40748bac83bf290c03b8ab91b0e27a40ae8ab703be2a940f18abd0b8e1f042978e9b0032008411a826b02761512135c5170e321c0c03b8ab90b8e0534297802d0096131c62485450c36044c0378297057a2a6211ac0771a122ae20f1c0771572361c4f48a430096131c0f184e501c22a1411a826b157630cc33d426b80ee2c2455c423580ee2ae426381e309ca03845428d8713d2057455b82350a2a2aea11ac4fb0096330c38b87ab098611ac03b8ab9098e022c4ce89990a9619ec2db87690af2148c3158191090e146c28484a914c6184445741e380ee176c55c41df80ee2ba455c415d80ee28cc55c40e5980e367203bc077156e077c4f4803b169e2aec0728a850b7601dc55b81df13d2016c4ce89991a362af425d82351436057413584890a460e3c52180cf154a078c3c88ca9039a2c7c28f870b0f32193405a451f83be27a40678999133a01dc55b80e502ba016c01d80951bc62dc441741e383be27a40728a8500ee2adc68d8abd097608d450d8999133a0574135805b0912148c1c78a43019e078a1c7cd1d0cf61c246c0426b893a133c67a8a4309f6260211ac0771a5a2ada0ffc7d90161077e03b8ab71a5a077c5218d0f157a07fc55d854b01ca2a142dc84bb1c3614cc291866900ce134c4ce899914361d641808d6b1812192c384870f01ee1e4457886130b2e15ec36886b90f25077e03b8ab716a201dc55b80e5150a2aec0ef8abd046a127c2598a1b060226840e68e06846b01dc55b80e5150a077c55e826b099a26744cc856118a5077e0258cc30e2e1c2c6b581de81cb01dc55b80e503bf34b450d40e581ca27a40ff8abb071e2af42da854b0976077c531836b107a1c2438587910f8e1e645218e55046a312a136c1ef04d9090e6538c9d04c2322a11ac0d31d4d077e03b80a1156d03964cc80e50272298a072c05b00ee2adc1c781ff15762af42da82351436059458180e50a4e290c0ef87c703c71c240f1423580b62af42598939102e03646df8bff14c608d41218a4303ca20d222bc7070a890e3e03b8ab7051f056c28c86ea84d700643e0425781ca38320ffc07716a22ada0f1c09510ee378a0efcb5101420daa0aec03b0316282411f830119f222945a9851f051e057408f843518020a0a050c04502b61464612407783be028450d84bd03c61e643858d9d00ee08fa0f1c1df150a115c4f4849109a6305c0508a1b001a333c6878abc80ef115c4f484910142286c0ef8a851ada2aec2ae84d3182e0034030802d133a26640c58a0900ee2c2c3aa8abd0b72333c7568b390f321e6c2f787810e062f0427d81ff153209ac64e80751aaa04ec08d81090e86150c3358613071e04da0efc4d308ae27a460b84910142286c611800c81430284531808d08ae27a4248802d08d6266c4cb86a5150a255c37a87990f2e1e6c3c08ad90efa1c0c5e08477148632e46ea84fb0096310c6f8813b07820a7c0f181df0eee1c8400b85e504ce095a4abc6a5150a16cc269845713d2305c06f846702b62d5a3bec4d308ae27a43048c168eef03e401e89568deb115c3bb89e88d4b134c22b89e9182e028453186a51856153e0e88c4281430284542854f0d4b16e42dd8b928a9f06ac22b89e901422a142698c170922153c0648a430d4a38422a7c45713d2028454284910a9e38446678a430efa2af22a7c45713d2028454284d3182e12444ce89990f321e6c3c08703178213ec3528a43007a04045ee87670a9e046424e83cb1d8d1a963cb8ad908ae27a40258c43198607345c08abc814305ac269845713d2305c248802d08d6266c4cb80df014206945218c67011612fc0258a9915ee16cc26c8c431ace1e643cb879b024a1e0456c8703178211dc057807308520adc15f82670e42) (ReplayFast.packedGroup 6 0x197433c858710ba0d9c2b78ab086cf238c48f881d084e246a19bc1a110d61a0c13e810f04b201dc3fd81130cba0d9c17e833b066e226c371858710ba28942b788b11052091403d864f01ed226e48b83f911bd0d9e158811303421a0c087863110d601dc32e86790ff621bc217841f1112231c1b388bb0dc61ad631c88c086cf231c2c88366856301dc087868310d606841e586b505611fee46488d507f222d2369c66f0cea246a1b3c8c5118e230c34f87fb0d3109f6087827d02260d9c36f86e30b0d0d9e13e886b0d061b4c31885d106cd1b4e13e886f085e21ac12c81130b66161c57e82450dbe1b4a1b3c90b119e18e4482427d84fa1b7c370837710de0eb45ae8683085e21ac31882590da60d9a446c91d11a618e448a46d382be2c7c07a84af029916ae44688e511c2164436988010fc6365458788dd0512228a1b3c10f102a20ac31c882484fb057c13e428d853e1a341e18b230fbe1dbc599876507b2078434f427d879621ac12c81a1051a0b8413e828505d90a361bb886f075a2d7408888b9021e042c341842f083e21ac318825903420a344ba83670a5e16aa1b3c3cb0226043c48886e50c920d9c40e88ef11fa242c479889a91df1a344a4890711b623d44498901119e23bc4558d9507860dc4238829f0fbe1d940eb81e1149d25262c88891111e2254238889b8ade252240ec9091136164448f436786ce27bc5628acb0006124407a881c86cf0d9c4f9801509222b3a479c8fd11e611c448949758dc618a2146c3cb022624443438e711a3e029c04f849f094212bc07a846512ea1b8c1464975802a1b9242ec8db10ba242245cc10f1171255e2db85b514f1253e410880f0b2220aa4a4ca890b722afa213c6990ff6109a45cc1a110de10bc595468390de10bc0d0818b16561a0c12385d112711aa60af82e08d07062c437842f10d6068408983cb02b62cac34189f90b0e1df445c4683834221bc217825902b621ac34186a9163e057c4a44939927201dc4a5c19d032e294a4a4c18b1656044c2c380f5058624e603b8a91031e29c2488c4831a3e2d2a476c07b0c4921b6476886d1512063c53348ed956a297c0c88a808d531a0c318864f0dc91a0e1e589a5176a0f2c4d2868303421b3c3548be290db06740cb8a4e8587062c161886c917b274c4e0819313cd16b624e849f0b5922e65b489a490df09641e5835290d709641e5842d06a50e56217820e847708ec1ca485d87f222ea35acba91ce1096632882588cbb22e446c83f911f5096612c86870cba0ddc3148451050d12161818ba886cf23b4478856f11dd0a361cb83770c52189c49c85ff090a1ad212cc3cb072e0b4c77c81a10796042c1cb811106ee2c0442e8259051a38d212cc25906ce0a54156893890bb0f2c1cb835106b62ea21cac42f07291ad627c86b70cd518c63498431078d15ce2168695055e0f1a1cac20b030f061c0c042b1922223741fc88bc854b0aac15841a1885606841e583970cba0f1c12f82a486a7056c23442a587960ddc66282a485630ac415242c38aea15cc43541a1879610ac0ad846904b60c0c0d082c3064a17ca0d0c3cb0856056c234825b021e0d4c35a8289034221bc3718395042631f405982a4872b06842e4886e83430f2c215815b08d20e54087835306ee0f1c192885d184218c40d0486f822610ac0ad83cb08d2043c1a9817f10de303c3be8b7718420ca4109486f8d260e5436786510dc91ad6234830318250d4e1a983cb0856056c234825b06060c942f986b517d50d4e1e5842b02b611a412d813b078e0b0c5f5810f17062c2c181849f094e158c49282a50f420d4c194804910de25242d989bb12c62e544bf49498d26197436786e490df21bc4a4894f033a252a437c86f132a06644bb486f8336067c4ba46b587620e541bb8b0b0d6a159443782a50cd60a341588ad690df129c15282ad1249207e43688210ade207a436c82910da15c4437493d944e0bf4559485d8856096c11d821302fa017c42e4939850639c2152c1111b310a8615282a08f9300b426187c901221c34381870915b238a2457c05b1639086601482188f5f24f43d747f983b6152c25f85bb0e2e1e643d980b10ff202d23f8c4ff09fa1fc20ffc4bf01161d0439f8dbb15b207fa452c54b19ed210e25587d2906b000c07946898a5e1a24608431b8ba6056c18d468983fa1a2233dc04b0cf5152625787d2815b022c56c8749015a15246e248178e3e35e23f7cd6b03362f32344ccb319c518060ed8b1680a72b64381805316d50a8615080248533011c12d8c21060617cc25086310c023804335868905311e4e2df85570a5e1f046088e2d00c62c4a3bec4a11aed1dde015806e8ec729cc0ed8a2a8a431484241475987520e7c1704755897e21846164743838624ea093c515024d1c863c08d0a8e0f340c3848d6a8deb063437a41738b7200c40b946f58f8e1c2470e46a58992138a340c49f0bef34a462945e58fba0654717458585462a0a21dc43b18f5147e25184a50d6d020602d803b18ca020429d86191b1514166678d5719851196001826b160d101e0df80f4871f330c6ab8e5285af00ec041c05b01050b162ef8464852f0c0c16241eb808607aa149c515080d04e659087ee822f045c09c426b81962f8211fc1010ea908d616b82928213159408441df84b6317a073c1f71355))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c176842d082d05de018846b0bde023c0448d9d0e121c34398878308f213ec0218bb71d82294c1b38a910a9a0f44577892507aa0f6c151817701f20b941b0814f07f90f4631587490982342454943679d82294c1c88bb700861cc44bd897f095a071c76e85c1023e0f44549801f01f21f1c66e8a35039a132c1b380c287ff05bc17d8a7705fa01dc263852d090e18645db416f8bde0bec53b897912fa0cd454786071516000c1ff8a3502de277a1ffc2fb14ee00e40478335106a0b6474b416f897e00c417d849102dd0f8631983e115dd0f660818043038e0e44286811e853f0f7c1798261053d0f0e529879707860f1e68d8a9287872b6465743bd893a029a1d8c49100962db438c8df0874f1fd41074377895e2d121b8c08b1ba50d9e021882e86c3046408e83910395038e073898f04d61cdc4c78ee3098e0d844c7826b0baa0e941d1839d074e257c1fe89b301c625543838d6b13721c2429786f90b8e2b6424f8d0d0b51038e07184af09cd0d864a1836110fa263a1b0c3610cc2263c13582dd0f490d8651980e685c313ec71f42c38a9616d463942ad95b61cea152c18d03a2203a064c0c915f50a863f28b7c84fb16dc65440a5837a0292135c64f01cd086e18f84c5043509662488e76830b0ddc3224129812a2cdc75d411189220ab2085c04b188d017e094805f030a0444089810b0722096412fc6970a7d0966343840907fe0ddc12f83c7085a2934178860b048f12843198c52847729f44ab8a7a839f00c459784788343158c2cc41858dc604a4226845d079606141e383910d523be20c2c12908120ffc16140bf817e287203dc0f5056203b202fc11300bd01e601f809e80bf04a4204840b07fe0f2c088810b0722017c03c80a70942061403d8258830b04a4088805f09020e441af83bd04d501ee03d82a080f30614094811112b2042c20483ff089a0b8202fc07902221204094810b030a102420583ff07960ddc04f81a112b2017c50f8823032228120d0c1a1022204a4204840b013e061450741a18252102c03c840d048e068202fcb2b0b3208ec2aa84a300bd01e6088848102520e440858185039e102420583ff07962894053849f0b3201e4563426b8252112c1af8361078e0a943114079814e12bc250809f048a04ec1358aa1136e2a445668a71149200cc0e8827d00f227c213ec4bf0922339203cc07904f90d4e01a809e866f104c2024185830a04a41e5811102160e4419b807b06be0a8219bc48108120ffc12f83bd089a0f1a0c2c1cf0252102420583ff087e0f2c09d83370b66091c0c2811102160e44240836703360d4c595842f04be0ff21b3c82306ce00bc54e4367904602443878bcb15150d4e0cd8404866f04a4205840d034206160e7812908120ffc0c28ac7090211ec00e8e94830b073c094840b1046061421781cf025210241ff89b7078e0b0e08882c2830b102420583ff066e06140c084a71b450cde538818d08be2a42170c25f078d0b0e085825e856312bc05342ad897e2f12146c0031555097e146825f055a0bb2150c2a105c10aa656f8a24853f16641f18c8a851b097c012425984b2189213ec2f1085a0aa212cc57305e1078601a8e02839f1744094840b081a044c2c340bf8dee2a2202fc05f017d0686161881e817f0ea41d882a9017d05262488ed6825309641e5812907520d4a094c10f0d0621bc217841f10d618c40d083cb0252269437081490dbe223408981e10cae16ac0e7866f112223f447b87c50512200445487e3161d078647a866f120d052612c81290dc209f4087868310de10bc1d6886b0c6206841bb814916ba07840af8b1f01d90a162d686a483c3253c2ca881882931a0c087863110d604a436f888c8253044c0d0863110de10bc341810f07960ac468f81290292237444a891311ee243c48085910da6109a0a4c1130d06043c0a481cf8cda19e447c41498226068412c863110de107c2178683117209f408782b1025221ac1e58d1f066e0d9c31f8149050a0c5a0a4c1130292073c14681e111310a36089829f11b20a3447d429f83c2238448d86a30f8a15bc3ff87b70d79078634c84270fbe238c599869e839f247447e88e5123e2274459868b0d320f0c2b783710d460a7c3ef87e90ede1d943dd85bd039e0f620a4c1130b0e207432e829f0292164448e88fd11ca1a2c34c83c30ade0dc43ef876503ae078452841498226224444c888f0d3211c43f087a3029119764598591110d18fe0d0863110de10bc341810f0252091440c894f104e1656213882a86cf23d446d8909121619e431c89050c7e240c30d8366851b23e414688a886cf224c48388ab051a242a19bc8cb1116232446b88d1119e19e42c8842711a504a61e582b11a3e043c341886f085e107c435863104b2068408986e3066e04a4465888b11ae234c468867906ce228459187df16661a7c2ca853d11990d9e142875900f62052094c3cb1a3e04a44898639121904a620f83370ce604a448a88df112e246414688ad050a1d6403d8824851b1a8c1b8828c82530cdc094863911c904a6339841f06e218e448e889d0d160d9c459829f07862c8c3ef8765025214f447f4367850a1d6403d882a866f247c46a8639122d0ac613e810f0d0621bc217886b0c6209640d082b100ee1fec19b83670dc619745d48dfc8cbb1ad446343678226) (q (ReplayFast.packedGroup 6 0x79e248846b0056012c04585b51b26310c3cc879b03ce07a43c08703178211dc6ea84fd057e0adc1338d4c817b0e9c05e473f8e821cfc3998ad91b81208e0058cbc90430bec1b9481f80b61d3240ecd691a061c220a2c3c102891d463a887b890331f1c6f5481585fe01da401c5b50a962f5472a480182ca36c23ffc19713fd16ae0ed85aa8ff704040d18ca28cbf2ebc66345698fba35a4529439383ca1a7214fc3b9053e0f8c2b1851b0cbe0e4c2b48101035a047a2c6c10100490e6e1f0850682d3056c0b442cf93ae065445e429788b6096c1948e570b1a0a5c1cd82cf094a30da3f5c5ef10211fa60cf80768fc3056c32046e3872206e46e742898316057c14486e3156a3a8452f46e382be0cfc32080be851314645b087e1168e0a2437147e78c0a2f1a3f2c19900ed1f8e72380768fc314640af811a8fbf055c32047db9dda01da3e2c6c117e511ce0e384728b63096c1f08eed177a00922bbc5b50aed05a628c816885170a2c2d847618ec227823ddc3b900ed07ce0f98a6a89f3040c628849f09f11ede2338c808f5b034c49b47a39b763ae23c9c5bb03363ada3c7c52315c9081e2e9820687ff1b2c1ff4789862e21521e7c317079d1cd639a8a488edf152c2da8bd31ca91d860678a38851b0a3451f41bd837a24ea3abcb9114710a4e5c380c5824e0a4c59f80c48e7b0be403b47378f1e2e4239ac003158d11ce16984728e4300b475640b3807e06ac080825b187e2e44012849f01662c2a383c4b3158d16762ce89ea816f02dc03b41e1861a078237bc1b100ed167652280cf1555148651c81fb15391146228859c8907302c2418521184d1b8609d86e08dc7006c69d46e189f60dd2369c5c910410efe6828523077d1b360ce8191139d0f2e1ba8bdd0796269235fc08d1a891af609d83748227057c57c8b608013181c16c80091d1e2d1c0898cd48d6b0b6477380f31d191aa618c8e6088e72f9423986cc8d4b1eac34c46a3806a06ac080815f0f9e328a34fc439164a0cca34ecc5918511a662a585b50af51a2618981c316951a1e01e81c519f51a162d68afc8d07151c1f585448ce7153452946718202214a337c1a3165519b60f284c3032a32f220fc12b1be50fae3428bde85af09c474083eb083e186429d82d68cbb07146ba855d030511e6016847885cf2aa40018a3c8307040401e8183047e084c17381348cb3355c300465787521b62234c469031a2cd2234cb4114a5100e17a840305dd104620884688c7f17441034633847230d22ccc19b0b3118c60178cbc89cb076c2724111805a04421c2c26307090d561ae83548c4b1a5447684128c472ebc31444218fd61a721c2c67107090eee03b8de31bbe37f21c2c3bb07090a8e1518e9087af1a8c21083f307ad182e1518ad4888f10841f984468bf719cc35f43c783820f1a2fcc5ff191d17b630387ac8b8b131c24545c18b7e1f6a1bac03d1de101661ba805883670b7c0d945bd805a38aa1abc5b70ead07661ab81d883eb13040fa450380b6140a2d6c00301e916ae0f28a5286ab0d541774415882a357a2ccc1db197911ee2dd847a8a3b00c417e8c5b0125142e02d848889cf155c28e850b09cd16566658bbe8adf00b42488b3a8ab3006400d852d09f2128c2444245885a0d441228ba4848309045d2448f998a123a2aacd2b1a310abe34a82af0769143601782ff0125139e2b08bd889cb152c25f808b0b761fe46dd86370c6a02c4243c60f0b3511ee25f886109b909d6256827488e30bf403b44658a2e0c7c2628d008897110c0cc873c884f17e432c85fa883f00ec50c44138d2e1512206c4a3093e1392205c8e91ca910266878792880b14542e880b687ff117c64143fd82b614646304373897e0dca1e8c5d90b890f1e2ec87e6878712742518788876336bc04d43678d2e1a542434361896215642ad8c0b08f6147419e434b8ba6155c344433d8946129c5eb86110bda0084245433b87420e7c10942ed86960462174c4b5014d0b963c987c1099a0ba2163c1af0aba2e0c11f821282f301147288c3082ef012c25f802d09220cf20b8c7990f3604040d5803d0e4104be0f285eb0aa205e208ac6071dd900ce09582f7141e00cc03b82f914ee04bc0b88a8f022a2a2c70a833508ca28d4097879715b22bac000804b13be1e5c3cc87811aea00fc23a84fb02be3bc452989390f8e0f1a08ac03300ee0be453b825b0256283c01f82f71696181c08a848282e300fc15881ab095e096c0bb8171094a1f4a0bbc4af0c9e1f4c2ed86f9094a1b9463c8be2825f0cd41bb812f170a2a2a097c465025e05be16c8e9c825f277c54780f509222bec54540338256283c0978a7702de28d43a18a8b02ee277c0198377151d00ce15e803309220ec419d8e7682ef0bdc0958a0f02de28d40d8876103c22a3c54883c70b6a0f0c75d416f866a05bc0018743151505be25780cb108104be0958a0f05ee096c01f816f100604ba0b7c3351dda05bc01f846503862edc2a982c700f504be0bb83db07fa096c01f812f03863c020bbc25b007e0bcc25081c3014d05be3038a8a82570bf403b82fb14ee3bb417d8a7702de04ac6988a8a82570ffc17e807705f629dc1f0897b12fe04ac342873482570bdc17e807705f629dc0b7812b1d82294a095c1770316096c4bd897f02d60cdc0218bb707223b7408f812b0536) (ReplayFast.packedGroup 6 0x1de203dc00300fa291c2618215151e16dc0ed83bd04f60c7c058871b171e1ed4734827d00ee148c18a85530386082401f807a8413070c104849d0a150ef603e8003148e085454781db0b6e130c045854b08d62a7c1de89ed0b5a35e415e87170e361da43da859b0c6a0c7c42c88470c1620da1dec00304f600d45238a8f03b616dc26186010e362e3c3da8e6904fa01dc29181c3061a0ef4285429b99e60dd213dca8f0006291c2618a23106a109c40f89ec842b01f40018a470986022c2a5846b0076103c10a8bf113da012c18f80af0e2e1da43158003135e039c5d58be30866033414d85fa826305942ef82c50496094c2298c01188209ec09882d4842b2a7c62289ed0006291c02582bd0986152c23580e70cae29bc2f581e50f2a1c6438d87030f6a1ddc09d81b7186a0854291873d0b3e18d436d46578bbe27b40258a9f057a06940d8873d0a2e0c7c38e87190ebe1c0c1a08777087e04ec126440f80fa197c51180310006291c261808b0a9611ac20789ed009619b453785170e2e1c2c3b48df30c560bf43f1440f881e195c6ce465f9446000c5238a9f01361c2456c851713da01f40018a4714462a7c04d86578e12075408b8a6e8c4f177c1a342eb805a1c8424882eb1ced140e16c85031715183e56c86008bf71c94313421588be177c0668c8300aa2e8c361867f0cae1d6410a42c982be0b22218c6ef08621b922fac835103d16c626184268b0b19341d845778c0e1f6a01dcd2d0075156602582bd0e7a086a01dc03b01ce0b8a01dc381007514e62da85b915210e06628849d0dfe3a7430c8b64849b1bb463f843d049900ee01d807d097614e41fe80f7070228942a585590f2e3aea2accad90f223a9c2a7438187fa00ec29c864d0701109e0148740870303dc01d807d097613741d887990e161eac439838100ee11142ac438187da0e0442f842707222a82213c42714ee35ac4f044279012201c3d1846f008e181c4388481084e13ec3e185770fee1a842fd4559944a27c417e8b7c8a9f283c4e28d7913ed14e601d807d0b6a16e41fe8a9085c712c417144a99c362e7c58f427f8dde10ec376403b9a5a01f425483fd16a2288c5478a9f005e0bec566854b033616dc1cc8d6918e613ec38486b90f2209fc01d805b19ea2d1c24e8b650912148c30c8083098214f42fa859685db016c299865f0a7a359213fca8f144600bc6b4870f171e1c2456c82fb073213ec2db819b01ce27b407b82bd1af2291c26780610fda36243fa81cd1cd208b403b813b008a09fc08e82ed1c360e242c2883a89532fec1fe84a900f9149e760807689532fdc25444f58cd2016c66485190c322d1a254ca8f159a288c4f68d6b0e1e2bc44108ed2881f067c0ca80770fbe29ba1f5c0470b610e6e148839a8787133c70d86690a7214ec2f383c30d050e662a5819b0b6e0e62197c17d0049048609d8120837b054463f41778c1e32a20a8c6d50dd9026628385ae80fb2acc04c8acf00fa039c0a88ac90006292c62289f302ee2f040a9c4fb18c5054625983eb149617b4551808113e60af432686db037a1cf2040c4b301b20202066c1530a6630d203ec099159e01f44f983fd1592000c19c8a4a80fb2b3c04c8a2700b619340a88ac9019a292c0b282270fe613ec55182fb1c4601f40e741518c9a00ec5fb85271546292c71182b30e59033600180cd1b121fb4590899f06620cbc0a8409981322aca05bc65d14e502662078099016e18fc07a8afc881f026405b8acf09522a4c5648ad1149616ec20789f3005a12440bb8bc10a9e359c27d86bd14e5103e02d840f08322a8a254cd2d016d103e2dd864d063e3aec23d879d14e61d7c2d186f68133000c5648acf016e02641f5c4b3099e32b416580610916184470d83eb0a76180c1e1c6ab0a721b9435784f5095102de5598acf01322a4c5138559149603cc2078ad116a22b241e189f3092205dc5e0821916c6384427d893d0b6602da1e1ca2717ea2a8c32682fb07862152040cbb9010233d2207c4bf0b76066c2078ac90062214e3268eb6881f12fc326840e8ab32a4c5138003159212f4326840f16a22b42207c5bb03360ec475b8aa300522fdc4f943c38ba20c5c2ac83c30d96103c377407d8bde01f22acc3670a162d9429686130c221b24377844d08b2214a171c5d116a614445a785fd0c060b8c12f85590cd521760af8c64893714b4334861116421b246b2844d0a721b9c24086d51815085610a849a90af06c4351482189f6339a3e2c1cd162d1c8601684911d651c1e0188e388d63064c5aa455f89222ce22adc2fd17da37ca1b8c02f10410ab61568b7c83db131456c81ed06e114de0448ad90e9218dc59841f9964207e2167c08f059d13e6248872088d3023c23444e78a3213e2171c55b0f8905560aa82e287d71a5c1f5434d896a1c1a151c34d0545041e2af8106889712c427343d185fa112a172cd0f05c90dee23383d085330dec14c44f7826a0852083c1070a6d13d634986b10cd613dc27a85428e5b016c396485380b62106420884a909b0d9c425423b847616e4784484b998a34941da43f790ae212c1fb884c90831a5c76a47ff957229b43ff8a20905f23c445b83fb11cd079e1d381e6863b16ec18e482b9c5e1f42414c15b1b610f260dc83c8904f16f441e406f856601ba3a0c04b0b310e9e0f285b51885))) (q (q (ReplayFast.packedGroup 6 0x192c55881b91a36045c3cb8ab303aa29720f4c63f0366014450b8165018a04a43258de31be61c2c3cc81b9956239540dacd1b156506ce0288aac82af142c5b284f30c36184c3748d1b0a262c643968c79087a0074199859280a3081c622810d00a204a42ef845f03722c640ab82270a12104c01b826b0e5a18740d9843d0dd235543644051806e22bc0288157006e020c0da82b3144a04a432587351c462a82028c157006e0144094826b0c96016c04181b5022e346c3e783171bc20acc30d861d0bbe089c0668ad716ca189427d851b0a122ebc33584a50daa0f9c28f8cb705e21ae4011831919460d0c0c5875d10061c2c3d58abd088a15f42a68a0280a3311402841b5806e1cb2028cac3144607ec094822709f60594325806700b6346c3f989a9135a291c5678a9f01360bec71187091bae0aec15a8ad9092a2bac58b878b00a207a43b24005832a227c0028822826312fc65e41299a3601f206cc02f173902ae57a8340812710c4108407d804e01f401d8093165a020603e80270076024c0408a7f041218fc4f24093810229fc5588d2d155a0a34555820908d627940498a5d09ca11ea049c05b078902060408b2d0102038c14681bf096a17644c9872b07fe02a40df8515036a1df42fc40819562020469689e5155a16d425d898d13220a3455581e7074e124470c802d152e29743cc8d67007e1e0409d8bb11781020604080e3051a02a401a80d91326177c0b281b717760d4c162880104a604c422982ec807701f40138aad142e00ec53f80930156279407b881b14ba08242e8851117f6125c1dd812884132ab42dc828d059a2aaa055cb510bea2aaa049c027155a285c01d8a7f00fa16e425d8ab10a96024c4f280f71ad6109c3848ea9147d024e013803b0bea2aac40f84f501e500ee013807d04122d4455685d90976038c1468aab015208544f2893507fe024c50b8031035200ec3858b7d01560eea104c07d004e0ff45568ab10b6a085c50b898d1322038c1468aab02b6177c10489e5126a12446218ae10f910f1e2dc8a3b059a278a1e2c41910ad0c563158cb685db1fec651802309ed0b360ed8c42853b056c73641a7834e20a20e4c49d09460f1a094c5d117f60f3a063c695091901ee07182e2807712446cd402780fa00ec013807b0252072403e803b004e01ec0948ac300ee031c5458443059a29ac0e9818f038a193414e42cd970e04a2063c64d15fa031c5228bfd13d606fc2b5834d1722156454e4129958612ec50f8129059a2a2c2dc8ec314d606343268ea4859b0ffc094cac3143e01dc33b831b151616e40cc8128853b23ac500889680ff22ec2c888c680f7009c03e800300fe01ec16689cd09220a742d68a35199e1e5c56c82ed15fa153a176c491199e1e643c08bc109f61c2c2dc84bb1036157c04d8a2b05fa149c51c42cd80f60a7403f807d059a0b5613d89de859b1244025850506290a7618d802685270eec3c44259805a096210ac05b02ca1fcc10a427b8b720ef210ac5d902ca089c06684130a261e941668baf16ba10c42c0824c83e327240e989c6836b12d4149417d82fa164a082c04b071d031601c8082812717640dd851502b624a42a0824b08a62bca03fc02700fa031403f863f0d0901fe0018a47151e076c51188350dea29bc0828a9f01262ae417e82ad13da00e403f40938aba06d410a8b8280ff00c40ed84c305fa110c28e8199012601243878b8f045604ec03f41059446026c3078708818b01f40018027020a12d40df81f117220ffc06241f1804e01f408285d9171904160018a4708d6288c018810514de07c454f827b05fa0a7403b427b83ca130c049870915b2389c65880b100ee18ac35441f183ca026c0ecc70915b22c5a082ca230006291c26189af020a27b40258b83039a0ab428e82f700ee117c0ec41058352157408289af01ce09ec5c181f105aa00e4396427b9446000c5238a9f01361c2456c87c51705085611f8e9f0c8102ce221883281070b64041407b8c7e009e01d807d00f62b1c0138215148a09ec54582ed153a0f1456185b50976386c75d85230f2e1e445cc80b314d50f165458ac313d616d425d8a1f033600a442942ed95162b0c4f585b505da0af456184bb1c36193475d85230f3a1e5c3af87910eb62e6403b81b114d50bb656185b50976161450f427b958616d44d380e70cd20334306861316ba193475d80550da2039210acac3004e27ac56385b502df145c6ab8eba804f2b0c073816f042a2a2c5228ac300b62b1c2da84bb134e039c3348e1b0846184c50f819b0c9a3adc3b783b1004e1ae429082ed0fe505be56385b504120ef4545407b81ce00ec03e807b0e6a2b340b7833913e105be1048539077a2a4203dc00300fa01ec13d816f0b5a0f144e684910c9a21a21e2c5b5077a0c5619c89de82df05bc03d827b00fa16d425d800300760c542908a3500b6193475d83b10f3a27dc3af8e9d05661d6c42b8077041a28ac0e181d30322225a18ac27b00fa0c5403d43bd8cb23aea18ac5b509763a7415983150cb216d475d43158066193426e831f16f509ee03e807b042a000c2da84bb04f627342b784911c3217bc3cc879b0f021c0c37d862684f70ce432685df0b6a24c410b815b110605041e2872f08410856073820982ca177c2098227019a3a741668baf16ba10c40a8824d0372) (ReplayFast.packedGroup 6 0xee46d284a30aca11fc1b38c0a836716ac0f8416793ae27840ea802f1091015e74580570771047672a879703aa275a050c5b513e5023626e87990e161f744eb4007836627ca002c005138a15ac6288519060212744e689df000e089c4f94007897a076c40e893f000e139472a4005814212f42b589cd138a01dc4eb836b00020a3c4f940019c4e079438487a9000a024434c800107f20e4a035c7d91bb5015e2518366802301e402b860900f2015c0718011023901a663987090d721e44103402b8c961eda008c519027201142408e1b0a66148c3348d0f164212f401580bd02ce004401487930c9601a458f849b041d01a630c832b065a0d441578cd30ed900462dd8045090217bc25e8a27140a02340c881d317320d5c14587b302761364399806b00da01a466e8ce70022004c5f48a1082cf12f42b58a0f152600a42da854b066e15a41618eb70e120b1435c864b0f220d44103402b98a2127c0158f0e827304e40b383c8823b308c08e428b8f321e5c385879116aa0aec513424786b20d6c1e9411d9c3614cc3348d0f164215ac02285190902396401581cb041e0ea41cf843d048e339c301853d072e046a015c1cd008a146424085ef18a2128470d852d0a4619a468784cf00c22c84338810104020954155884119a6339c6058bcf023a0fa40c5837f06520bc417b802b00522d5438882c50e9e09dc551402b9422289c01582770ea20aea123c4810c2e392a0e4c101008a32742838bce80af34b402b40b58a1e120a02bc1c901c602d4176828b0ad6015c5aa870f15e21c243c88029097a28d44b185bb0a32089c525854b0bd2126451586b9008a314437f8101048e127c1918c0b193a0fa47708ec50d6d0a2e02580e3016a07241768029097a15ac1808b55197a1c24387870b15e21e6425e8ad916620c640e68077056a133466d87c10a5e0d9c00c8021048e17dc17a849f05150ad625e8ad91662073401482b5084e07444dd8a730dfe040430185fd12a60fa460583238a5a139a15ac97d12f20ad454942ed93ee01dc50785bb033a0bb47338a2685db012c33d83bf1729072605a80e3039227dc0fe804b0ad601dc5138d83142200ac1438b6f00de1ae43528700850f062c0cb8b5f1409072605a80e3050e00a40fe80770392292a15ace550c7218dc3c8819f011212f42da854b0586165c5d385790cea1aec277869108da2b8a143c02903fa0a1c6c18aa3039201da143c04b005215ac03b850d056a1c32141c6951d3502d626983fd01de038c14189f7009612f4507828708f602d41c78a050f2e289c56c8cd119b50a1e4ac864b08ba0c141b4836d064e0c9416d884b093a3142141c4d307fa03bc01484bd01c60a0c4b18a350b7635ac0cd870f1d6e2bc4325845d060a0da41b68327064a0b6c1438b7f198a212c2998a4b093a12340b1861916350a0e25e82830e122b645988319060a3882141c0290f0e15a20fec4cd0f8214bc2e5836700ca0a0c0fe8ce2859b114476c42c58b6a12ec384879109510aee25d85b519510ad6381806f96de194423380550d4e1de43678c610c0604ec0378e34850713342e587c10a5e304400c8b490d01089e29785c90a7d07a612384cd0bed05960208cfc80f327ac0b28c3d00f104fe32881e880f305943048078817b133c03085330a5e02f203cca8b01c6059403c82270ad621b42dd84bd148a012c5358b150a9a074466c87170e7e08bc34e822d00261eac09f86bf129a15ec223862f0cea0fcc3bd422780f216ec25e831303862914535804b162a15340e881910e2e1cfc117869d0f5610fc42240798c122a2c03c82630362291402589a700ee06741138ac91a0e1b84682407983562a7418380790f421cdc24e8325064e0d3c4d38b8b0716212a129c54b1819037e06f86b2844f1f0403180650ca2089c2e48b01040a1dd43774235846a19aa0b2c165143d09363288226840f1b9c3c78e1a82cb05944f541e98f8214bc10341c9833e06ce5cb82c282cb06cc0b280e303d20722113c5c90ee6114410ac7c10a5e0194108ccd30a89081e03285cb186a11440a541c9897a081c0e48a8a840f00a403b819f002a269c2338b6f019a015435c867f05860a1c36b8ac883d312f40d98165153a308c03b8a8b0a1a16ec38487911a1e2b240dcc329095106ce4f5816501c606cc25e81c91516116c4d38a9d060a06e441e8e8b14d506e6522804b002a269c01487090e1a2b6438184b90632177c066805519060d9435c82b3050e1ddc36b813b159209340c582c2836706e401485bb097a066c75b864b1ad61c243c88b2101c6386c291866908ba343c296861115921b242a5838c82cb35240718a1f13d605940d984bd039335ac384873115b2066c522842713420c8c56481cd19b629aa0e0c1cd19b506ce0b28a8b05a601dc0cf8b55148a00543848ad9036505960dc82d31642059403084cf0cd2386c71a81010c2614cc1418b0107061d120dccc23151506ce25c84670ed505965358d0f10362b220abc4c103a616dc046846b09f613fc27e85430a46327c13e862d0c5e1ecc3dc878d0f561ccc3a3877109323b2c1eb822e825306742db81db0b2a180208bc4cd0ac1043630d861d16ca12745dc405187fa04340288aab188a045c0f481650ba6104c0e0812904d6318422f86cb0392055a08bc051142e06cc028828d0252)) (q (ReplayFast.packedGroup 6 0x1dc1598c99033a01cc2c6800b19be28aa02fc02d092228d42dd8d510f321e7c3c0874708ea13ec525895d12c20c1c07e8a2b03560dd45ee81b1029e017c03b83cb033a20ba07ec19103a633ac0ab40bb987a00b425e8491146a35443cc879b0f021c0c23b85ef0f82012413c807280b31f040248058809f00ac00b8c3d017600140258491009e1d54616850502e229ca02cc03d1a81013e02584bf092211ac4bc897d1526079c02782eb00b102ee0028017005630f4248846b0176012c25f808b0efe1e0c56c879b02b237c46168b29039a18dc6b886730e9102ee248802d08ea13ec1134059809612fc045802d092211ac4c18aa3130e2cec027887504d21992015ca49000a1244015804b002e30f4548850515a100ae0028017005612f4071805914920b4c188802d09221f045ed85ef01763aca02cca49154212f402c80bb8c9600b424880bb0bde11dc085877f0f062b643cd81591c32088454840bb936e1f042e4806305990166025808b005a1244235887509b61c8412c81110f2e0afc15b826715b21bc42788123136a0164548402b81c626dc09f4017802e001407180fd024a124401684bd1ada00ac6878a931b261e643858d9d040e15a2015c02d0922018468b826d017600ac3cc870b0f02367423a84fb02720daa015c02b1651049625e8c231a1e09dc01d8e190f321c2c1038d9c81fb005c0028a25092212f46118a0f0b7635443cb879100c21f040dc8a26802f0014248800d13ee00145128017097a00b424880fd084a38643cc879b0f021c0c23b8dd50bde09e207ec005144a005c2488a0f0eaa33bc0e08a04802f038c10b82bb13ee012c248846b002e289c027c54b1b2607b43cb40178096022c25e802d092211ac26d8eb310ea09640888e5d0f321e5c27f84fd07822b6402781591be2005c21481250642050c393876501fa0e9c4a842bb899a0d9c09f42b5805a124443a811109f604ec37542ab8a8a073409d8714852f010c2c6423586960b92114c25b07c20c2411a822880df0f8477683d91dd5001603780051555091e1238d90800b2d440378005156101ee52c846914f607444d0406f80f601bc4f540d381a60a5c379407b80de001403d89f085331b1c2c5406f80de00141a686871a5a2b1a145c06308a2082a141c515170615fc2a34277952229c440d8ad080df00140378277143e2b1c6118d0f005239640e6801515162b242f485b914d6093c100807703322d543878b8f19e210fc724427780de001413b828b050507263e081c908110a3e2df8e98851710145634283943e29145638077151606644d081cd03b617045644279856638d213bc00500de0c6c563426185060d2a12ac2611ac507c63e085cb0a5e01945ed860508ae14fa037c06f000a07c407184cf16420d846c88e1b048f2d4c2968603178d07c607181f0840f1c1418041f19b0628946878ad118462a4440d8a711542194433486131c3600a403083290f9639640fc820105b6118c3148c7f06ca17bc29e82f7048e2df41bf86710e2209543a7827683ab011c03083291cb2308c12d832f090901be733806e8393007c2d0401b899a0d9c25884cd0896158423e8e09003614ac605406f800a038c03782e30391031e34b80c683932894568802907fa2a442f4878714e101be1718077144a292456880290096360c550850d0e121c3456c87031af201bc548416594922b4453885eb15b21e5c5ac84dc826f2d44512410594922b440828a90807714e45684005800a00ec4f240818c96020201dc03b000a2aaa035c1a318ad00ee002806b1642038c334803b09660b2c05eccad0c06185c1e1403b89a6038c1fe8d0f1c3619a43098611099e018459080f70fda1fd405e81370076062c0e4403b8076059472a8ab2832b117c364841a82cb1e643858b55142d040e269810280d70014696806a8207192c03e406b80d612f40818a17147e00a42b4870915b229fc67f8a5c820701ac50b8a3f005212f4081816514fe066c0e089a082630734098416594fa00ec3c94103897a01e62138a7e80d701ac03c80e303fa2aca03cc4bd0b1e16d403c802900763adc0ca8a5c80f3163c4fa89fb0bd62b643cb803b1ca901ae07181fd156612f42c785b5142e00a401d84dd1d6e1e643cb818b033e1c2c56c807716fa0bdc7278319193628fa01dc4d30c9600ea009c9d713e627842da84610e1e2bc45cb8ede80232b640354005802201e40028609002502d638587331e0e35a2009c079002202d40028d0f0026308c05489c513e6275c4ef85e9005e1b143b040139a1e308c0228061164202a44eb89f3138a277c2f48329002600bc012876102060a6205ac0790022001405a8705000902d63c280610ce2004e194825b00ee27144f989e1058a1432000c4bf13e600044eb4005800a1a2400284b301c6004c2668947059632b42fe8561016902364e689df08f6275a009c9cd02ca15ac61c808d13be275c4f989390ff20744272873300263372046c31d097a15ac26e87990f5624e418e8edb0af213ec656406b83b601ac129400581c6271400281d503e209e4103828b011a27344ef89d713c207445b9802f0c6e15a456d8dda851716ec4ef40ad809202b2103c30f0c0e0b4c5ed87c083e307f40ea408d897a023401789e083ab001436281d5139a059e0b389f283ab01140d683e3060a) (ReplayFast.packedGroup 6 0x343c3e080490032271401885690e122b644ef89cd097e354c4eb40198f82019400c801f099a0d9c0d081ad07ba36a44254053814227c2009c001001a037c000800d00ae000400680130d960dea009c00d1846000400580131a922782009c26313e227144e6841d02cd00060068013126601dc00589c5000a002c03980010026014c4ef81991b3a1c3c5c7819913e616e42e88282810337ec3d2407380a6004c07184cd035e04045c48c9d051e16fc084852f0a2a1a4c2c386c70cd615040b08cd30c2a123a029c00d002624cc000800b000a014c00084090025014e4e2808113bd004e0298013000200343048073007a04040d58cfb093e35bc11f833b042604b4693813480e7038c006801300a604040d58c9d17120c1c01e80a7093a0d9c0398e9b09ae146c60a4073979e2dfa029c00b13e2004c000800d0016001402989df00e6271405dc4bd08d600c43c980ad81762732039c9df08de134c25b89230c56271426684bd08d636dc38489cd0b921f0429780ac80a7014c19489c51b6e3964162820313e5014e19489bf13b2067c72c820300e5004e0058001001a001400989f100a6182423589df139a023405dc4e513e5014e02984d3039602ec077820d101e06cc4ee89d503a2272a05dc32900a6271405d808113b502ee4e280730103275c0b989f280e726fc4ee82c51b39004e000800d01c6004c304805f8b921f04328828b0499014e02989e713b6063c4e9405392961b344ec401380020034005800509a6072c4fc80131a1e03bc02986511049014e26a86d28027271401889f113be12f46be400186360002003c19313ad00060068c3d001a002c00289f100ee000458689c50062067c0034001801600344f880e300a6004c4e2836b00022732009c00b138a002c00680e313e2014c1b5800b001a251c07180d30025014e4a3813e8057068c5a1400d93ca002e269800b001a0014237805300bd0036006805305ca002c269800500a611bc015805f94fe0824559402b80a6002c002802d092211bc25e8a17005613ec5e08e630f061e6c70c805f043a29fa02fc4d3051900ae00685570b86001400584cd16ee285c2698003097a014c07a8491010201cc0c5802b00bd01ce071877d0b0e1b2c36386c10cd617e40394081899a155c29a8e37020e38b458985a880e70c5c6f1885080bf00140058a17001a12440c58d9d164e1c342f7870300e5014e00584d3000a000c006802d092211bc07185d900a606fc040805f00fa192c43a84db0e4213ec3cb85ef18ba363c2c38ad90d8e0cf44ad898b0bd625a2040c5d901c6155c2668b770469014e006800b09a60014016849108de014c02f807d0c9621d427d8def0c96134c016849108de12f450b84db0b121e5c3cd828d102a2b643818e5d132236b2015cde71b390036040800d0016001426985ad1562134c001802b013e124423784d3000603ec51780bb1451027e01e81ab0ece027c24f81828177134c3aa828c8057134c23780bb00560a3205dc491017629743aa8a7e810302040058ab08103014c006800b0102001207dc0fb08de017c52d896512ce040c0f382eb14a90206237805f005a1244269815b017603ec52e837509f6020443a40fb874e2aca029c00b000a02ec25e80528177134c237828c80a714bc26680e30f820ad403280630c960d9c61a8b5d02961b5c02a400d8016001424884d3001a03dc029823b0176284c50a8a070976152c66787970f22004475389f48177002c00684d300a6001405d8a7b155e000c1e340bb89220224269823b005a11ac07184bd1ada157c70c897314fa0bdc3cc870b1b7615a46ce862b033e01dc03dc29f07be3742029c00b001a00140298a13140e002c00284911a1e27d43aa8cef038227ea029c05314f600b424884bd1a1e28ec025821900f6384466d821d0261014e24884bd00a635b44b74053892202ec68784bd1ada38644b88a2f0f2e1e6c02580531c6502ee248802d08d616ec4b884bd1a1e28bc2de8d9d0ada15c45e088750a6e1dfa02fc4d3097e12ec173401781f614a2006c00b000a134c49a800d042e005c027c45f0bbe0a7200bc4d3092211bc03b8ab1142e0a344c8898d1566067c3e4400d8016134c002821708de2c345588a17051a26444c6882714b9002e006860901c60014005800d002e013c05d84910216333c3cc870b1b3a066402f410b892212f40888e1902161e64551870b0f0211cc3f28d9c82232c842d985150cd219443098e1b0a8e14cc6698b01065a05443768d7b163d042e2488b391c320bfc3cc8abd0e16093c70e8a728177289c27c8491005a333c3cc878108ea13ec3cd87030bde1944039c5d1068d013e0278e1b0a5a14cc33486110c262c84194830304b639642428c21045217cc0bf84a1178e19f40bd8298809f00b4248804f184629dc5498b210cd2184c3088e1b0a6614b4039864b0ba22c046fd872280e712ec6a382ff00bf101403b404f8f5a283a00bcd0f001b0034183800b1aea00360028491001a27dc00b8005009e012c2488a270a0a283a027c31b0015005e0028491001a27dc00580050b7e170429782aa8017005c304800a805712fc01684911ae2073438a815902761c5c3de8374801700ac00b8005009e02ec25e8c3d005a124401e805f0622292c51a8b3b1b26096c2f787990f36204414a87330e06)))) (q (q (q (ReplayFast.packedGroup 6 0x1400c89cd15d63aec02487c100a50066009800113d634b4000801313d6006c0238b4f03ee004c00080050036096c4e289eb00c22c844f880190f320fac338870b08e20b3c04a401b8026278400981f7138a0004002809b0e161e644f5801905c627c200cc001000a004c687801f13e5005e3268b7b1d75004e0098d2d002e004c0008005066a134c00c8a9d007e0c2c00d84b505d2101c051401b800200140158001000a19345638019153a35cc009830b04b6005c52289a703ee0cd40b785bb1d362a2c30681f1062a119200cc001000a005c01582bd148a0cd43e08e9b0042183432686db08ca0bdc39e862b05e60bbc1ed8724802f2c8400981f7002e12cc16580bd0cd1005e0008005005602a400b4013800200140098019003601340058517144e2b643cb8e55026d013600c80590037006c0fb82e28037013400d800b0052012c25f80a915d60c7c38b8ad907ea1c2c3cb8b7d05ee017c0828aa102ca371c2f6405f801639543c98aa302d200ca00dcc9505f60bdc266836703ee006c014804b01520cd457587170e16017c5508d730c0e0e6c2d7405f83ee35a40fe8032809b013402f800b144e012c19a8aeb15b21e5c72a8a2517f60eec36e8a1080bf013402cc1f7003628940b781f70b7607f4507404d88e2325200cc4bf143e145c38b870b16fa19dc0158a1f01362a746b989a703ee00640378ac6803300a4326805880270064000800503ee017c00989f7097a19340268a4b05c629242da83b1022a28e2026c0290002001432684bd03ee20fc524879303fa28d2009c05f03ee006459084cf1c3601d4009808d009a2892046c001000a289c32684bd1c3619a4308860d164207dc19a84d30a9616d472a80e50f2e1b443c88ea701ee117c29685df117d004e00c805f002601d633486111c36133c59081f71a1e01d40268001000a002c25e80290cd20234550879307fa29da046c001000a002c3098b2103ee0cd426983f50632362458f802701ee2d3411e82390c361db203ac3e10c0e026202fc001000a0cd42698015002e009a02cc7930fba07cc545401f8016395200cc00103ee006400f805905c6291202cce1b099e2c84000800503ee00ac026c361048d00ae19a84d3002a009a00fc01903ee006c00b40198002001400c8077097a002c00f89f71492292c014819f0b6a3ada00fc001000a002c25e807703ee0cd42698b210cd2184c00f8a1f144a289c2a58e550b6a1e643cb87ab0f223a9c25480f706620a1c2ef814b1786151a00fc00b097a0cd4269847116fa1c2c3cc84dd004e005400f83fd0075007e2da85bb07fa2a4a00cc001000a005c0098471000200145be870b0f3207dc75d81fd1a1e28d42dd8a48802f00046878a448027343c4fb400d8ba606ec494851502b624dc021811904961ff4011842f09ed002e19a84d30c96009a000c4d300020cd4001800b139a004c4f982d5001a1454005801713ae00347098018802f0034005800109a60cd400189cd063e193400989f319562b643cb8e530636277a009c00d00320b94006800b12860982006c00109a60cd4001800b139a0c7c4a389430c9a00644f8800d00a627cc75d83bd08161e5c4ef89d715b22c5c57581cd0092069401e81011ade16340ad8242801b002c00084d3066a000c4e6864d097a00343e08b0d0092277c4318aea801b0004326800b09a60cd4001841d011900060098001003200341898d748027000400c81b1001627c400989df002e038c006846b011a017c056401780ea0062005c01909a6002c19a801f0b5a007c2488e150f361c0c3cb87910f32134c19a80030c9a0ce42378a35002e1cd417280ef1495005e2698003146a12f43908491005a21d433c878108d616ec27e80171456016404f401792c2257439986bf032218b431787bf0f4e00ac5258cdf002e2e62015c58f0a5e1494432401f892200b425e864d10ea38543cd87030f3a1d7c3cc84d30e420ce43a58335000611bc073801f0e6a06fc25a84fb005a1d5c6ba82f701a5007e4b0895d042e19e427d873308d613f40ad803d036e0dd408d81191456007c01180f901fe1afc315862d0c5e1efc394802b00ee0c341c48403014e0bcc24e83db055e122a015c04d032e28e47498c76803302ec4e2803109a6006419a80030c9a02ec01584bd13be27343c9831f13e203ec4eb855d0f76110c2ad40fb9c3a07440ec40bb897a134c248800b0672385419a864d0f32000c3858781017627da077c5b90ba2219a05dc4d3066a000c016849102922d54077809b05ee062c1608a3880570c6c00980bb138a03ec00984d3066a24d40d1882901f600c400984d3066a24d405d80030c9a2734238831f1be60dcc38885b300561d7c5cd40fb8026134c19a80030176273418f864d01f627044de840b083a270a07dc64d13e2047420e89f281df11c40a440df83de19bc64481a307ca128c50640758c120032026c2bd05f22f9c1a48075009a11040a140d3857a2f9c090807481771244326802d097a054c43a40a18d1a1a3c32340198002003400c80a10d96117432885d1086231fa050c00b138a00140058013003202844ef80bb13e10286005801313be27c400280310032004c005846b063a36dc3848e1b0a46022425e879313e601ce3c888a48033000400680190b7e17c200cc0130002002c00280e313e2) (ReplayFast.packedGroup 6 0x131402b8103011e02a407881a680af015c077400780ce27cc0ac8031000e052c0b289f0800f277c0ac80070e722792003c5dd02b6104c01884c5011e02a419a831f000e278404d82fb0e122b6465580af0162275c02481cd1362068c73f85c50cde029c4f8872507be067c18b88b4800f250c0ad825b02ce275c00385e500ee0a044f84167808639fc4fe4165842e023c05485cf095a39f4648814c82b328cc4f540eb81d60032088c04303461f8428081110fd23672088c1010346056c6e7838b03d6177473f80430e122b6439d81cd1616104c0888cc504b9055e0e682ac800f001c415414b9ad2052c3844105820a2ac20a9c2d701d9052e3c88ad9098a052a0a8c65b0f62192201ac41f006900e601a86010071052e2db854b03b6094c5768d3e8293145c18f80671a7e346c02d4143827638fa09fc2fd0fa904e622183d1026e0d0431d885a826f0d0431b8348813b0af417d809d0c6e0d0208bc4c303b6045c6bc4135831a2482098c08b0986205c08c412d94ba29fc37a8ab2824b1ff40a782c680f32acc558807913c903fe5208050817f023c05f80ff06c502de018808f016e37cc04d82a91b3e295a091c5db0cb603b40af854482432a2c5648ac7084e27aa08ec62b17c5046e0af8037175e373434d87a4823311ac61741178b6e121a08ac47502760b82088cebf06f20602052c4af0149042e0e1803d021503be05480ee821f38c403b410d898a076c0bb860082170c3415841078566086a082c60115a1040e00f831f02560a8207fc08f033602fa077c30507be0ee40d684a7114e0bcc00e830502020ee473c83e3035a0f7c2538565064e061c59582f307660992072cccd02b1037e35f87171aa5034e32783fe804f192c013406f80de17fc77640bd86fa037a015c5d10055009e19a802680f73b0c03d40bb80a21ad205bca5d0fba2ac2056c5cd0c9e0a1436b8622814f087c03b40a38bc22f4204fc1cd170616aa04cc44305f20d02000c0010ffd023600089ae810f000455c40838002288a03ac0011351019e00089ec80bf000454f405b80022b3a02cc001151d014e0008aac809b0004553404780022b3201fc001158500ee0008abe80730004560403580022a1a00fc00114f1006e0008a8c803300045324017800229ba009c00113a100460008a9a801f000454a400b800229d2002ca4700030004269800f00220cd4028800b011e20d45fa800109a6003c0fd8011066a01440028017001600c4009852101361c2c3cc84bd0c9a1e4c00c8e530e6a0724525400580221934269800100220cd4028800f0016023c41a8bf5000a005c0058011006a026c17d83710e221c243af8ad9007d006600b84d30002004419a8051001e002c047883500ee11c414983170332110c1e88813109e0acc36f80850482043c21583f680170004269800f03f6002c00c850313ed0066000800b002e0b6400c82c9002219345da807709a60004008833500a2001400d85bb0075006e0088443097e000401c84dd0f3e1d1c041813b046608c40ce81db15a1006600584d30002004419a8051009a003a005c00109a6003c0fd80110026005c00c852113ee25744b08d1b1d3a057c0058a4b056616e472987990f3a1eac3af875b00ee078452481b1145606440ab894c8033005c00080191a36006c0f08011001609ec568847b003d00d6008827b15450066000805b002e134c00781fb002211ac03b8d1b003600d439e804700321a8c5388a730ec616ec0ff8e6880330044005800109a6003c0fd833500a200643af879d1ca602da023c0110016110c25f81d1063e124a00cc0190cba295a01ac011000209ec112401b802e004413d8a26802f0004269800f03f6004419a8051006628d402d831f0f82332454982b3002e18fc29c4011801e006c0008011008e134c10b8035009b20d45fa40358002140c008401b800200441688e9d0001004602382170002134c0078011011e006c2fa4011808e0004269800f03f6006c51f8a17097e00d468d8ab30b72013408184dd0f2e00442f18ab0809b011c00d800109a6003c0fd8a3f1a362acc2dc805b097e285c03b86a314ba040c0c78818808f0004786800109a600be0288a7e801f004c00084d3002a003c19a8d1b004d003e00980011556003c5fc8a9c801f004c0238a1f0002019c2ce8d1b1592013454584bf005e014c56385990f26003c272405380262aac2e880530be201da029c013008e287c00080670b3a346c564850d0e12389c7508a6a809b004c00080871555011e00980470002134c19a80511516346c2118ac904f62912023c013000200d455580db183100fe18f8b1704460d12015c5130b05006618f85a28027001400d84d30026006200fc1b114e5006600280190002016c269825700a10066269801b003e0064079401f90ba000200dc00100b60b746648000803301f40008cad0596016c086861716ce14ec6c5401380fa00043348e1b00b6186c30b8e5e800b346c000c0050002004c5a889ea800b004c4f88019139a0004002894713d607dc326831f003627cc72a827b08161e5c4ef89d715b22c5c0e681788037004c00089eb003612cc08b8001002627ac00d80410966251c0fb8c528037004c00f89e1138a27c4000800513d6006c2228576803f004c4e28001000a026c00dc70b0f321c2456c80130002)) (q (ReplayFast.packedGroup 6 0x5c0c881d101be1a7431583d505e60bd4183830d0d3e014c07a8e910166021a003c0e7011a001a005c4b3008207a2004c0010105001e66d82050b920852000c009000e000400580e70019002e00480a9000e000425681270b7e023c00580ed1cf900362df851504be155c20e8c110812081410a400b899232fa004c009098a001c00080a9001a002c1d183a504d6038c4a180e7063e0ccc37c8c97054212847518984801b1a5c1d983ad0d26023426485c70b4e1dcc2a2856302b6082a005c009000e000426b800b00a6019c64b800f00bd002e00480070002023c05485c7001a03b4206800a801f096c26280a9063e0a8417b84711cca3bb43f38cb68013001c0008009001e26cc4db80198ca60046005849f0df1003e02380098012001c03380010b8e13244a189470ca6138c24f800a8013131400380010012003402c819b124207340e88cdb002d0036003841d0001002639c8007000213140048337124207342e38653089e1be2004c0070002158c19a80e30f82019426483670a5e171c004400b8b8e132429780711dd20852004c0710b4e10f410840079e1a001c07f8009006229fc0058ea11562052c0da400b81fe001c0048d1b0259001e006800b01fe057c00482fb08e204ac07d800f14ae001c776400f8c82008a006c00b01fe00240068df30e122b645758b170092073468d800f0b5629cc07d8a92801f09c42998cc9098e031c08087d7175e0f947438188801b03fc004803114fe37cc3848ad91a362acc096814b1d420412004c00b14660024739400b811e02a402880f3103d00262c7808f0152002c02880f300120034095874d02be01240428027020d003600480a90016023c02880f30b1e003401c87170e16003c0c6819b00323a8401d400f811e036405d8010801b057c01b858f0a321204042861d00f90026054800b011e014407984c3005e01340ed80090e9a044c0078049031618c2005c01f1482002c5198a8a8017290430087170e1628cc0ed809b00160bdc17e89a713462a7403b801b067e29ac05a8ac68017023c04a8133031a06641448a9c800f3a7430c8e8080030004519800d0016001c2628035131e2acc555899314ba26c40808ab100f204442ee815b034639fc64e86d900ae006c1ef82f702ae19ba02bc08f00ee378c18b819f00fe0ab201ac0010e72001c0058001006a29cc52985b1049229c201ac0010bb6000405484c70ca60034071814d093e00d40d68f0f047e0cec10983af109900d600384c5006a00044d88301124207340808653029a127c0c48c791b3a1c2456c8b31063212842758a3318420fa4376809306be19fa01ac0011466002c2628a6b0e7226c4090400d80160004003800d006a28cc53540358a2e1c5c385808f1466269c4d18b7d05ee006c33b400d800e145c38b870b16fa026c17e800d00ee3c44011c2f71312261400dcefb00f5003600385170e2e1c2c5be8471000e002c00685170e2e1c2c5be82f701361c7c19a84c5011602a452b896b12da2edc12d806f196e29c43158118801b001c28b87170e16002c000800d157a29cc04d8f111545003617e88311be6067c5198a6913622b12005c0070052002c00d8abd001a145c56d87d0801b006c0068ab2803700340058001000e00a42f587170e16006c03b87d1003f28cc555401b8bd61c5c385801e801b002c003800d0bd61c5c385801b003f36740c980768037001c00680290bca07940008a33001613140548ac701d6006c09a8a80803700a451985e50bd61c5c3858ac70e6615440f28193014e05d454e801507aa077c25285d4801b000439c8007001600343848ad9162a2a4a006c6b11579002e006800700161c2456c8b150bd600040a38a92801b001c005870915b217ac28b8ab2801710140058001001a36740a3816b066d00360008a330016001c014816b0e7202fc048400b800e00a43ee800b00361c5c3c0800d02d600045198ac702b6001c5be80b705ee1ab437184fb00461fac23c401b8a2e17ac557400d8016001c01487dd000228cc0068e1d158d0036544841f14f5002e00580a9011e03b432d80008017034c000c08f0152000400d806b01e224dc003809f00b617ac38b870b0016029c043808f015201ac078801b00ae08340e38b51054a00d400f400b811e02a403580f100b6001c04f85eb0e2e1c2c00d800100ae00a4007800d0fa208340058087038e0a92035c00100be016c003809f0bd61c5c38581e500d6006a053c2ff032620c2035c4c5124213b40c5818d010e0cd4071808d00b214542e9864519da1df412a84148037015c00b800700b600a42f280468003016c02b800700521314047806b10ee027c2f581e50bca1c5c490803b0f0200040c68eed003617bc40286ac80d72fec02d80070152145404f85eb0e2e1c2c399806b07aa029c043839106122edc0e3841705462ea2053c1931b3a00fa04fc057002d01ae02181e50aa204bc0ba80f90316064c08f8391010d015e02d8007098a02a402b806b0202145404f81250e76010c38b870b0b42021c490850d0332002a035c08f0152174c0d4855d020214545c1800d047e0e1c3be823d01e200741aa8c7e80af011c00385b100ae021c02c80a9011e001c2d884c5033e24840e6802901221c2456c851700d6068c2628921039a306a035c0f100d6007a02bc0070b62) (ReplayFast.packedGroup 6 0x40078019000a176c712851b09f6057c209864f1482012c01c800b14660024024803d0f4a00c40e7805505be17bc01b861f02aa2b4c05686d7085e001a007c019000a28cc131800f00910066002815f183a012c01c80c500820bec01a400f800a176c71284fb02be104c3278c1d1482012c01c800b146600240e785ef02a200bc1cc802b02aa02b408d842f16090006000800b80162c24002400d817231c2000c00f0082012c00f8019006e13042a580050002014c01c802901121ce401e8d69033616dc384870f0e2631cc3c88b8f15e21ae47698675001a0124235811909fa07d431687bf0f4e006c3488529027a08b200dc0050e7200f401b85310076176c00d400d801a001200cc00f0082001402680510031003e0258335000a014402780ed083a003c01b404f8cb60012025c3770009007e025801f00ca271200fc07513e2007c033815900de27cc2a58945128202241f6846b009e277c0cd85b70e0e3674384870f174e07d4578862d0fe23b4a027c06701aa013a00fc0670996007c4f5884300cd007e03289c500f201d44f8806700de27cc03b807b00d6279403789f300ce176c0cf8031012e1c3c578808908d61c245d3862d171e07d439887110ebe152c4a289471282250c265857b0af2007c393807f13be050406a80bd02b609444eb8879039a08dc0ba83f3110101fe2218bbf026e08cc0eb814480f716dc0ae89de80f301ac23889e480eb2c4403340718942113422c83b514162dd4200816c80df343c025406b80963b8c033406580ce03a4025400984d6002437c8065066a038a032c00904d63b3c257849f1b9614bc31980708013038c2ed83a30cce1b641358065099600242ea84eb09c6035425589b912f626cc4d189550a9616dc331870680cb019419a83a30bb6199c36c826b073a001c0498411052101960c285db0746199c36c826b0cc2001c049845f0d9d003e03180a31482163c008801306ce0cd40074063898e133c00240578d160dbc2aa40558f5e3b4a000c00112c1014e000895c80a300044af404d8002258a025c001139901260008a448083000451f403d800228d201dc001145500e600089f6806f00045254035800228e2017c001145900ae0008a36804f01642db805a800b00040024023819e019c30480831ad61c243c880231a1e386c02d852319d1008e0e68e58803f13f427f86fc8017000452440098996032c25784e8800f193c37640018002009c0118007005600bc558831f003e27c428b871d0ebe002401a8a9080130024005401f8056001c0178ab1063e0004013802316f229045688a910c021c7400f875f0c96168c08740358002009c01180e1014a2fbc3258558805f009c0008035094600ba01ac0010a92009a017c1c504e900ae0138ae90003000401780278002020c0038047096a008c131803505ee0c1c1868053010e0c7c01b805116a2016422181490e3a1d7c1a085a30566192c013855700561e9201bc035060e014c18680e7011a001c023802300ce156411a8026806b001c6ba8046804700d40118007008e00045da8082806b0ddc000802f800e2c24512402380be00045088007154207143278620803f0374721400b821601da004c2bd0131001e00383770016002468d8001144d002e0048007183a007c2db80070012290400080a90016285a00fc007001229040008a0e8037040432987390862024c372856718f2062474f82130a661512009c3a10756018c420401180ca184c2e2400f8bba193c3e98b5d190609fc63f84a100aa10dc5b487590cfd00260038001138a002450f800f142e145c38b878112aa256405480110c9e196c2ed80ed18c6033427d851b0a1211e42f78d550c92187c33582a716ba06f2008c007000227140048a1f001e02a420e80ed1c81003e000895512b2001c32980110002001c39c8a0f0ca6131c4aa8959144e152c33d8117026216dc29186350c7a122465980630bb62c0413f892c801b1ce425585db03c6053432a8152801704342918122801328cc003c0010106002461e8009007a002c04381c30d66036c02c81b1098a019c00b80070096064402d8cd91a0e341407c8bb28017002c0ce8058801701640058009001a36f4033400d800e016c2db81db001613146bc80e50e2e04ec3d5829b000e016c0ed85b71af21c6c5c7822f0096002426280a9002e083434e83f1060e2222005c1ab001a005c00484c5015215340e8873f000e0c1c02d820d0b6e1f1c416822f0f52002a006c00901b6019c0d584c50096005c003854d03a22c5402d873f0d3a1c5c2db87ab1071002e1fd849880130024003800b00a206ac0808053007a32740d880e7011a019c013815b0ab2309422a8ca700be1424335830b04b61cdc1c58bc704ba2b74662400b8012001c02981b1010e016c09480588013002400b8053001a1c5c007800b010e163c38d84c5063e1c743e6802701422e3c3d5874300ea016401f81910b6e03f40b1400f8b1e014c00684c503ca009c38b87330e3e022c0288d2d001e021c0cb8067007e30a42ac811907aa047402f400f8b1e01f42ef815b1b8606dc13580a9061a023461a8af30a5a10e421a8a4d0329003618f8517162e32ac00980510b55002e02c81290013016c003c4c5011a107402c80e7001202a468d852f00ce012c005803f08d61f046598021000e))) (q (q (ReplayFast.packedGroup 5 0x24bc02884c10efe04540004017800e000c004803b0a5a14cc29180470032176c512805b144e16dc017803512b2193c5a2805d0982000409d806d1c7e146c012866b002e00e402681cd072a1ee41f187471cd201da00bc009007a15cc00b83cd12561e941c289268003018c00485b700be07340ee81d7006209fc2b9842d002e000402483b7079a21fc442887b0572015a02fc0430b6e08c43a9827c801300240014025804a1bb2021c0430005016601d852d0bb60024327805d0bad010e21f865b00b22d12012c27f18fe10f401c401f803e000a005c04304b60a5c0128031001605f202ec611008d016e01a8a0e80b3138426f86ed0076137c27080590b4a10f463d86ee80b3137c270849f00721bbc608843a80432b247698ac6803f008400f40558aea190a029c2fd027101462608072807f0fb401f403380c62132013c033004d007600e8bee808b000c020801d004d010632d8002807b28cc0014035803a196a003cb090007000c02880070032018c0078045008e010430983811a5a1bfc00f80350c32185c01e884710d2334c036880c80a3318c28c8002800f192c01d852f000d00fe2218471015604fa001c003007d013e0b0814f002d00060388000809b12a40004007800e01f2025c1f9000101260038ba4808f19a4000404187de000201ec7f5000100ee70d800080070004003800280732c7c00040378402000201ac00701ed00c60618000805f001c50b402b800e2ac2013c00714fd008e0038ab280430344000401d81aa000200cc0610001005e505800080170ecc1d6820e800f0004611800700420162003c021000e005c00080210016008c023400b800200840138d0f1c36148c02d84c10032002c17b86690a5a003c19a80e3096214445a78b53003a179c1398bf3094e2e8200cc00103a600640c680cf003e20c4384879116a209f402340278002008400c80cf003e00a4003801b007e016c00b818d1c3a0034384862b0e623b2c19487cb004637941ea804705e217441ae835b06b20202006c18d0019008632980208037343c00040198032194c000801b0032035c5f7401b8032006c010c00101ae132c7678eb50942000406b84cb000e0ca457380c10042017468982f48037194c00cc0010c12020a009c02900a9002e000808705ee032404182ff03aa017a003c00700161b1c360833501c6003c0008109182a19a2005c0070ba2145413740078002343c00080070016006404180cf003e00a4328800f066a038c023805900b6009c26786690c26004c2608d6b0336152c5808068803309b4000400f96420002005c6090001001e7718000800b2b1c2248a248003) (ReplayFast.packedGroup 3 0x142f78629056604dc01f800d063229c400ec039009600dc1e68c7e8027010c031813b04560734018824504fd002e021800300c600240008015006a11ac0448013008a009c6ce87110e121d7c5d3809d026e29dc15986490bde181422484fb1c7e013c00540138006010c00985b709f6050c3f74017800600240088059089a11640194015800600f400a8017003a2a2a00bc007007a00045638d6b0e1e2e3c578801b000e00f400185db002a2b1c564802109a213ec0a18054800300041bb80028003006c01e80070006176c5128a1f00b6289c2db802f006a00b423589590032011c01d85230a66005c405864f168a)) (q (ReplayFast.packedGroup 2 0x1dc0008015006a0c0400d8019000a008c5498ad11b3a176c327865b0e221c3c3af8b8f002638fc27d8a610bde18a4159803f00a60c6400e8a72800b000c01e8043000e002400880770002005401a8301007614b400d80190052023c005802b152211c46ce85db0c9e196c388870f0ebe2e3c0098e3f09f6) (ReplayFast.packedGroup 0 0x10400f800f002e001c00180090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26708 : (runProg 6 (evenMask 217) (s26708,get4 s26708 0) p26708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h38 h54 h55 h74 h85 h99 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s26708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z764,Z6926,Z764,Z764⟩,Z1528,Z2577⟩,⟨⟨(R Z190 u100 100),Z5005,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z914,Z7434,Z914,Z914⟩,(R (R Z1762 u97 97) u100 100),(R u121 Z2978 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5172,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1117 u21 21) u54 54),(R (R Z2140 u10 10) u44 44),Z3352⟩,⟨⟨(R Z665 u69 69),Z6362,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1329,Z2374,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4761 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,Z7010,Z784,Z784⟩,(R u27 Z1554 27),(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R Z295 u69 69),Z5074,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z964 91),(R (R Z7554 u54 54) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1892 101),(R u57 Z3110 57)⟩,⟨⟨(R u74 Z511 74),Z5201,(R u74 Z511 74),(R u74 Z511 74)⟩,(R u55 Z1167 55),(R u74 Z2163 74),Z3401⟩,⟨⟨(R Z694 u10 10),(R (R Z6557 u54 54) u118 118),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u91 Z1381 91),Z2409,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4788 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z815,Z7122,Z815,Z815⟩,Z1617,(R u55 Z2827 55)⟩,⟨⟨(R Z350 u69 69),Z5098,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1011 u52 52),Z7743,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u55 (R u37 Z1972 37) 55),(R u128 Z3187 128)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z6017 u54 54) u118 118),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R Z1222 u8 8),(R (R u108 Z2272 108) u124 124),Z3470⟩,⟨⟨Z713,Z6725,Z713,Z713⟩,(R u27 Z1402 27),Z2463,Z3778⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4849 u8 8) u100 100),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 (R u65 Z875 65) 85),Z7347,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1649,(R u121 Z2934 121)⟩,⟨⟨Z394,(R Z5135 u124 124),Z394,Z394⟩,Z1036,Z2053,(R u128 Z3306 128)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z6159 u54 54) u118 118),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1247,(R u101 Z2316 101),Z3563⟩,⟨⟨Z737,(R (R Z6803 u54 54) u118 118),Z737,Z737⟩,(R u85 Z1482 85),(R u128 Z2481 128),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4035 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z770,Z6935,Z770,Z770⟩,Z1537,Z2587⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5058,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z924,Z7447,Z924,Z924⟩,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),Z5176,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1126 85),(R u108 (R u74 Z2147 74) 108),Z3372⟩,⟨⟨(R Z670 u69 69),(R (R Z6392 u54 54) u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u74 Z1345 74),Z2379,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4766 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,Z7056,Z796,Z796⟩,(R u27 Z1570 27),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨Z300,Z5079,Z300,Z300⟩,⟨(R u91 Z973 91),Z7647,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z3136 121)⟩,⟨⟨(R u27 Z531 27),Z5352,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1177 85),(R (R Z2194 u35 35) u44 44),Z3433⟩,⟨⟨Z701,(R (R Z6617 u54 54) u118 118),Z701,Z701⟩,(R u91 Z1387 91),Z2430,Z3742⟩⟩,⟨⟨⟨Z88,(R (R Z4796 u8 8) u124 124),Z88,Z88⟩,⟨Z824,(R (R Z7160 u54 54) u118 118),Z824,Z824⟩,(R Z1631 u64 64),(R u55 Z2832 55)⟩,⟨⟨Z382,Z5103,Z382,Z382⟩,⟨(R u116 Z1019 116),(R (R Z7760 u54 54) u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1986 101),(R u128 Z3197 128)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6044,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R Z1227 u8 8),Z2276,Z3479⟩,⟨⟨Z717,Z6733,Z717,Z717⟩,(R u91 Z1422 91),(R u128 (R u108 Z2467 108) 128),Z3822⟩⟩,⟨⟨⟨Z150,(R (R Z4864 u8 8) u100 100),Z150,Z150⟩,⟨Z890,Z7357,Z890,Z890⟩,Z1653,(R u121 Z2943 121)⟩,⟨⟨Z398,Z5141,Z398,Z398⟩,(R u85 Z1077 85),Z2061,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u108 Z611 108),Z6248,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1251,Z2325,Z3575⟩,⟨⟨Z744,(R (R Z6836 u54 54) u118 118),Z744,Z744⟩,(R u85 Z1493 85),(R u121 Z2523 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4752 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R (R Z6956 u54 54) u118 118),Z774,Z774⟩,Z1541,(R u116 (R u99 Z2623 99) 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5064,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z930,(R (R Z7476 u54 54) u118 118),Z930,Z930⟩,Z1831,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z499 74),Z5181,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1133,(R u108 Z2154 108),Z3378⟩,⟨⟨Z675,(R (R Z6483 u54 54) u118 118),Z675,Z675⟩,(R u74 Z1350 74),Z2392,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4772 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z802 u8 8),Z7071,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u91 Z1586 91),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z324 u8 8),Z5086,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z982 91),(R (R Z7675 u54 54) u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1936 101),(R u121 Z3143 121)⟩,⟨⟨(R u91 Z550 91),(R Z5847 u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1188 85),(R u108 Z2203 108),Z3441⟩,⟨⟨Z705,(R (R Z6661 u54 54) u118 118),Z705,Z705⟩,(R u91 Z1391 91),Z2434,Z3750⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4803 u8 8) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z828,Z7301,Z828,Z828⟩,(R u128 Z1641 128),(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z386,Z5109,Z386,Z386⟩,⟨Z1027,(R (R Z7834 u54 54) u118 118),Z1027,Z1027⟩,(R u101 Z1999 101),Z3211⟩,⟨⟨Z596,Z6083,Z596,Z596⟩,Z1235,(R u37 Z2291 37),Z3496⟩,⟨⟨Z726,Z6771,Z726,Z726⟩,(R u91 Z1428 91),(R u128 (R u108 Z2473 108) 128),Z3833⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4890 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z904,(R (R Z7385 u54 54) u118 118),Z904,Z904⟩,Z1726,(R u57 Z2950 57)⟩,⟨⟨Z402,(R Z5155 u100 100),Z402,Z402⟩,(R u85 (R Z1092 u69 69) 85),(R u57 Z2074 57),Z3317⟩,⟨⟨Z631,Z6303,Z631,Z631⟩,(R u57 (R u27 Z1267 27) 57),Z2342,Z3593⟩,⟨⟨Z753,(R (R Z6871 u54 54) u118 118),Z753,Z753⟩,Z1502,Z2551,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4756 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z6986,Z778,Z778⟩,Z1548,(R u116 Z2677 116)⟩,⟨⟨Z287,(R Z5070 u124 124),Z287,Z287⟩,⟨Z934,(R (R Z7519 u54 54) u118 118),Z934,Z934⟩,(R u37 Z1885 37),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z507 74),Z5189,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1148,(R u108 (R u74 Z2158 74) 108),Z3385⟩,⟨⟨Z685,(R (R Z6522 u54 54) u118 118),Z685,Z685⟩,(R u27 Z1365 27),Z2404,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4782 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z808,(R (R Z7092 u54 54) u118 118),Z808,Z808⟩,(R u91 Z1596 91),(R u55 Z2815 55)⟩,⟨⟨Z345,Z5093,Z345,Z345⟩,⟨Z995,(R (R Z7709 u54 54) u118 118),Z995,Z995⟩,Z1958,Z3158⟩,⟨⟨Z560,Z5986,Z560,Z560⟩,Z1203,(R u108 Z2250 108),Z3447⟩,⟨⟨(R u74 Z709 74),(R (R Z6678 u54 54) u118 118),(R u74 Z709 74),(R u74 Z709 74)⟩,(R u27 Z1395 27),Z2444,Z3757⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4822 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u65 Z859 65),Z7337,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u128 Z1645 128),(R u57 Z2916 57)⟩,⟨⟨Z390,Z5129,Z390,Z390⟩,(R u116 Z1031 116),(R (R Z2033 u8 8) u38 38),(R Z3263 u119 119)⟩,⟨⟨(R u74 Z603 74),(R (R Z6092 u54 54) u118 118),(R u74 Z603 74),(R u74 Z603 74)⟩,Z1239,(R u101 Z2307 101),Z3530⟩,⟨⟨Z732,Z6782,Z732,Z732⟩,(R Z1473 u21 21),(R u128 Z2477 128),Z3840⟩⟩,⟨⟨⟨Z172,Z4914,Z172,Z172⟩,⟨Z909,Z7426,Z909,Z909⟩,(R Z1737 u38 38),(R u57 Z2954 57)⟩,⟨⟨Z406,(R Z5162 u124 124),Z406,Z406⟩,Z1106,(R Z2112 u97 97),Z3327⟩,⟨⟨Z644,(R (R Z6337 u54 54) u118 118),Z644,Z644⟩,(R u121 (R u91 Z1293 91) 121),(R Z2351 u38 38),Z3614⟩,⟨⟨Z758,Z6917,Z758,Z758⟩,Z1509,(R (R Z2564 u52 52) u54 54),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3985 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z765,Z6927,Z765,Z765⟩,Z1531,(R u116 Z2581 116)⟩,⟨⟨(R Z191 u100 100),Z5038,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z918,Z7438,Z918,Z918⟩,(R Z1763 u97 97),(R u121 Z2979 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5173,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u85 Z1122 85),(R (R Z2143 u10 10) u44 44),Z3353⟩,⟨⟨(R Z666 u69 69),(R (R Z6389 u54 54) u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1330 u10 10),Z2376,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4762 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,(R (R Z7013 u54 54) u118 118),Z787,Z787⟩,(R u27 Z1558 27),(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨(R Z296 u69 69),Z5076,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z967 91),(R (R Z7558 u54 54) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1895 101),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z515 27),Z5316,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u55 Z1168 55),Z2170,Z3403⟩,⟨⟨(R u74 Z698 74),(R (R Z6558 u54 54) u118 118),(R u74 Z698 74),(R u74 Z698 74)⟩,(R u91 Z1383 91),Z2421,Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4789 u8 8) u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z816,(R (R Z7125 u54 54) u118 118),Z816,Z816⟩,Z1620,(R u55 Z2829 55)⟩,⟨⟨(R Z352 u69 69),(R Z5099 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1014 u52 52),(R (R Z7745 u54 54) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z1973 37),(R u128 Z3188 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z6018 u54 54) u118 118),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R Z1224 u8 8),(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3471⟩,⟨⟨(R u74 Z714 74),Z6726,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u27 Z1403 27),(R u128 Z2464 128),Z3780⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4853 u8 8),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z883,(R (R Z7350 u54 54) u118 118),Z883,Z883⟩,(R u128 Z1650 128),(R u121 Z2935 121)⟩,⟨⟨Z395,Z5136,Z395,Z395⟩,(R u85 Z1069 85),(R Z2058 u100 100),(R u128 Z3310 128)⟩,⟨⟨Z608,(R (R Z6160 u54 54) u118 118),Z608,Z608⟩,Z1248,(R u101 Z2317 101),Z3564⟩,⟨⟨Z738,Z6823,Z738,Z738⟩,Z1483,(R u57 Z2490 57),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4561 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z771,Z6940,Z771,Z771⟩,Z1538,(R Z2592 u118 118)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5059,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z925,(R (R Z7450 u54 54) u118 118),Z925,Z925⟩,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z488 74),Z5177,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u85 Z1127 85),Z2148,Z3373⟩,⟨⟨Z671,Z6476,Z671,Z671⟩,(R u74 Z1347 74),Z2380,Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4767 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z798 u8 8),(R (R Z7065 u54 54) u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u91 Z1580 91),Z2700⟩,⟨⟨(R Z321 u8 8),Z5081,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z7649 u54 54) u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨(R u91 Z541 91),(R Z5400 u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1180,(R u108 Z2197 108),Z3436⟩,⟨⟨(R u74 Z702 74),(R (R Z6618 u54 54) u118 118),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u91 Z1388 91),Z2431,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4800 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z825,(R (R Z7164 u54 54) u118 118),Z825,Z825⟩,Z1634,Z2859⟩,⟨⟨Z383,Z5106,Z383,Z383⟩,⟨(R u116 Z1022 116),Z7803,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1988 101),(R u128 Z3200 128)⟩,⟨⟨(R u74 Z592 74),Z6060,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1228,(R u37 Z2278 37),Z3489⟩,⟨⟨Z721,Z6743,Z721,Z721⟩,(R u91 Z1423 91),(R u108 Z2468 108),Z3823⟩⟩,⟨⟨⟨Z156,(R Z4869 u8 8),Z156,Z156⟩,⟨Z896,(R (R Z7359 u54 54) u118 118),Z896,Z896⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2945 121)⟩,⟨⟨Z399,Z5144,Z399,Z399⟩,(R u85 Z1079 85),(R Z2062 u100 100),(R u128 Z3314 128)⟩,⟨⟨Z618,(R (R Z6282 u54 54) u118 118),Z618,Z618⟩,Z1252,Z2329,Z3578⟩,⟨⟨Z749,(R (R Z6845 u54 54) u118 118),Z749,Z749⟩,Z1496,(R u121 Z2525 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4753 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,Z6976,Z775,Z775⟩,Z1543,(R u116 (R u99 Z2630 99) 116)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5066,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z931,(R (R Z7480 u54 54) u118 118),Z931,Z931⟩,(R (R (R Z1842 u35 35) u44 44) u52 52),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z501 74),Z5182,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1135,(R u108 Z2155 108),Z3380⟩,⟨⟨Z679,(R (R Z6484 u54 54) u118 118),Z679,Z679⟩,(R u74 Z1352 74),Z2398,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4773 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z803 u8 8),Z7076,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1590 91),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z5087,Z331,Z331⟩,⟨Z989,(R (R Z7679 u54 54) u118 118),Z989,Z989⟩,(R u101 Z1938 101),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z554 91),Z5954,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1199 u119 119),(R u108 (R u99 Z2205 99) 108),Z3443⟩,⟨⟨Z706,(R (R Z6662 u54 54) u118 118),Z706,Z706⟩,(R u91 Z1392 91),Z2435,Z3752⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4806 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z829,(R (R Z7304 u54 54) u118 118),Z829,Z829⟩,(R u128 Z1642 128),(R u116 Z2904 116)⟩,⟨⟨Z387,(R Z5112 u124 124),Z387,Z387⟩,(R u116 Z1028 116),Z2011,(R Z3234 u64 64)⟩,⟨⟨(R u108 Z598 108),(R (R Z6089 u54 54) u118 118),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1236,(R u37 Z2294 37),Z3508⟩,⟨⟨Z728,Z6773,Z728,Z728⟩,(R Z1446 u124 124),(R u108 Z2474 108),Z3835⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4898 u8 8) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z906,(R (R Z7389 u54 54) u118 118),Z906,Z906⟩,(R Z1733 u38 38),(R u57 Z2951 57)⟩,⟨⟨Z403,(R Z5156 u100 100),Z403,Z403⟩,(R u85 (R Z1093 u69 69) 85),(R u121 Z2093 121),Z3319⟩,⟨⟨Z640,Z6304,Z640,Z640⟩,(R u57 (R u27 Z1269 27) 57),Z2345,Z3596⟩,⟨⟨Z754,(R (R Z6875 u54 54) u118 118),Z754,Z754⟩,Z1504,Z2561,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4757 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z6989 u54 54) u118 118),Z780,Z780⟩,Z1550,(R u116 Z2680 116)⟩,⟨⟨Z288,Z5071,Z288,Z288⟩,⟨Z935,Z7523,Z935,Z935⟩,(R (R u37 Z1888 37) u38 38),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u74 Z508 74),(R Z5190 u124 124),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u55 Z1155 55),(R u108 (R u74 Z2159 74) 108),Z3386⟩,⟨⟨Z686,(R (R Z6523 u54 54) u118 118),Z686,Z686⟩,(R u27 Z1377 27),Z2406,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4784 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z809,Z7112,Z809,Z809⟩,(R u91 Z1597 91),(R u55 Z2816 55)⟩,⟨⟨(R Z347 u69 69),Z5095,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1000,(R (R Z7720 u54 54) u118 118),Z1000,Z1000⟩,(R u37 Z1960 37),Z3168⟩,⟨⟨Z565,Z5990,Z565,Z565⟩,Z1205,(R u108 Z2253 108),Z3451⟩,⟨⟨(R u74 Z710 74),(R (R Z6680 u54 54) u118 118),(R u74 Z710 74),(R u74 Z710 74)⟩,(R u27 Z1398 27),Z2450,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4827 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 (R u65 Z862 65) 85),Z7338,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1646,(R u57 Z2929 57)⟩,⟨⟨Z391,Z5131,Z391,Z391⟩,(R u116 Z1033 116),(R (R Z2034 u8 8) u38 38),(R u128 Z3292 128)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6124,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1241,(R u101 Z2310 101),Z3545⟩,⟨⟨Z733,Z6787,Z733,Z733⟩,(R u85 Z1475 85),(R u128 (R u108 Z2478 108) 128),Z3841⟩⟩,⟨⟨⟨Z184,Z4945,Z184,Z184⟩,⟨Z910,Z7428,Z910,Z910⟩,(R (R Z1759 u97 97) u100 100),(R u57 Z2955 57)⟩,⟨⟨(R u1 Z417 1),Z5163,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1107,Z2117,Z3337⟩,⟨⟨Z647,(R (R Z6338 u54 54) u118 118),Z647,Z647⟩,(R u121 (R u91 Z1295 91) 121),(R Z2353 u38 38),Z3619⟩,⟨⟨Z759,Z6920,Z759,Z759⟩,Z1515,(R (R Z2567 u52 52) u54 54),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3987 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z766,(R (R Z6929 u54 54) u118 118),Z766,Z766⟩,Z1533,(R u116 Z2582 116)⟩,⟨⟨(R Z192 u100 100),(R Z5039 u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z920,(R (R Z7441 u54 54) u118 118),Z920,Z920⟩,(R u99 Z1811 99),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z443 65),Z5174,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1123 85),(R u108 Z2144 108),Z3355⟩,⟨⟨(R Z668 u69 69),(R (R Z6390 u54 54) u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1331 u10 10),Z2377,Z3637⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4764 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z790,(R (R Z7024 u54 54) u118 118),Z790,Z790⟩,(R u27 Z1564 27),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨(R Z297 u69 69),Z5077,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z970 91),(R (R Z7640 u54 54) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z518 27),Z5341,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1175 85),(R (R Z2191 u35 35) u44 44),Z3408⟩,⟨⟨Z699,(R (R Z6559 u54 54) u118 118),Z699,Z699⟩,(R u91 Z1384 91),Z2427,Z3713⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4793 u8 8),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z820,(R (R Z7134 u54 54) u118 118),Z820,Z820⟩,Z1623,(R u55 Z2830 55)⟩,⟨⟨Z380,Z5100,Z380,Z380⟩,⟨Z1016,Z7754,Z1016,Z1016⟩,(R u55 (R u37 Z1974 37) 55),Z3194⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z6019 u54 54) u118 118),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R Z1225 u8 8),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3472⟩,⟨⟨(R u74 Z715 74),(R (R Z6728 u54 54) u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u27 Z1404 27),Z2465,Z3784⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4860 u8 8) u100 100),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z884,Z7354,Z884,Z884⟩,(R u128 Z1651 128),(R u121 Z2936 121)⟩,⟨⟨Z396,Z5137,Z396,Z396⟩,(R u85 Z1072 85),(R Z2059 u100 100),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u108 Z609 108),Z6245,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1249,(R u101 Z2320 101),Z3572⟩,⟨⟨Z739,(R (R Z6826 u54 54) u118 118),Z739,Z739⟩,(R u85 Z1487 85),(R u57 Z2497 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4747 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z772,Z6941,Z772,Z772⟩,Z1539,Z2594⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5061,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z927,Z7462,Z927,Z927⟩,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z491 74),Z5179,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u85 Z1129 85),(R u74 Z2150 74),Z3375⟩,⟨⟨Z673,(R (R Z6481 u54 54) u118 118),Z673,Z673⟩,Z1348,Z2381,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4769 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z799 u8 8),Z7068,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1584 91),(R u55 (R u37 Z2712 37) 55)⟩,⟨⟨(R Z322 u8 8),Z5084,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z979 91),(R (R Z7664 u54 54) u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z544 91),Z5568,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1182,(R u108 (R u99 Z2198 99) 108),Z3437⟩,⟨⟨(R u74 Z703 74),(R (R Z6619 u54 54) u118 118),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u91 Z1389 91),Z2432,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4801 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z826,Z7296,Z826,Z826⟩,(R u128 Z1636 128),(R u55 Z2869 55)⟩,⟨⟨Z384,Z5107,Z384,Z384⟩,⟨(R u116 Z1025 116),(R (R Z7805 u54 54) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 (R u99 Z1995 99) 101),Z3203⟩,⟨⟨(R u74 Z593 74),Z6070,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1232,(R u37 Z2285 37),Z3491⟩,⟨⟨Z724,(R (R Z6745 u54 54) u118 118),Z724,Z724⟩,(R u91 Z1425 91),(R u128 Z2469 128),Z3824⟩⟩,⟨⟨⟨Z161,(R Z4874 u8 8),Z161,Z161⟩,⟨Z898,Z7371,Z898,Z898⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2948 57)⟩,⟨⟨Z400,(R Z5148 u100 100),Z400,Z400⟩,(R u85 (R Z1089 u69 69) 85),(R Z2063 u100 100),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z619,(R (R Z6284 u54 54) u118 118),Z619,Z619⟩,Z1253,Z2333,Z3579⟩,⟨⟨Z751,(R (R Z6860 u54 54) u118 118),Z751,Z751⟩,Z1500,(R Z2537 u97 97),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4754 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,Z6977,Z776,Z776⟩,Z1544,(R u99 Z2636 99)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5067,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z932,Z7504,Z932,Z932⟩,(R (R (R Z1843 u35 35) u44 44) u52 52),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z504 74),(R Z5187 u124 124),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1138,(R u108 (R u74 Z2156 74) 108),Z3382⟩,⟨⟨Z680,Z6512,Z680,Z680⟩,(R u74 Z1353 74),Z2401,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4777 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,(R (R Z7079 u54 54) u118 118),Z804,Z804⟩,(R u91 Z1591 91),(R u55 Z2808 55)⟩,⟨⟨Z334,Z5088,Z334,Z334⟩,⟨Z990,Z7691,Z990,Z990⟩,(R u101 Z1940 101),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),Z5970,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1201,(R u99 Z2207 99),Z3445⟩,⟨⟨Z707,(R (R Z6663 u54 54) u118 118),Z707,Z707⟩,(R u91 Z1393 91),Z2437,Z3754⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4809 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z830,Z7308,Z830,Z830⟩,Z1643,(R u128 Z2905 128)⟩,⟨⟨Z388,Z5113,Z388,Z388⟩,Z1029,Z2028,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z600 108),(R (R Z6090 u54 54) u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1237,(R u37 Z2296 37),Z3509⟩,⟨⟨Z729,Z6774,Z729,Z729⟩,Z1447,(R u128 Z2475 128),Z3837⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4905,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z907,Z7403,Z907,Z907⟩,(R Z1734 u38 38),(R u57 Z2952 57)⟩,⟨⟨Z404,Z5158,Z404,Z404⟩,(R u85 (R Z1094 u69 69) 85),(R u121 Z2096 121),Z3321⟩,⟨⟨Z642,Z6308,Z642,Z642⟩,(R u57 (R u27 Z1270 27) 57),Z2348,Z3603⟩,⟨⟨Z755,Z6889,Z755,Z755⟩,Z1506,(R (R Z2562 u52 52) u54 54),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4758 u8 8) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z781,Z6995,Z781,Z781⟩,Z1552,(R u116 Z2686 116)⟩,⟨⟨Z289,Z5072,Z289,Z289⟩,⟨(R u27 Z938 27),(R (R Z7528 u54 54) u118 118),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u101 Z1889 101),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z509 74),(R Z5191 u124 124),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u55 Z1157 55),Z2160,Z3388⟩,⟨⟨Z687,(R (R Z6524 u54 54) u118 118),Z687,Z687⟩,(R u91 Z1378 91),Z2407,Z3694⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4786 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z811,Z7113,Z811,Z811⟩,(R u91 Z1598 91),(R u55 Z2821 55)⟩,⟨⟨(R Z348 u69 69),Z5096,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1001,(R (R Z7724 u54 54) u118 118),Z1001,Z1001⟩,(R u55 (R u37 Z1961 37) 55),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z570,Z6006,Z570,Z570⟩,Z1208,(R u108 Z2256 108),Z3463⟩,⟨⟨Z711,Z6715,Z711,Z711⟩,(R u27 Z1400 27),(R (R Z2458 u44 44) u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4828 u8 8) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u65 Z866 65),(R (R Z7340 u54 54) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u128 Z1647 128),(R u121 Z2930 121)⟩,⟨⟨Z392,Z5132,Z392,Z392⟩,(R u116 Z1034 116),(R (R Z2035 u8 8) u38 38),(R u128 Z3299 128)⟩,⟨⟨(R u74 Z605 74),(R (R Z6157 u54 54) u118 118),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1243,(R u101 Z2311 101),Z3546⟩,⟨⟨Z734,Z6788,Z734,Z734⟩,Z1476,(R u108 Z2479 108),Z3854⟩⟩,⟨⟨⟨Z188,(R Z4956 u100 100),Z188,Z188⟩,⟨Z911,Z7429,Z911,Z911⟩,(R (R Z1760 u97 97) u100 100),(R u57 Z2956 57)⟩,⟨⟨(R Z429 u10 10),Z5164,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1109,Z2122,Z3341⟩,⟨⟨Z656,(R (R Z6339 u54 54) u118 118),Z656,Z656⟩,(R u121 (R u91 Z1296 91) 121),(R Z2354 u38 38),Z3620⟩,⟨⟨Z760,Z6921,Z760,Z760⟩,Z1521,(R u116 Z2570 116),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4033 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z768,Z6934,Z768,Z768⟩,Z1534,(R u116 Z2583 116)⟩,⟨⟨(R Z193 u100 100),Z5057,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z921,Z7445,Z921,Z921⟩,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z447 65),(R Z5175 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1124 85),(R u108 Z2145 108),Z3359⟩,⟨⟨(R Z669 u69 69),(R (R Z6391 u54 54) u118 118),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1344,Z2378,Z3639⟩⟩,⟨⟨⟨Z35,(R (R Z4765 u8 8) u124 124),Z35,Z35⟩,⟨Z793,(R (R Z7028 u54 54) u118 118),Z793,Z793⟩,(R u27 Z1566 27),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨⟨(R Z298 u69 69),(R Z5078 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z971 91),Z7644,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1901 101),(R u121 Z3132 121)⟩,⟨⟨(R u27 Z524 27),Z5345,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u85 Z1176 85),(R Z2193 u44 44),Z3432⟩,⟨⟨Z700,(R (R Z6560 u54 54) u118 118),Z700,Z700⟩,(R u91 Z1385 91),Z2429,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4795 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z822,(R (R Z7149 u54 54) u118 118),Z822,Z822⟩,(R Z1628 u64 64),(R u55 Z2831 55)⟩,⟨⟨Z381,Z5101,Z381,Z381⟩,⟨Z1018,(R (R Z7756 u54 54) u118 118),Z1018,Z1018⟩,(R u101 (R u99 Z1985 99) 101),(R u128 Z3196 128)⟩,⟨⟨(R Z590 u44 44),(R (R Z6020 u54 54) u118 118),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1226 u8 8),(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3475⟩,⟨⟨(R u74 Z716 74),Z6732,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u91 Z1421 91),(R u108 Z2466 108),Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4861 u8 8) u100 100),Z141,Z141⟩,⟨Z887,Z7356,Z887,Z887⟩,(R u128 Z1652 128),(R u121 Z2941 121)⟩,⟨⟨Z397,(R Z5138 u100 100),Z397,Z397⟩,(R u85 Z1073 85),(R Z2060 u100 100),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u108 Z610 108),Z6247,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1250,(R u101 Z2322 101),Z3574⟩,⟨⟨Z742,Z6833,Z742,Z742⟩,(R u85 Z1488 85),(R u121 Z2516 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4751 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z773,(R (R Z6943 u54 54) u118 118),Z773,Z773⟩,Z1540,(R (R Z2618 u35 35) u52 52)⟩,⟨⟨Z247,(R Z5063 u100 100),Z247,Z247⟩,⟨Z929,(R (R Z7465 u54 54) u118 118),Z929,Z929⟩,(R u99 (R Z1817 u97 97) 99),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z497 74),(R Z5180 u124 124),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1132,(R u74 Z2152 74),Z3376⟩,⟨⟨Z674,(R (R Z6482 u54 54) u118 118),Z674,Z674⟩,(R u74 Z1349 74),Z2382,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4771 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z801 u8 8),Z7070,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1585 91),(R u55 (R u37 Z2714 37) 55)⟩,⟨⟨(R Z323 u8 8),(R Z5085 u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z980 91),Z7673,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1935 101),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z546 91),(R Z5770 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1186 85),(R u108 (R u99 Z2201 99) 108),Z3439⟩,⟨⟨(R u74 Z704 74),(R (R Z6620 u54 54) u118 118),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u91 Z1390 91),Z2433,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4802 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z827,Z7297,Z827,Z827⟩,Z1640,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z385,Z5108,Z385,Z385⟩,⟨Z1026,(R (R Z7809 u54 54) u118 118),Z1026,Z1026⟩,(R u101 (R u99 Z1997 99) 101),(R Z3209 u118 118)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z6080,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1233,(R u37 Z2290 37),Z3495⟩,⟨⟨Z725,Z6768,Z725,Z725⟩,(R u91 Z1426 91),(R u108 Z2472 108),Z3830⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4887 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z901,(R (R Z7374 u54 54) u118 118),Z901,Z901⟩,Z1712,(R u57 Z2949 57)⟩,⟨⟨Z401,(R Z5150 u100 100),Z401,Z401⟩,(R u85 (R Z1091 u69 69) 85),(R u57 Z2067 57),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z625,Z6301,Z625,Z625⟩,(R u57 (R u27 Z1258 27) 57),Z2341,Z3589⟩,⟨⟨Z752,Z6869,Z752,Z752⟩,Z1501,Z2541,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4755 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R (R Z6979 u54 54) u118 118),Z777,Z777⟩,Z1547,(R u116 Z2674 116)⟩,⟨⟨(R Z272 u38 38),Z5069,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z933,(R (R Z7509 u54 54) u118 118),Z933,Z933⟩,(R u37 Z1880 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z506 74),Z5188,(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1147 u118 118),(R u108 Z2157 108),Z3384⟩,⟨⟨Z681,(R (R Z6521 u54 54) u118 118),Z681,Z681⟩,Z1355,Z2403,Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4780 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z806,Z7090,Z806,Z806⟩,(R u91 Z1592 91),(R u55 Z2810 55)⟩,⟨⟨Z343,(R Z5092 u100 100),Z343,Z343⟩,⟨Z992,(R (R Z7694 u54 54) u118 118),Z992,Z992⟩,(R Z1957 u118 118),Z3155⟩,⟨⟨(R u91 Z557 91),Z5974,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1202,Z2209,Z3446⟩,⟨⟨(R u74 Z708 74),(R (R Z6664 u54 54) u118 118),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1394,Z2439,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4811 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z852 u21 21),(R (R Z7317 u54 54) u118 118),(R Z852 u21 21),(R Z852 u21 21)⟩,Z1644,(R u57 Z2915 57)⟩,⟨⟨Z389,Z5114,Z389,Z389⟩,(R u116 Z1030 116),(R Z2032 u38 38),(R u128 Z3247 128)⟩,⟨⟨(R u74 Z602 74),(R (R Z6091 u54 54) u118 118),(R u74 Z602 74),(R u74 Z602 74)⟩,Z1238,(R u101 Z2304 101),Z3512⟩,⟨⟨Z731,(R (R Z6776 u54 54) u118 118),Z731,Z731⟩,(R Z1469 u21 21),Z2476,Z3839⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4911 u100 100),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z908,(R (R Z7408 u54 54) u118 118),Z908,Z908⟩,(R Z1735 u38 38),(R u57 Z2953 57)⟩,⟨⟨Z405,Z5159,Z405,Z405⟩,Z1095,(R u121 Z2102 121),Z3322⟩,⟨⟨Z643,Z6328,Z643,Z643⟩,(R u121 (R u91 Z1284 91) 121),(R Z2350 u38 38),Z3613⟩,⟨⟨Z757,(R (R Z6898 u54 54) u118 118),Z757,Z757⟩,Z1507,(R (R Z2563 u52 52) u54 54),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4759 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R (R Z6998 u54 54) u118 118),Z783,Z783⟩,Z1553,(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨⟨(R Z294 u69 69),Z5073,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z941 27),(R (R Z7543 u54 54) u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1891 101),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z510 74),Z5192,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u55 Z1158 55),(R u74 Z2161 74),Z3390⟩,⟨⟨Z691,Z6550,Z691,Z691⟩,(R u91 Z1379 91),Z2408,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4787 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z812,(R (R Z7115 u54 54) u118 118),Z812,Z812⟩,Z1606,(R u55 Z2824 55)⟩,⟨⟨(R Z349 u69 69),Z5097,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1003,Z7742,Z1003,Z1003⟩,(R u37 Z1962 37),(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z582,Z6010,Z582,Z582⟩,Z1212,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3469⟩,⟨⟨Z712,Z6716,Z712,Z712⟩,(R u27 Z1401 27),(R u108 Z2462 108),Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4834 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z7343,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u128 Z1648 128),(R u121 Z2933 121)⟩,⟨⟨Z393,Z5134,Z393,Z393⟩,(R u116 Z1035 116),Z2052,(R u128 Z3305 128)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z6158 u54 54) u118 118),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1244,(R u101 Z2313 101),Z3550⟩,⟨⟨Z735,(R (R Z6790 u54 54) u118 118),Z735,Z735⟩,(R u85 Z1481 85),(R u128 (R u108 Z2480 108) 128),Z3858⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4984,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z913,(R (R Z7431 u54 54) u118 118),Z913,Z913⟩,(R (R Z1761 u97 97) u100 100),(R u121 Z2977 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5171,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1112,Z2134,Z3351⟩,⟨⟨Z660,(R (R Z6340 u54 54) u118 118),Z660,Z660⟩,Z1307,Z2361,Z3632⟩,⟨⟨Z761,Z6924,Z761,Z761⟩,Z1527,(R u116 Z2571 116),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26708 ok26708)
