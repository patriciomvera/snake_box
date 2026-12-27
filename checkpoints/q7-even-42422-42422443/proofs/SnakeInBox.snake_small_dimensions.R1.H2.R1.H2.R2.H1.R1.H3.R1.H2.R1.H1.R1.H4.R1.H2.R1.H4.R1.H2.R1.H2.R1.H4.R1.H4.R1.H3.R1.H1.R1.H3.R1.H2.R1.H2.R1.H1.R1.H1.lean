import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 990900775847247886) (lf 57349)) (node (lf 123708011454617) (lf 1080959577409585198) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 9150449846254446313516) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 1112510066051481648) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 221195) (lf 141304224686273) (lf 8117288053041151606810) (lf 221195)) (node (lf 89462576903014139050622984) (lf 9298113859841822457880) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15369674953) (lf 8855301948771138011194) (lf 15369674953) (lf 15369674953)) (node (lf 7584145449) (lf 140746616209416) (lf 7584145449) (lf 7584145449))) (node (node (lf 7822230220957683957892) (lf 3359031) (lf 1062939679261327396) (lf 7822230220957683957892)) (node (lf 7583834161) (lf 8412670146501176623132) (lf 7583834161) (lf 7583834161)) (node (lf 7449731087) (lf 9298185950421209350228) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090855) (lf 6936714439023520940044) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85837127663781805736230924) (lf 3482023) (lf 8781713125362212110384) (lf 85837127663781805736230924)) (node (lf 3825639449) (lf 7084333443002902364200) (lf 3825639449) (lf 3825639449)) (node (lf 103972048137830297584173128) (lf 806241099718197260) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8389566549) (lf 891794094777597966) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 115457138711704186634747966) (lf 999920069864292366) (lf 1204363)) (node (lf 55528357437477) (lf 1144019867797536832) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 9150593961442522431532) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 5682227753418909384712) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 2214715401) (lf 3514795) (lf 8781496940485470027802) (lf 2214715401)) (node (lf 59926672416805) (lf 7895918118056491204636) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 8855446063959214129210) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605658472488) (lf 693631310173945868) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1253401) (lf 3162439) (lf 122058407919676) (lf 1253401)) (node (lf 434227) (lf 8855464061865049227292) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 9298239994716249522262) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 130851279847436) (lf 1974385) (lf 1974385))) (node (node (lf 121508719763613) (lf 3416479) (lf 140746079010896) (lf 121508719763613)) (node (lf 16711622825) (lf 9371783751342576058408) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 1153057303689166860) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 999883785980035086) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074183301) (lf 70927023841401) (lf 720657309608706068) (lf 11074183301)) (node (lf 99517145063557) (lf 1080989264223535204) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 8486340039101441851438) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 846751500762988552) (lf 15772459235) (lf 15772459235))) (node (node (lf 10035244966473235529736) (lf 3227925) (lf 120957017227296) (lf 10035244966473235529736)) (node (lf 130303739076749) (lf 9150341751067296202780) (lf 130303739076749) (lf 130303739076749)) (node (lf 647245) (lf 8855446067257749012544) (lf 647245) (lf 647245)) (node (lf 68727060930605) (lf 6493920523659648335884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 828750302635278472) (lf 3342673) (lf 14898937944) (lf 828750302635278472)) (node (lf 101716973625493) (lf 9297915704756752678942) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 8657969233) (lf 891789697402585100) (lf 8657969233) (lf 8657969233))) (node (node (lf 86440483642843358226989070) (lf 810733699330375708) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738222026805) (lf 9371900844932887904296) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890978005) (lf 129754385448974) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754200477880) (lf 891802890870751246) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 79791760605869319544422404) (lf 70926620958785) (lf 8707655917696434176020) (lf 79791760605869319544422404)) (node (lf 11342766243) (lf 9150296712871999160344) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 8855301945472603127860) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024071) (lf 8191047997842755108872) (lf 6913024071) (lf 6913024071))) (node (node (lf 83417800140907063963435012) (lf 3490079) (lf 96768029491236) (lf 83417800140907063963435012)) (node (lf 130854635831471) (lf 9297942725255005323292) (lf 130854635831471) (lf 130854635831471)) (node (lf 6241787981) (lf 8855464086054305038408) (lf 6241787981) (lf 6241787981)) (node (lf 1135039063399366828) (lf 8117261023746805940236) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 33537051025429) (lf 3342687) (lf 8191246178216592326704) (lf 33537051025429)) (node (lf 1564857) (lf 9150593953745941037086) (lf 1564857) (lf 1564857)) (node (lf 53332287348809) (lf 1112511162878771208) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007251) (lf 1071933684510818316) (lf 2007251) (lf 2007251))) (node (node (lf 4362346527) (lf 1008898684836642856) (lf 4362346527) (lf 4362346527)) (node (lf 33538661785629) (lf 9298239969427482083368) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701855) (lf 12013830180) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 17180917774) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 1153030364848504846) (lf 155655)) (node (lf 1008911880453079192) (lf 1080962875944468532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905971885) (lf 9150485875051465343020) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329693) (lf 135802974240838) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 3020136461) (lf 141303956119745) (lf 103364428267546) (lf 3020136461)) (node (lf 97318121808009) (lf 9150548914451132366872) (lf 97318121808009) (lf 97318121808009)) (node (lf 125358554284164) (lf 9298059835337991585850) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121098341) (lf 8781442887394336833544) (lf 8121098341) (lf 8121098341))) (node (node (lf 5838675991) (lf 3359035) (lf 108863462883376) (lf 5838675991)) (node (lf 106114751783081) (lf 9371900838335818137628) (lf 106114751783081) (lf 106114751783081)) (node (lf 130856783569094) (lf 9150666041026793046100) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203907735759) (lf 8117306059743079727116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121506840682651) (lf 3539315) (lf 1071960072789884988) (lf 121506840682651)) (node (lf 8120705081) (lf 8855220874082240544808) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 1112497969007476748) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 999880487445102606) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 141304358985951) (lf 1153043558988234766) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 1035944471856726100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 8855464070661142249516) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929471084095537184) (lf 6936606350433440595976) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 5436088335) (lf 3178765) (lf 999883785980477466) (lf 5436088335)) (node (lf 33538124849165) (lf 9297870667660967264284) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789254) (lf 9150611983537613340730) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742819) (lf 792710503452491788) (lf 7315742819) (lf 7315742819))) (node (node (lf 84628054252200188107210772) (lf 3293511) (lf 13288276038) (lf 84628054252200188107210772)) (node (lf 1482931) (lf 9150620974244193681436) (lf 1482931) (lf 1482931)) (node (lf 48933972369429) (lf 8855464099248444571744) (lf 48933972369429) (lf 48933972369429)) (node (lf 8657969263) (lf 792710505600253964) (lf 8657969263) (lf 8657969263))) (node (node (lf 121508719730829) (lf 3383707) (lf 1062971565098647632) (lf 121508719730829)) (node (lf 11584834534455804051482) (lf 9150449844055423057960) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810525) (lf 2023438) (lf 1810525) (lf 1810525)) (node (lf 2089207) (lf 10737680398) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1006706695) (lf 70927023808609) (lf 96766955749396) (lf 1006706695)) (node (lf 125906229502117) (lf 1080990363735162982) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 8855392014166615818286) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1053968771944571042) (lf 990866690986328072) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 10134659219) (lf 3375385) (lf 792721500716531744) (lf 10134659219)) (node (lf 1062946280693858444) (lf 7084324429206577840156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876623) (lf 9372026958916594040896) (lf 876623) (lf 876623)) (node (lf 110016824881924623630434348) (lf 666609716570521612) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85232590831888008332066826) (lf 3490139) (lf 122060555403356) (lf 85232590831888008332066826)) (node (lf 134702322458773) (lf 9150359766565317345310) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 8707754992490189996044) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606352326811) (lf 1008892087766876188) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504365) (lf 8412724196293774934056) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 98416626106394) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615675) (lf 999889283538255886) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 92919001325701) (lf 141304359002361) (lf 8781541973183208931348) (lf 92919001325701)) (node (lf 11745419427) (lf 8264916047727113371672) (lf 11745419427) (lf 11745419427)) (node (lf 106115288670369) (lf 8855401024664405458996) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 8707583853505326350344) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980840616371656237060) (lf 3309861) (lf 11006574628) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 8486313007608072929308) (lf 3288719405) (lf 3288719405)) (node (lf 6241755149) (lf 9150666034429723279432) (lf 6241755149) (lf 6241755149)) (node (lf 69826572574823) (lf 87970325725196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51131384569883) (lf 3195235) (lf 990888681219424304) (lf 51131384569883)) (node (lf 1564851) (lf 9150666011339979096094) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 98415686041612) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023635) (lf 8781641047976964751372) (lf 2023635) (lf 2023635))) (node (node (lf 6509830173) (lf 1116985075893731368) (lf 6509830173) (lf 6509830173)) (node (lf 95509714830349899516968988) (lf 9150368781461153497132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105784551419033653416149022) (lf 135800692539428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727329366077) (lf 96762929217550) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131196) (lf 129749620490254) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1026922978950807610) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 9150539918246993887276) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690018337) (lf 120958292295760) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 94567463469188) (lf 9482770506747171569856) (lf 120956614574106) (lf 94567463469188)) (node (lf 828759099802173604) (lf 9150593950447406153752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217821735768226848834) (lf 8486457139288823463994) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120999977) (lf 891787498379329544) (lf 8120999977) (lf 8120999977))) (node (node (lf 10268893319) (lf 3350935) (lf 122057602613296) (lf 10268893319)) (node (lf 132503030833321) (lf 9371909845535072895004) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510223433) (lf 9372062998708729348180) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 96766418878476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914386186381) (lf 3449251) (lf 1062958370958999622) (lf 103914386186381)) (node (lf 12953526453) (lf 7084360464600666636328) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 135799081926668) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 720660604922314766) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2483200005) (lf 140204578824415) (lf 6936669407425293664276) (lf 2483200005)) (node (lf 99517145063587) (lf 1080981565829988363) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 9298194935630231552044) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490593) (lf 8707493781512778776584) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5435924489) (lf 3293453) (lf 1153006175592841242) (lf 5435924489)) (node (lf 103915728511141) (lf 6641584557038233780252) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 9150666026733141884986) (lf 5436416071) (lf 5436416071)) (node (lf 16846266603) (lf 76971719639052) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929289) (lf 3244363) (lf 130855172161606) (lf 88520954929289)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 9150666047623862812768) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202545) (lf 8707655913298387664908) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8117414157133615939724) (lf 3178881) (lf 1153051255569743952) (lf 8117414157133615939724)) (node (lf 138001528627387) (lf 9150485872852442087464) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057741) (lf 135802302988302) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121131097) (lf 87966299193358) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 10134560903) (lf 70927023611969) (lf 9932832788) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1144052853146370172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268019740704) (lf 9298194936729743179822) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 1152996279987585032) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161207443) (lf 3162395) (lf 8117414157129253093408) (lf 14161207443)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385855844362) (lf 8855392028460266979400) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104396091621) (lf 9445399575458545303564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8043618172539944263818) (lf 3277149) (lf 129757271130206) (lf 8043618172539944263818)) (node (lf 9002839869819446395028) (lf 9298023791147809767454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1112466082901360648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753663541484) (lf 990868890010124300) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 999887088878043286) (lf 1116978478823964700) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570860077) (lf 8486529186987256873000) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008927827197329564) (lf 1112479278651703328) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599019) (lf 12616957966) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 900803497552822404) (lf 141304358969569) (lf 1062930883168305172) (lf 900803497552822404)) (node (lf 15503515783) (lf 7896107267041817853976) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 9298167918430513791028) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108012517094375590) (lf 103363220307976) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108525703317) (lf 3457321) (lf 792723699739787300) (lf 117108525703317)) (node (lf 4362477615) (lf 8486340029205837201436) (lf 4362477615) (lf 4362477615)) (node (lf 6376005711) (lf 8412679184486756958292) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 720652911562194956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537319477261) (lf 3195245) (lf 990888681219489840) (lf 33537319477261)) (node (lf 1564823) (lf 7822194198753371848744) (lf 1564823) (lf 1564823)) (node (lf 53332287332377) (lf 806229005090111500) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 9445732841830971326476) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910173) (lf 954857688331354156) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665325) (lf 8855247897879028072492) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025162911) (lf 1466448) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792886373586534460) (lf 1071953475719790606) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1335429) (lf 9445872510601273245884) (lf 122052099637262) (lf 1335429)) (node (lf 29139809902627) (lf 1026926277485690944) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 70925010313305) (lf 140754065293392) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 1006739465) (lf 3162371) (lf 8117360110635189665818) (lf 1006739465)) (node (lf 828759099802157192) (lf 9372062965723380514840) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 113812943986823) (lf 9150548933142830039098) (lf 113812943986823) (lf 113812943986823)) (node (lf 7583899689) (lf 999873890375827464) (lf 7583899689) (lf 7583899689))) (node (node (lf 10671546503) (lf 3473729) (lf 108864268189756) (lf 10671546503)) (node (lf 1080961229026328744) (lf 9150593952646429409308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 9395961868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 103914654638229) (lf 3187075) (lf 8781650087062056714310) (lf 103914654638229)) (node (lf 12953526441) (lf 8486340035802906968104) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 999876091076919308) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 891797393312530446) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1122437) (lf 9445881521099733975230) (lf 87970862596116) (lf 1122437)) (node (lf 125906229436579) (lf 1117015862219309152) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 9298276000423524368428) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668512) (lf 720650709317566472) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 3288604681) (lf 3326223) (lf 103364830920736) (lf 3288604681)) (node (lf 130304812916909) (lf 8264898035527627112476) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416009) (lf 8486403099391829803072) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1071933684510212108) (lf 1941613) (lf 1941613))) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 15838576720) (lf 6789122479188201341064)) (node (lf 93091568007182266614972436) (lf 6862945487022662680606) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832803989) (lf 9150621013826612281444) (lf 14832803989) (lf 14832803989)) (node (lf 7584194609) (lf 8117414146134136815628) (lf 7584194609) (lf 7584194609))) (node (node (lf 52229017165851) (lf 1026904287253135384) (lf 1153043558988234840) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 8486457129393218813992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105180088500219139439820828) (lf 16576544782) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 140754200477940) (lf 1071944679626637326) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 13356032135) (lf 70926889525313) (lf 792714903646765076) (lf 13356032135)) (node (lf 1368103) (lf 7084261376612771282968) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 9372080992216517935150) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676901) (lf 84671522357256) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3391773) (lf 999887084515360800) (lf 29139004497941)) (node (lf 131403519221927) (lf 8264925057125391384604) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 9150548940839411433544) (lf 1925339) (lf 1925339)) (node (lf 1135039063399416036) (lf 6493947545257412608012) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143888236557) (lf 3211615) (lf 846773492338098224) (lf 18143888236557)) (node (lf 516119) (lf 9298113863140357341214) (lf 516119) (lf 516119)) (node (lf 53332287348821) (lf 846775145363636232) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 1152998479011381260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 1144001176099864606) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 8855473075661373751336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 1112511164489383968) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 14764703758) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 900812294652502148) (lf 141304224751857) (lf 87971265249306) (lf 900812294652502148)) (node (lf 3288670245) (lf 8265096191712208519192) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933327044768) (lf 9150666023434607001652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040457) (lf 120955406614536) (lf 6913040457) (lf 6913040457))) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 891802891542118436) (lf 6641530511650192507012)) (node (lf 4362477613) (lf 8486403079600620503068) (lf 4362477613) (lf 4362477613)) (node (lf 7449731143) (lf 8412724220483030745172) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 8707583855704349605900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129237020685) (lf 3342701) (lf 8191345257408394657840) (lf 51129237020685)) (node (lf 2023575) (lf 8855211866882985787432) (lf 2023575) (lf 2023575)) (node (lf 66526963769417) (lf 1112479277309526028) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 738671705165299726) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454623) (lf 1116987274916986924) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 8264979109117012951084) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 15839158380) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067049149) (lf 1071960072789655566) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 999907975236206606) (lf 155653)) (node (lf 864779649745649816) (lf 837768496066019380) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1112511165563125808) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 141304224555201) (lf 9445453626350655242266) (lf 1155211)) (node (lf 97318121824421) (lf 9371900836136794882072) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557896) (lf 7822320309438543102010) (lf 15302557896) (lf 15302557896)) (node (lf 8121016393) (lf 792708306576998408) (lf 8121016393) (lf 8121016393))) (node (node (lf 7822230220957885309060) (lf 3408183) (lf 1153011673150914596) (lf 7822230220957885309060)) (node (lf 97318524526761) (lf 8486457122796149047324) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972615) (lf 8855473099850629562452) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 7305649320498383061004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521223397525) (lf 3391859) (lf 891816085681651772) (lf 88521223397525)) (node (lf 8120639541) (lf 7822203205952626606120) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584074776) (lf 1112485874379390988) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566517) (lf 81369229328398) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 115457138711704186634616894) (lf 1062970465587003406) (lf 1335435)) (node (lf 55528894308389) (lf 1026930675532202056) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 9298167914032467279916) (lf 4228341807) (lf 4228341807)) (node (lf 70925010280529) (lf 5903588682303826657288) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3288457225) (lf 3547567) (lf 891797393983979546) (lf 3288457225)) (node (lf 33538393350157) (lf 8264852999531353325596) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575865450695) (lf 9150593969139103825978) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282196226605524254760) (lf 720652908340822028) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 48930482233365) (lf 3211591) (lf 129754989428796) (lf 48930482233365)) (node (lf 483379) (lf 9150611967044938924060) (lf 483379) (lf 483379)) (node (lf 981902380739747986) (lf 9372062999808240975958) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7584211053) (lf 140746884644876) (lf 7584211053) (lf 7584211053))) (node (node (lf 103914386137229) (lf 3441021) (lf 999920069864292432) (lf 103914386137229)) (node (lf 16711622809) (lf 8412580081105698816040) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 90167939727374) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 1062934181702746126) (lf 974951) (lf 974951)))) (node (node (node (lf 1220741) (lf 70927023841393) (lf 8117288049742616723476) (lf 1220741)) (node (lf 125906229469349) (lf 1117018061242564708) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 891787497707782152) (lf 15369789603) (lf 15369789603))) (node (node (lf 1204243) (lf 3277077) (lf 122056528871456) (lf 1204243)) (node (lf 130304812884109) (lf 9297915703657241051164) (lf 130304812884109) (lf 130304812884109)) (node (lf 745549) (lf 9298167925027583557696) (lf 745549) (lf 745549)) (node (lf 68726792429613) (lf 6936642381429482881036) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828750302635262088) (lf 3359063) (lf 15838576728) (lf 828750302635262088)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 9298276032309361573990) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657969201) (lf 891789697939456012) (lf 8657969201) (lf 8657969201))) (node (node (lf 86441664369572614550765582) (lf 837755301926486044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 8265105207707556298792) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 98416223453204) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 90165322481678) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92919001325703) (lf 70926084087873) (lf 8781442893991406600212) (lf 92919001325703)) (node (lf 11745435815) (lf 9297870665461944008728) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 9298023803242437673012) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927751) (lf 87970057289736) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980732527781374738436) (lf 3195173) (lf 103365099356196) (lf 83418980732527781374738436)) (node (lf 130854635823270) (lf 7896017197248293535772) (lf 130854635823270) (lf 130854635823270)) (node (lf 7315529805) (lf 9150611991234194735176) (lf 7315529805) (lf 7315529805)) (node (lf 1957999) (lf 8191048000041778364428) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 3375457) (lf 8707755012281399296048) (lf 51129237069845)) (node (lf 1515687) (lf 9298167906335885885470) (lf 1515687) (lf 1515687)) (node (lf 66526963769431) (lf 1062947927477813256) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 1152998479011446796) (lf 2007219) (lf 2007219))) (node (node (lf 6509830175) (lf 1026913083346157608) (lf 6509830175) (lf 6509830175)) (node (lf 68723570810909) (lf 9298275998224501112872) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 1112485875990003748) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492573) (lf 846773490995822606) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 286727) (lf 139104664395965) (lf 5906235406) (lf 286727)) (node (lf 1008911880453062808) (lf 1116991672963498036) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971869) (lf 8265096202707324796972) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051105) (lf 135802974306374) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 81000834017453136196747268) (lf 141303419248833) (lf 108861986488346) (lf 81000834017453136196747268)) (node (lf 101716168319113) (lf 9298122867041077215256) (lf 101716168319113) (lf 101716168319113)) (node (lf 15302557828) (lf 7896161328929044070458) (lf 15302557828) (lf 15302557828)) (node (lf 7584129097) (lf 846751502105542664) (lf 7584129097) (lf 7584129097))) (node (node (lf 5838725143) (lf 3391803) (lf 11811815472) (lf 5838725143)) (node (lf 132503030849705) (lf 8265105201110486532124) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510223439) (lf 9298239993616737894484) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735727) (lf 8191093036038052151308) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86322065875085) (lf 3252619) (lf 108857557385286) (lf 86322065875085)) (node (lf 3825541145) (lf 9150368779262130241576) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 76971183071244) (lf 6241869907) (lf 6241869907)) (node (lf 16980582645) (lf 1062930883167813646) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483101701) (lf 141304358887647) (lf 1071986461069115406) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1117009265149542484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9150611975841031946284) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929469984315408416) (lf 630578719991365640) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 5436219407) (lf 3195149) (lf 1062934181703188506) (lf 5436219407)) (node (lf 59927477723173) (lf 9371657643955939688476) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035945575865442438) (lf 8855473085556978401338) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 846753699786244108) (lf 8255283307) (lf 8255283307))) (node (node (lf 84628054252196339615170568) (lf 3342663) (lf 120959567364166) (lf 84628054252196339615170568)) (node (lf 1532083) (lf 9298194926834138529820) (lf 1532083) (lf 1532083)) (node (lf 64327672078421) (lf 9298185957018279116896) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584211025) (lf 792710506137124876) (lf 7584211025) (lf 7584211025))) (node (node (lf 6936696433977169445004) (lf 3408255) (lf 1071978764487606352) (lf 6936696433977169445004)) (node (lf 11585104751533025091634) (lf 8412616109902717845544) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718605853) (lf 98418102239246) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023655) (lf 792721498568917006) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764852231) (lf 70927023808577) (lf 103364025614356) (lf 4764852231)) (node (lf 125906229436549) (lf 1117019160754192486) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 9150539919346505515054) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 999873890375286792) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3408153) (lf 8117360113933724549152) (lf 10403094675)) (node (lf 1062952877965025420) (lf 7822194192156302082076) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647179) (lf 9298276011418640646208) (lf 647179) (lf 647179)) (node (lf 110016824868412175078228012) (lf 8117234002149041668108) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 85232590957988797898440714) (lf 3178845) (lf 129757136912476) (lf 85232590957988797898440714)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107185) (lf 8781541968785162420236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606352326807) (lf 1026906486276390940) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 8855446054063609479208) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 135800021450778) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833435) (lf 1062939679260966926) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 110511187370117) (lf 141304359002353) (lf 81369766690836) (lf 110511187370117)) (node (lf 15503515811) (lf 8855211858086892765208) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695665) (lf 9150548929844295155764) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 90169080578056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190675) (lf 3326245) (lf 120957285662756) (lf 99516071190675)) (node (lf 62125695688749) (lf 8855247889082935050268) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315496973) (lf 9298239987019668127816) (lf 7315496973) (lf 7315496973)) (node (lf 62129856897071) (lf 6493974566855176880140) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143888187405) (lf 3228009) (lf 999895880608383024) (lf 18143888187405)) (node (lf 1466535) (lf 9298275992726942973982) (lf 1466535) (lf 1466535)) (node (lf 66526426882073) (lf 76973800013836) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056419) (lf 9445723834631716569100) (lf 2056419) (lf 2056419))) (node (node (lf 4362346521) (lf 783720902490964012) (lf 4362346521) (lf 4362346521)) (node (lf 106115557187765) (lf 6862999537914772619308) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 1112510065246175268) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68726792364093) (lf 990888681219162126) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 130849266335758) (lf 1106053)) (node (lf 15235080355) (lf 1116994971498381370) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401632412) (lf 9298113870836938735660) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329681) (lf 129754385449040) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 94568470126730) (lf 9482770506746634698944) (lf 122056126218266) (lf 94568470126730)) (node (lf 792726454291169416) (lf 9150666008041444212760) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98530627489893313900199942) (lf 8855392020763685584954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778593321) (lf 891787498916200456) (lf 6778593321) (lf 6778593321))) (node (node (lf 14429659287) (lf 3375425) (lf 129754184122416) (lf 14429659287)) (node (lf 132504104607917) (lf 8412724189696705167388) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 9372081013107238862932) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 103363488743436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572230797) (lf 3473785) (lf 1071965570347958342) (lf 121506572230797)) (node (lf 12416622761) (lf 8855247895680004816936) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 135799081992204) (lf 6107586587) (lf 6107586587)) (node (lf 16980549861) (lf 10334978062) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9463472261) (lf 140203773386943) (lf 693635711844433940) (lf 9463472261)) (node (lf 125905424130211) (lf 1080981567642140758) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575583) (lf 9150666019036560490540) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 9445363544462503018504) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 3288604685) (lf 3326221) (lf 8191345245313766752282) (lf 3288604685)) (node (lf 97318390243469) (lf 6862945485923151052828) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 9298239979323086733370) (lf 5973286983) (lf 5973286983)) (node (lf 16040943843) (lf 990868890009583628) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520954912905) (lf 3260747) (lf 720976) (lf 88520954912905)) (node (lf 33538661720085) (lf 9298275991627431346204) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785941) (lf 9298240000213807661152) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856716849) (lf 8781442889593360089100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8117414155484147122316) (lf 3277185) (lf 999920069864292440) (lf 8117414155484147122316)) (node (lf 138001394393243) (lf 7896161319033439420456) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 5369126926) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034777) (lf 87966836064270) (lf 8658034777) (lf 8658034777)))) (node (node (node (lf 11208302727) (lf 70926889590897) (lf 122055723565076) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 6346382606463792283672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228420168508112928) (lf 9150666020136072118318) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906676963) (lf 81372987424776) (lf 15906676963) (lf 15906676963))) (node (node (lf 14161240211) (lf 3195163) (lf 891800692518862880) (lf 14161240211)) (node (lf 61026184060943) (lf 9150359765465805717532) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 9371900862525073948744) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 5903651734897633214476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8043618171440365453450) (lf 3293533) (lf 130856782774366) (lf 8043618171440365453450)) (node (lf 9002857884217955877012) (lf 9150485867354883948574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 98415417606152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507124990128) (lf 999876089399083020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 999903581619609754) (lf 1134992877333479452) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 68723570860061) (lf 8855464068462118993960) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 10737836064) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599003) (lf 13288128526) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 900812293645844612) (lf 141304358904033) (lf 1153002877057892372) (lf 900812293645844612)) (node (lf 8486285992611741450374) (lf 8265042148516679974936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 8855464075059188760628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720617126) (lf 108860778528776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516071190661) (lf 3359023) (lf 8117360116132747804708) (lf 99516071190661)) (node (lf 7583703087) (lf 8855274910680699322396) (lf 7583703087) (lf 7583703087)) (node (lf 7449747535) (lf 8855401042256591503444) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 720652912099065868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521677) (lf 3244397) (lf 999895880608448560) (lf 51129505521677)) (node (lf 2023615) (lf 8264916056523206393896) (lf 2023615) (lf 2023615)) (node (lf 66526426865737) (lf 1112473779751305228) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859763) (lf 9445795892225754628108) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954589) (lf 1008900883859898412) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862815) (lf 2023504) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768221) (lf 891816085010481166) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 129749620555790) (lf 1138823)) (node (lf 55528088969251) (lf 1080969473014235200) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592315) (lf 9150548925446248644652) (lf 4362592315) (lf 4362592315)) (node (lf 53332555800609) (lf 1112511168515915868) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 2214715405) (lf 3195139) (lf 8191147086930162090010) (lf 2214715405)) (node (lf 1417261) (lf 9372080980121890029592) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 9298122885732774887482) (lf 127008023060679) (lf 127008023060679)) (node (lf 8120770601) (lf 1062924286098538504) (lf 8120770601) (lf 8120770601))) (node (node (lf 14429708439) (lf 3506497) (lf 12617121852) (lf 14429708439)) (node (lf 1080969475564880044) (lf 9298167905236374257692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 8855464093750886432854) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 120955675049996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121506840682645) (lf 3219847) (lf 120952453791824) (lf 121506840682645)) (node (lf 12953526425) (lf 8855274917277769089064) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 1112511163147206668) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 84667764260878) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 9445881518900173848766) (lf 6493974571253223391252) (lf 10000375941)) (node (lf 99517413531813) (lf 1135030260728823904) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9372062976718496792620) (lf 17114325179) (lf 17114325179)) (node (lf 140752589652128) (lf 738665108095483912) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 5436088329) (lf 3457297) (lf 108862389141536) (lf 5436088329)) (node (lf 130304007577741) (lf 8412471988117571960860) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286921) (lf 8855337980866691924032) (lf 5973286921) (lf 5973286921)) (node (lf 62129722712165) (lf 1152998479010840588) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 720660063086346376) (lf 3244369) (lf 15972810832) (lf 720660063086346376)) (node (lf 93091568025196665124454420) (lf 7822176178857304195102) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007206549) (lf 9150666049822886068324) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 8707709956493916209164) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 52229017165839) (lf 756690508633669660) (lf 1153051255569743960) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 8855392010868080934952) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105181121531399715726917660) (lf 12013207566) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410315284664) (lf 11006148622) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 891803995751907463) (lf 70926889394241) (lf 792714904183635988) (lf 891803995751907463)) (node (lf 3154452519) (lf 7822131139562495524888) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 8264979113515059462196) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 6936669400828223897608) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3522845) (lf 1062937480238071840) (lf 46731190542357)) (node (lf 131404458762415) (lf 8412499009715336232988) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 8855446071655795523656) (lf 1794187) (lf 1794187)) (node (lf 1080994218402152620) (lf 6936669403027247153164) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 33537319477275) (lf 3244383) (lf 891809488611885104) (lf 33537319477275)) (node (lf 319511) (lf 8855401012569777553438) (lf 319511) (lf 319511)) (node (lf 48934106603593) (lf 1112492471180820488) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023669) (lf 990868890010189836) (lf 2023669) (lf 2023669))) (node (node (lf 2214846493) (lf 774711504212951080) (lf 2214846493) (lf 2214846493)) (node (lf 35738221912093) (lf 9150620980841263448104) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701915) (lf 1062947929088426016) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816699) (lf 14898937870) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1138699) (lf 141304224751841) (lf 6493974574551758274586) (lf 1138699)) (node (lf 3825541157) (lf 8412670144302153367576) (lf 3825541157) (lf 3825541157)) (node (lf 9445602263833815416992) (lf 9298239976024551850036) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040425) (lf 122054918258696) (lf 6913040425) (lf 6913040425))) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 90165859713060) (lf 7822122132367603810436)) (node (lf 7583703085) (lf 8855337961075482624028) (lf 7583703085) (lf 7583703085)) (node (lf 5302181903) (lf 9150593983432754987092) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567638062) (lf 8781370831999322030092) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51131384569877) (lf 3162479) (lf 8707854091473201627184) (lf 51131384569877)) (node (lf 9076653869361316282518) (lf 9150359772062875484200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332287234073) (lf 9395658764) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389599349) (lf 9932275726) (lf 8389599349) (lf 8389599349))) (node (node (lf 106113677893785) (lf 1135001673426501676) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138605) (lf 8855274919476792344620) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 98418102501424) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 1153024867290284046) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 1062958370958917646) (lf 286725)) (node (lf 1008894837821505688) (lf 1008905281906409524) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472861) (lf 9371810775139363586092) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051161) (lf 1112510066856788028) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1269899) (lf 141303956250849) (lf 738675006653104154) (lf 1269899)) (node (lf 92919941079177) (lf 8265105198911463276568) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717700) (lf 8855337977568157040698) (lf 14228717700) (lf 14228717700)) (node (lf 8121016361) (lf 8117360100739585015816) (lf 8121016361) (lf 8121016361))) (node (node (lf 1237015) (lf 3424567) (lf 8707854084876131860516) (lf 1237015)) (node (lf 106114751783085) (lf 8855392004271011168284) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 738667310071709708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88521223397517) (lf 3424627) (lf 8781541995173441486908) (lf 88521223397517)) (node (lf 4362543145) (lf 8264925063722461151272) (lf 4362543145) (lf 4362543145)) (node (lf 103972048137830297449857048) (lf 1112492471449255948) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564565) (lf 81369766199310) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335443) (lf 115457138711701987074490430) (lf 1153042459476590606) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1008922874092453972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 9371954890327439704108) (lf 4228341791) (lf 4228341791)) (node (lf 53332287299617) (lf 76974940848136) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5435940873) (lf 3383707) (lf 84668301574170) (lf 5435940873)) (node (lf 59927477755949) (lf 8412426952121298173980) (lf 59927477755949) (lf 59927477755949)) (node (lf 963883583378350214) (lf 9298167921729048674362) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1925227) (lf 738667307118739468) (lf 1925227) (lf 1925227))) (node (node (lf 48929945329673) (lf 3227975) (lf 140750105870396) (lf 48929945329673)) (node (lf 417827) (lf 9298185919634883772444) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 9372081014206750490710) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 6936768482219049484300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572181645) (lf 3539325) (lf 1062970465587003472) (lf 121506572181645)) (node (lf 9150449853405299277976) (lf 8486367057400671240232) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 135800692178958) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 1071941381091704846) (lf 974935) (lf 974935)))) (node (node (node (lf 1351813) (lf 70927023841345) (lf 8707583860102396117012) (lf 1351813)) (node (lf 125905424130181) (lf 1135032459752079460) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 9298023799943902789678) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 74772159512584) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812111379) (lf 3293461) (lf 129753110380576) (lf 1812111379)) (node (lf 846773498580074636) (lf 9371702679952213475356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876621) (lf 9150666030031676768320) (lf 876621) (lf 876621)) (node (lf 110016824881924623630630956) (lf 7305577262904345001996) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3227993) (lf 15972810840) (lf 1269787)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 9372081023002843512934) (lf 52232775721031) (lf 52232775721031)) (node (lf 7583965233) (lf 8117459182130410602508) (lf 7583965233) (lf 7583965233))) (node (node (lf 88521357615255) (lf 900805696709787676) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 8855401018067335692328) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 16577151002) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 90165859352590) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110511187370119) (lf 116061638510497148659695712) (lf 8117414150532183326740) (lf 110511187370119)) (node (lf 11342766215) (lf 8855193843688383250456) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 8855337974269622157364) (lf 141300197728433) (lf 141300197728433)) (node (lf 6912794663) (lf 6493974564656153624584) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371656237074) (lf 3227941) (lf 108862657576996) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 8264952078723155656732) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 8855473093253559795784) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929895) (lf 8707556834106585333772) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537051025421) (lf 3490145) (lf 8781541988576371720240) (lf 33537051025421)) (node (lf 1515671) (lf 8855464062964560855070) (lf 1515671) (lf 1515671)) (node (lf 53332287348761) (lf 1153019920025387016) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 8191345237617185357836) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 1035920282600914984) (lf 2214830105) (lf 2214830105)) (node (lf 68723570745373) (lf 9372080988917983051816) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 846775147242684452) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 891809487940616206) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 120952453726222) (lf 286739)) (node (lf 6644080675) (lf 864793392365174842) (lf 6644080675) (lf 6644080675)) (node (lf 139100905906333) (lf 8486457131592242069548) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690018385) (lf 12013207632) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 774704907278172292) (lf 9482770506747171700960) (lf 10335420442) (lf 774704907278172292)) (node (lf 101716705222793) (lf 9371909843336049639448) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 7584129065) (lf 846751502642413576) (lf 7584129065) (lf 7584129065))) (node (node (lf 10268893331) (lf 3522875) (lf 11811881008) (lf 10268893331)) (node (lf 132504104607919) (lf 8855401011470265925660) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485231) (lf 8707601870102859120652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186389) (lf 3408249) (lf 990900775847329862) (lf 103914386186389)) (node (lf 8120639529) (lf 9297942731852075089960) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 98415686582284) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 1071938082556772366) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1409392645) (lf 141304358887615) (lf 1153051255569743886) (lf 1409392645)) (node (lf 88255274414894044227608580) (lf 1135023663659057236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 8855473077860397006892) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 630578720528236552) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2214699017) (lf 3244301) (lf 1153006175592775706) (lf 2214699017)) (node (lf 59926403915789) (lf 6346436651858344083484) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 9150620990736868098106) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 891789696731037708) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252200188107210760) (lf 3162443) (lf 122059079008326) (lf 84628054252200188107210760)) (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 51133264076821) (lf 8855473106447699329120) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584210993) (lf 8117360102938608271372) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117288054694580748428) (lf 3441023) (lf 1153043558988234832) (lf 8117288054694580748428)) (node (lf 94905178124558541550665754) (lf 8486403086197690269736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 135801497583630) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 846764694902669326) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4764917767) (lf 70927023743073) (lf 108861583835156) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 1117024658312331376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241696) (lf 8855401021365870575662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693667) (lf 1062924286097997832) (lf 7315693667) (lf 7315693667))) (node (node (lf 14161191059) (lf 3490073) (lf 8191147090228696973344) (lf 14161191059)) (node (lf 1062952877763625100) (lf 8264916049926136627228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876611) (lf 9372062987713613070400) (lf 876611) (lf 876611)) (node (lf 110016824881924623227781164) (lf 8191020978444014092300) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 6862900449933387776138) (lf 3195229) (lf 130856648556636) (lf 6862900449933387776138)) (node (lf 9002857885867424759972) (lf 9371720695450234617886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 9372081032898448162936) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419363505) (lf 9445624755439914237964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122608365609119) (lf 1035913685531148316) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 1112510064575086618) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 1071946878649925646) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 110512261243017) (lf 141304359002337) (lf 990873288056635412) (lf 110512261243017)) (node (lf 11745419399) (lf 9150359763266782461976) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695649) (lf 8855446060660679245876) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720846534) (lf 738665111048454152) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117110136283283) (lf 3375401) (lf 129753378816036) (lf 117110136283283)) (node (lf 3288719401) (lf 9150395794262824747036) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9372081006510169096264) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 6936696424625011425292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537319477269) (lf 3309929) (lf 1062946276331094064) (lf 33537319477269)) (node (lf 1466519) (lf 9372062969021915398174) (lf 1466519) (lf 1466519)) (node (lf 53332287332425) (lf 135799081385996) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056403) (lf 8707863078881247084556) (lf 2056403) (lf 2056403))) (node (node (lf 6510092321) (lf 810742500255236140) (lf 6510092321) (lf 6510092321)) (node (lf 106115557187757) (lf 7084360466799689891884) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 12013928496) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419772) (lf 999895880608120846) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 140746078945294) (lf 1138821)) (node (lf 1017911383462019235) (lf 1135009370007896122) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 9371900847131911159852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689952801) (lf 135805524607056) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3154370575) (lf 9482770504547611443392) (lf 129752707727386) (lf 3154370575)) (node (lf 828755251310133384) (lf 9298239960631389061144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217785703672605851654) (lf 9150539925943575281722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098313) (lf 74772696924168) (lf 8121098313) (lf 8121098313))) (node (node (lf 10671546515) (lf 3408193) (lf 130853695766576) (lf 10671546515)) (node (lf 132504104607913) (lf 8486511165991677591580) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 8412724221582542372950) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 108861046964236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121508719730843) (lf 3506553) (lf 1153030364848586822) (lf 121508719730843)) (node (lf 12416622745) (lf 7822257249148155150376) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1112510063635562508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 792718200033984526) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000343173) (lf 9445881521099734106334) (lf 8117261028144852451348) (lf 10000343173)) (node (lf 99517413499043) (lf 1026943869671735392) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 9298239971626505338924) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 666607512983814152) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5436088333) (lf 3162383) (lf 90170691190816) (lf 5436088333)) (node (lf 130304007577765) (lf 7379454319987958022172) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528713) (lf 9298276008120105762874) (lf 4899528713) (lf 4899528713)) (node (lf 16846282987) (lf 999876089398542348) (lf 16846282987) (lf 16846282987))) (node (node (lf 101715094446217) (lf 3293515) (lf 14764703824) (lf 101715094446217)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 9298276029010826690656) (lf 14295916693) (lf 14295916693)) (node (lf 8657969261) (lf 7305757406889440149516) (lf 8657969261) (lf 8657969261))) (node (node (lf 1302559) (lf 3309953) (lf 1062970465587003480) (lf 1302559)) (node (lf 855787295844221082) (lf 8265096200508301541416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718556701) (lf 12013142030) (lf 68725718556701) (lf 68725718556701)) (node (lf 8120901689) (lf 990879885126008846) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 13355786375) (lf 70926889590881) (lf 129752305074196) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 9298239972726016966702) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 6936642379230459625480) (lf 15369789605) (lf 15369789605))) (node (node (lf 7748434236364146507923) (lf 3244315) (lf 87966836457504) (lf 7748434236364146507923)) (node (lf 61027123585039) (lf 9297933718055750565916) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925327) (lf 8265105225299742343240) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 6051225687487578062860) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286173) (lf 3342685) (lf 130857722298476) (lf 1286173)) (node (lf 516153) (lf 8265096195010743402526) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 806234502379896840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753663541424) (lf 1062926485121794060) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 999903581619609750) (lf 837756401438113822) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35738221977645) (lf 9150611973642008690728) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135028616763703452) (lf 12013797408) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980598971) (lf 655374) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7379454317793297612932) (lf 141304358904001) (lf 1071938082557329428) (lf 7379454317793297612932)) (node (lf 1384489) (lf 9150485864056349065240) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 8855473082258443518004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584145509) (lf 9127460872) (lf 7584145509) (lf 7584145509))) (node (node (lf 117110136316053) (lf 3440943) (lf 846766895268331556) (lf 117110136316053)) (node (lf 3288703017) (lf 9150422815860589019164) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 9150548947436481200212) (lf 5436465167) (lf 5436465167)) (node (lf 69826438094895) (lf 8117288045344570212364) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 51131384602653) (lf 3260781) (lf 1062946276331159600) (lf 51131384602653)) (node (lf 1368215) (lf 8412490009113151242280) (lf 1368215) (lf 1368215)) (node (lf 48933972287513) (lf 1112477078286237708) (lf 48933972287513) (lf 48933972287513)) (node (lf 1728691) (lf 9445804899425009385484) (lf 1728691) (lf 1728691))) (node (node (lf 106113677910169) (lf 1026915282369413164) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021045) (lf 7084387488397454164012) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 14765416540) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 103359999082510) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1204359) (lf 70927023726687) (lf 130849266401294) (lf 1204359)) (node (lf 29140078338083) (lf 1116998270033264704) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 1112518865097424988) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 3288457229) (lf 3318163) (lf 8707655920994969059354) (lf 3288457229)) (node (lf 33538393350181) (lf 6198817663272125448220) (lf 33538393350181) (lf 33538393350181)) (node (lf 118210990497927) (lf 8412724206189379584058) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605658701896) (lf 1152996279988125704) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 14429642887) (lf 3522881) (lf 12617187388) (lf 14429642887)) (node (lf 1080969475564880040) (lf 9371954881531346681884) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698586323) (lf 8855473100950141190230) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 122055186694156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 103914654638221) (lf 3375485) (lf 122052099637328) (lf 103914654638221)) (node (lf 16711688377) (lf 9150422822457658785832) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 1112518859728715788) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 84668301131790) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 6936696429023057936404) (lf 11074117765)) (node (lf 95119098552453) (lf 1144037459983581280) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 106993846205060452603936802) (lf 9126920200) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5436219401) (lf 3178773) (lf 10738073632) (lf 5436219401)) (node (lf 103915460010125) (lf 8486258964412544385052) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 8855401031261475225664) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 5682263784414951669772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 828750302635278484) (lf 3260753) (lf 17180917840) (lf 828750302635278484)) (node (lf 103916265447589) (lf 8264898036627138740254) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 9298276031209849946212) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186161) (lf 8781496932788888633356) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 34636696870927) (lf 774704907143184412) (lf 9445732885811436437596) (lf 34636696870927)) (node (lf 1126004372998078618) (lf 9150539916047970631720) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121517887267174711324) (lf 135804450734094) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153058410315284664) (lf 792723697592205326) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1122313) (lf 70926621089889) (lf 8117360107336654782484) (lf 1122313)) (node (lf 6912548903) (lf 7895918115857467949080) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 8855274923874838855732) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 693629114774667272) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 46732801155093) (lf 3359007) (lf 999887084515426336) (lf 46732801155093)) (node (lf 104465417232550) (lf 8855220867485170778140) (lf 104465417232550) (lf 104465417232550)) (node (lf 1925259) (lf 9150593976835685220424) (lf 1925259) (lf 1925259)) (node (lf 1135039063399415980) (lf 693631313797922828) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 51129505521691) (lf 3277151) (lf 891809489148756016) (lf 51129505521691)) (node (lf 93696104730989123072213014) (lf 8412724190796216795166) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426882133) (lf 98415418146824) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 999876089399148556) (lf 2056437) (lf 2056437))) (node (node (lf 2214846489) (lf 783718703467708456) (lf 2214846489) (lf 2214846489)) (node (lf 68723839311917) (lf 9298194933431208296488) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701911) (lf 1112518861070893088) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 15838576654) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 106507) (lf 141304224751809) (lf 6936696432321592819738) (lf 106507)) (node (lf 2751766537) (lf 8855392002071987912728) (lf 2751766537) (lf 2751766537)) (node (lf 581699) (lf 9298276004821570879540) (lf 581699) (lf 581699)) (node (lf 8121098343) (lf 129751499767816) (lf 8121098343) (lf 8121098343))) (node (node (lf 7822230220957885309074) (lf 3506485) (lf 990882084149657636) (lf 7822230220957885309074)) (node (lf 4362477609) (lf 9150485866255372320796) (lf 4362477609) (lf 4362477609)) (node (lf 7449862223) (lf 9298167936022699835476) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 90169349013516) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 51131384569869) (lf 3285391) (lf 8781641067768174051376) (lf 51131384569869)) (node (lf 4362543157) (lf 9297933724652820332584) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769369) (lf 12013633548) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131093) (lf 792714901499052046) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863938201) (lf 837765197531136046) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138589) (lf 9150422824656682041388) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 135801497845808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719069) (lf 108857020432398) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 548869) (lf 139104664527069) (lf 1071965570347876366) (lf 548869)) (node (lf 1008911880453079196) (lf 1026919680415924276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103915996946589) (lf 8855337969871575646252) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051153) (lf 108863664291910) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1155085) (lf 141303956250817) (lf 96767358402586) (lf 1155085)) (node (lf 97318121824393) (lf 8855401009271242670104) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302459524) (lf 9150485882748046737466) (lf 15302459524) (lf 15302459524)) (node (lf 6912811049) (lf 8191147077034557440008) (lf 6912811049) (lf 6912811049))) (node (node (lf 2080579607) (lf 3522871) (lf 103365904662576) (lf 2080579607)) (node (lf 132503030849709) (lf 9150539909450900865052) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 9298194957620464107604) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 738667310608580620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 103914654638235) (lf 3506547) (lf 990895278289256508) (lf 103914654638235)) (node (lf 4362543129) (lf 8412499016312405999656) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 891811141905858572) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 990873288056143886) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 729663413244969092) (lf 141304358985967) (lf 1062971565098647566) (lf 729663413244969092)) (node (lf 88255274414894044227608610) (lf 1026937272601968724) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 8486529189186280128556) (lf 8523341883) (lf 8523341883)) (node (lf 70925010280481) (lf 6493884492663606050824) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 3288604687) (lf 3211529) (lf 990876586591518746) (lf 3288604687)) (node (lf 59926672416781) (lf 9150296715071022415900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035941177416278150) (lf 8855464078357723643962) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449976939) (lf 9395355660) (lf 7449976939) (lf 7449976939))) (node (node (lf 84626873552489231146975240) (lf 3260743) (lf 13288210502) (lf 84626873552489231146975240)) (node (lf 417811) (lf 8855473069064303984668) (lf 417811) (lf 417811)) (node (lf 51133264076883) (lf 8486529217773582450784) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946225) (lf 7305703363693911605260) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121508719730837) (lf 3359103) (lf 1153042459476590672) (lf 121508719730837)) (node (lf 67624059232283) (lf 8855301938875533361192) (lf 67624059232283) (lf 67624059232283)) (node (lf 16846119067) (lf 1466382) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 1153006175592333326) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1105927) (lf 70927023808625) (lf 738671708118220820) (lf 1105927)) (node (lf 99517413499013) (lf 1144039659006836836) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 9150485876150976970798) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 74772696383496) (lf 15504007331) (lf 15504007331))) (node (node (lf 5570207763) (lf 3326229) (lf 130852622024736) (lf 5570207763)) (node (lf 1062952877965025444) (lf 6641602571436743295004) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745551) (lf 9298239982621621616704) (lf 745551) (lf 745551)) (node (lf 110016382146554406048989228) (lf 666609716033650700) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 32437673631771) (lf 3277145) (lf 17180917848) (lf 32437673631771)) (node (lf 134702859460757) (lf 8264916051025648255006) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 9298276037806919712880) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926083956785) (lf 8191246158425383026700) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014166282395) (lf 954848892238331932) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 1112492472388780058) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615707) (lf 990882084149297166) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 110512261111943) (lf 116061638501487749844697152) (lf 891794095449096212) (lf 110512261111943)) (node (lf 15503532199) (lf 7822194189957278826520) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728417) (lf 8265105214304626065460) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143526599) (lf 720650712538939400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3260709) (lf 11006509092) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 8412526031313100505116) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315628109) (lf 9150620998433449492552) (lf 7315628109) (lf 7315628109)) (node (lf 69826572574827) (lf 6051252709085342334988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129237069837) (lf 3514795) (lf 96762929479728) (lf 51129237069837)) (node (lf 2023609) (lf 9298185920734395400222) (lf 2023609) (lf 2023609)) (node (lf 66526426882121) (lf 76969236611084) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 8707854071681992327180) (lf 2023651) (lf 2023651))) (node (node (lf 4362346525) (lf 1080956278874701864) (lf 4362346525) (lf 4362346525)) (node (lf 95509714816837451367415836) (lf 8264925065921484406828) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664186958) (lf 98417297195044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 96762392346638) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 548899) (lf 9445872513900345131228) (lf 122052099571726) (lf 548899)) (node (lf 11208532131) (lf 954865384912748602) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 8855392013067104190508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329689) (lf 16576610384) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 85771370446980) (lf 9482770506747171700928) (lf 10335485978) (lf 85771370446980)) (node (lf 6789194545579406164104) (lf 8855446045267516456984) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 56630687899719) (lf 8412670162993851039802) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 8117414143935113560072) (lf 8121000009) (lf 8121000009))) (node (node (lf 10671562903) (lf 3277117) (lf 120958090969136) (lf 10671562903)) (node (lf 106114751766697) (lf 9150548916650155622428) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 9298276022413756923988) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 9445471633052583362572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 121506572230805) (lf 3424633) (lf 999907975236288582) (lf 121506572230805)) (node (lf 8120639513) (lf 9371729708147047514152) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 76973800554508) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 1153002877057400846) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483134469) (lf 141304358756543) (lf 1153052355081388046) (lf 2483134469)) (node (lf 95119098552483) (lf 1026938372113596502) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 9150620983040286703660) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 8117197971152999383048) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288440841) (lf 3260685) (lf 990876586591584282) (lf 3288440841)) (node (lf 59927477723149) (lf 6420223628153316507676) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933703852103) (lf 9298194943326812946490) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726115) (lf 76971182768140) (lf 15906726115) (lf 15906726115))) (node (node (lf 84122774184073) (lf 3195211) (lf 129755660517446) (lf 84122774184073)) (node (lf 1466515) (lf 9298239962830412316700) (lf 1466515) (lf 1466515)) (node (lf 64327403610133) (lf 9298194964217533874272) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202577) (lf 8191147079233580695564) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 8117414157133615939732) (lf 3539327) (lf 1071986461069115472) (lf 8117414157133615939732)) (node (lf 105016045559963) (lf 8855337967672552390696) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 103358119960590) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 891800691847462926) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4765048839) (lf 70927023743041) (lf 9932767252) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 1144050654123114616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288176160) (lf 8855446057362144362542) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852630117) (lf 1071931485486956552) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403111059) (lf 3522841) (lf 8707655924293503942688) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 8486276978811053899804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876635) (lf 9372081002112122585152) (lf 876635) (lf 876635)) (node (lf 130307900350637) (lf 8707529812508821061644) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 8043492070650799079562) (lf 3244381) (lf 140752253354076) (lf 8043492070650799079562)) (node (lf 9002857885867424759956) (lf 9150422816960100646942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 806221308240166920) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 76971720179724) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 855771900802187414) (lf 1080949681804935196) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520916) (lf 806234503990509600) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114833147) (lf 11811553294) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 756688309476966532) (lf 141304359002305) (lf 999880487445594132) (lf 756688309476966532)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 141300197630113) (lf 9150593965840568942644) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 96766150443016) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 99516339658901) (lf 3424553) (lf 130852890460196) (lf 99516339658901)) (node (lf 62125695688745) (lf 7379535384781250838556) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 7305631306099873546252) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51129505521685) (lf 3178861) (lf 1071953475720052784) (lf 51129505521685)) (node (lf 1564839) (lf 6862963506918730334248) (lf 1564839) (lf 1564839)) (node (lf 66526963769429) (lf 1112470481216372748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056371) (lf 8781650055176219508748) (lf 2056371) (lf 2056371))) (node (node (lf 88521357631641) (lf 837764098019508268) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472891) (lf 8264952087519248678956) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195679) (lf 16577331248) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658288700) (lf 1062946276330831886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 120952453791758) (lf 1204357)) (node (lf 1351717) (lf 1008911878976176192) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 8265105209906579554348) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555800657) (lf 140749501890640) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81605370723245044522893318) (lf 9482761497348356702400) (lf 792718202181648410) (lf 81605370723245044522893318)) (node (lf 828759099802173576) (lf 9298275989428408090648) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 118211393167559) (lf 9298113878533520130106) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098281) (lf 990866690986868744) (lf 8121098281) (lf 8121098281))) (node (node (lf 14429642899) (lf 3440961) (lf 140749300564016) (lf 14429642899)) (node (lf 864788446912544936) (lf 8855446047466539712540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 101553901350691461298487368) (lf 8855446079352376918102) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017710) (lf 9395896332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521223348365) (lf 3539321) (lf 8707854103567829532742) (lf 88521223348365)) (node (lf 16711622837) (lf 8264979106917989695528) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 999876089398845452) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 846761396367736846) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074084997) (lf 9445881521099734106302) (lf 8781343814799604269076) (lf 11074084997)) (node (lf 125905692565667) (lf 1080987065200279648) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 9372026947921477763116) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 693629111150690312) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5436219405) (lf 3244303) (lf 96767761055776) (lf 5436219405)) (node (lf 103915728511117) (lf 7822176177757792567324) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973352521) (lf 9372062984415078187066) (lf 5973352521) (lf 5973352521)) (node (lf 1126030764565946594) (lf 1062926485121253388) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 101715631349897) (lf 3178833) (lf 14898937936) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 6420223629252828135454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 8855473108646722584676) (lf 16443482325) (lf 16443482325)) (node (lf 7584194641) (lf 846753701665669132) (lf 7584194641) (lf 7584194641))) (node (node (lf 18144022454287) (lf 125353654517827) (lf 1153042459476590680) (lf 18144022454287)) (node (lf 1126004373065261234) (lf 8412670153098246389800) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105181121531399715726983244) (lf 7986610190) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643749955258445950812216) (lf 999887084514967566) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355901063) (lf 70926889590849) (lf 7305703368091958116372) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 6862900447727854010392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 9298276001523035996206) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443613413) (lf 666607517010395144) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 3326235) (lf 990879885126402080) (lf 1220629)) (node (lf 11142112670088899641358) (lf 9371720694350722990108) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695883) (lf 8855401035659521736776) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 84671790792716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888236565) (lf 3162463) (lf 140753327095916) (lf 18143888236565)) (node (lf 466967) (lf 9150539910550412492830) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 12013600776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753663525040) (lf 1071933684510752780) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 999903581552459926) (lf 1026907585788018718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221977629) (lf 9298185926231953539112) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232471708) (lf 98417028759584) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816747) (lf 720910) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 900812294652502150) (lf 141304358772929) (lf 8781650059574266019860) (lf 900812294652502150)) (node (lf 2751782949) (lf 7896161310237346398232) (lf 2751782949) (lf 2751782949)) (node (lf 9445602264933595480224) (lf 9150620987438333214772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016421) (lf 9127526408) (lf 8121016421) (lf 8121016421))) (node (node (lf 117110136348821) (lf 3375413) (lf 8117414159328276348964) (lf 117110136348821)) (node (lf 62125695672361) (lf 7896107269240841109532) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989319) (lf 9371909876321398472788) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834702) (lf 8191075021639542636556) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 33537050976269) (lf 3309933) (lf 1071953475720118320) (lf 33537050976269)) (node (lf 2023591) (lf 8486276985408123666472) (lf 2023591) (lf 2023591)) (node (lf 66526426865689) (lf 806234502648332300) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 693635708220506126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863954585) (lf 1080958477897957420) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399599773) (lf 7822257251347178405932) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194702) (lf 16577708126) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180221) (lf 990895278289027086) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1335431) (lf 115457138711704186634747998) (lf 140746079010830) (lf 1335431)) (node (lf 29140078370853) (lf 1135012668542779456) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 8855446056262632734764) (lf 4362592287) (lf 4362592287)) (node (lf 53332555735073) (lf 630578715562180616) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5435940877) (lf 3326211) (lf 8117414153830718210074) (lf 5435940877)) (node (lf 26941055082509) (lf 6346391615862070296604) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 8486511182484352008250) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160192310947151912) (lf 666609712007069708) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7895918115861830975622) (lf 3547567) (lf 120958896275516) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 8486529180390187106332) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14295916691) (lf 9150666042126304673878) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 129751768203276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506840682637) (lf 3391869) (lf 129749620555856) (lf 121506840682637)) (node (lf 12416524441) (lf 9297996775047603634216) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 1112519959240359948) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 990876586591076366) (lf 991351) (lf 991351)))) (node (node (node (lf 1155205) (lf 2105473) (lf 7305631310497920057364) (lf 1155205)) (node (lf 125905692598437) (lf 1035953267949748324) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8486313017503677579310) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 792708304429236232) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219425) (lf 3195157) (lf 10738139168) (lf 5436219425)) (node (lf 130304812884133) (lf 8855193845887406506012) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490503816) (lf 9150548936441364922432) (lf 13490503816) (lf 13490503816)) (node (lf 59930565189677) (lf 81373255860236) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 828746454143238280) (lf 3293521) (lf 14764703832) (lf 828746454143238280)) (node (lf 103916265447573) (lf 9150341752166807830558) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 9150666050922397696102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722499121) (lf 9445579719443640451084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52228882915343) (lf 810733704162213916) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715324264476) (lf 135804584968206) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 136905708437688) (lf 846766893925957646) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2751668233) (lf 70926621089857) (lf 8191147083631627206676) (lf 2751668233)) (node (lf 6912598055) (lf 8264852997332330070040) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 8265006135112823734324) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 8117261021547782684680) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3440927) (lf 8191345248612301635616) (lf 46732801187861)) (node (lf 130853696299174) (lf 9150368772665060474908) (lf 130853696299174) (lf 130853696299174)) (node (lf 128657491869834) (lf 8486529204579442917448) (lf 128657491869834) (lf 128657491869834)) (node (lf 1135037413930598572) (lf 693631314334793740) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944730714125) (lf 3318163) (lf 8117459201921619902512) (lf 15944730714125)) (node (lf 1515699) (lf 8855446048566051340318) (lf 1515699) (lf 1515699)) (node (lf 48934106603545) (lf 98415418212360) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007267) (lf 1062926485121859596) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 954855489308098600) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 9150666016837537234984) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690001951) (lf 1153019921635999776) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 15972810766) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 122891) (lf 141304224686305) (lf 720660608143589402) (lf 122891)) (node (lf 3288670217) (lf 9150539907251877609496) (lf 3288670217) (lf 3288670217)) (node (lf 811075) (lf 8265006138411358617658) (lf 811075) (lf 811075)) (node (lf 7584145481) (lf 130851011411976) (lf 7584145481) (lf 7584145481))) (node (node (lf 7822230218758660702340) (lf 3522869) (lf 999889283538616356) (lf 7822230218758660702340)) (node (lf 7583703081) (lf 8265096193911231774748) (lf 7583703081) (lf 7583703081)) (node (lf 6375989263) (lf 8855464092651374805076) (lf 6375989263) (lf 6375989263)) (node (lf 110621361574202983892762670) (lf 6493992581253686394892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85837127663781805736280076) (lf 3309935) (lf 8707863098672456384560) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 6862972514117985091624) (lf 3825639465) (lf 3825639465)) (node (lf 66526426767385) (lf 16577036300) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121131061) (lf 846758097832804366) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454621) (lf 1026916381881040942) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 9297996777246626889772) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 135801497911344) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719037) (lf 108857557303310) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p29311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a3c0df862d21994a4e31886332526059c7f581bf22f14a4e0418ea9037e3cba948c5350eed1efe3d387bea51f3bac0b390caa51b3bac7d5809f21914a2e148806ea2b30d941b081d69fc718bc2e94941916624444a04f259e4a3f8c04f9158876b10e41da528980be39ba8f8c7a723e14a1e7f580991d094a160418fcf1e22027c88549ef812a3f3a4e1c9ef13860f444de49ef87a60f944f7528385ba09bc38a5281802a006c1cd839900dd49fe4cd8970a4bb021492e47bd87461ef293ec0850866046c0e7527b886a21d423c45f98046005400d84d7022617e293cc3a30f8149de0418fcf01363c421d6c323028e0eb293ac32307591f063d387c0a4e70214938c36506c2073a4ecc7911785275620d842113aa23fc4ec526f9226269e4d489a6a4db3aa405a8fe68f771e9c1d087baa4d71e3c3dc52698b2206fc0a4526783fe11da932c92112dd498e0a491cf1151498608d925f8a36155292ec43d05ba0dd40e7525b924a262c45b525992ae266449b48fb932223ea92bc0dd066d24264d4890893fb106c20e89fca47f098c16e8361052148f621e82dca3ab3df482c809f1d813bde04280831dee3b4c0df8ea2a35f02141fa920e861310c4131830905b928de3d387ba8e631d1c39e8731235d286e3d387bc942f1e9c1d087bc90c7218c51b8a4d10c2286a431c86323aa217450b51d590be218451b4a218f2648f2428ca2110a124161ae91d511d9237e1ae890511bd288691f8a20a4ab05840bb8a3d82f63b8247fc43b1479228e45188fe866f0c8419b504381ae02140419043010a020c92a5241810a020c0ff83fd035504ae920812aa4ab05ac0ab816f1dc1494e19483ff07221e5c1a752518da22052927c095038549361839232a49702142f981d0947b021419587db0779288651088611479492648b898f9322263a923c30d24654916011801b0e0a1c2c139524384a60b32920c8a113290d4e1948352a47f21244258a16a4671c2c16f4993810a0cac91948f191e226044c9523b878a48ea91ec6d1102148ee0a3907c931b23e44c6523993e621544fd521d816a48720e9c10f0866073a0e8c1d106e2074a821d04302f2058c76945f5888217d2818d03102ce419291bc79710252476451891ca46b027c72b5043810a020c77a904302be4202919c42f076917d6042811b0be948c63d38791072e1eea917c4db03421742916c8f9119548ae31f8670a453245447cc9a111f124063ed8838914b2294480835c91df26444774a1f8106287c77880991f61489e3cd8350a43b027c71c4a1f8106399c722809b1c55287604182c12439218e50e886314712336466885910862882466ca1f109e2942450c8a1119917d62fa81d6843f489c110821f140d489e4fa822313d90d36194834c86a30ca41a85225810643868709113055a3c42911c2af220d487e3e4854887570c8c1d5521d8106487491180b7243d488e0418e3f2443027c71342c18582026405280a31e51487e0558e1ea43b020c722921b9c5602747414fc39cd63f0c04c80a51e09250e4d48942a4331f3c41b52179c4a0b8673582ad1cf90b7e16f836f05c148560cd820a94db0e7c90a4a6794da15bc5335215822604fa909c20f04e5230e4be88c2a42316740a7481986560edc3b2837a86970ca41a5481590321d7440a520f86561f541dd520d8f5a044c28d85528f1b1e9c3c68bc6a4171e4c40b92098ed61972903c32b076948063d39200a40b1e5440b49e193c202b405d8eae93c33a8c0588fb093bf27844f4856f13bd480e228835d23aa244a7e1cea501623f0a5e1c7a7178511ee3d5826b0c8e19ba0a1c75d0eda14fa09dc14306ca04ea23bc47b06c211da900c3a10f1e1efa8ffc39f02820dd414a4d49998a351c4228d48a3fb066c29c85d0a3f7067c01f808ea3f30e7c14b51f7832e47d6041803b011d25b61cd81f50281227644e896c85830b0405e80b11d510b067f380af1d5d024604182c1007a02428f9c399052e0dbc23941a58076069404751f1873a1f028f7c03f090d23d61ae88f5120b26444824a4f8f4e293a8f6c083007e0242527c3a10f8121465278a3910a228725e6c2b301210a66133867285270a4c1b18298978f0e843df45f9821e04342fc8a7f89b6009a53cca7914fe2a242ac8a9097870e8c3df4bb3951a2f1c5e6855917792a365468bc30aba2ed2546c5630ade2eca53cca77150a157453c4a778ac615bc53b4a8395322a342ae8a82a3d709bc31f866ea3d31e343dc51e7810602428f2c5bb23c722bc8f0c97d12a1477e09980f891d3257c47451dd8b3e1dda8edc5a309bd1ef63c587bca3b30e7c14849839342260a490c9991241475e39386c6a3ab26a448051d3851201ca8e4c4410f9e472245ac99911694746098837aa39f266446851cd92ee257c45848e5915a0d664c588e486af0d5c1ac844ca39716b43c087ee92cb259c4b2454988360c8c1e183aa8a3314642a451c98f5217cc4368838a38f1eac133837a877310ec3ed83b8904b1bb44278824848b08cc1228026a38b0e7c0898555237e04fc281805500da129a8e1c39b03f604f28e0d1c11a7e1a345ed51c18cea19ec5ef46798cea19e46744cf184ce19ba53dc56f0afa158c53d91bf19e1349e8e08d270cfa34a28e0c6890cee34b28dfc1130aa508f61be83c1089508be117823d004d) (q (ReplayFast.packedGroup 6 0x22ee4c088ba92f726844cf490b9342242a46cc9a111b123ce4d488f291bb26a446e495f92be26d24b5c97d1365251e4be894692d3262c4b5494593162512492c98b1249226e4cc889a9133266444c4957933225ea4a4c99912ad1d664c48758926b261c3ac4933930a1d6231ec9690c7916564a4859489a324cc268493192621342497c92f09a124b649a84d0913724b426840119136004244fc89f0021226644c8010a63302140e847bd8f4e1ef294cc42b25314a6e290929aa4331ea490c522b8f5648aa908c085242147a63d391e8978f1e9c5e351eb8f5647aa14cc7ab053105460428150829b02140a64153810a054a41ac7a910690ef619583bc87770cac1dd483d8f5220f241bc7a9106d053e042814e8127020c049408d810602323dcc7a70f7120ee3d4883a81ab0cbc06a434f86520d3a338c7ab0ce119b63d5866c99e31eac678466f8f5619ba339c7ab0ce508561968214811f020c04751bf8f5a46fa2a8c7ad0aa1154e3d685528aaf1eb42ab4a1790f2285a4eac41f13a925764be895ca4c701f40af80c524c6022a98bc055006e0a2498ac4bd00e54c4e02285372623196c245530f8a0a137a96dc59b25b54c361468287038e07141bd530b80aa04cc01a9309897a01c2983c137051a01ba982c54509a2124c497899b12454c0e26985d092ff257c4bf5301897e121a97fc81d0df5086610c80e0930704cc4c152fd88d24bda97dc04104a14bde02892f6a5f3116c16d831ca5ef014c1bd4983930603ea95dc08325753a2e331869c9307007403749038106067c019808e80f3027c04c8e8a80ef01dc009807886bb1e4c40842578fd616ea127c35d0eb2260c481401984ae006412752db8b321dda8d5d2db09ee13e48d552f5a5521b2a483c35d123e241a967c893259e2252469c99b11a541fe97a816902ea41fa97ad0d702b6429a979c52d1fe943468688eed1db6057479c50d1a1a205640b9909ea1a343440b3907ca5e30a9c78948ab933622aa977c23f05254bb60228486a5d74bac0b4817b1eed4bae7c381611f3d0ee619583b8a16742cc7b281691dc542ce0b2817d21654ba63ec8838a5cf1fac36452cb97c62f3c4248be4a10300d40374ed38f663d72263c4c702e2056c0ba8ee0898f131c0be81691da5131e77a81652101130626484c709821fac96552e58ed61ad4338871e876f0cac1db45558f5a1552971c51b0eed4b2e96586c8a5c3043c21e81cea5bf007c12848e192ce23820d2c0830349132e26584ef09f63f5295ec64b0d8d498675780b31f61464e2dc9183929a24e24b8c971133624e2265c4cb230613d47f948a7914e22fe4cd88be92a325442e74faf8a6e14c4721496d821e25b2777c0430915254629b88d18a624b72460c7ad24c113b64c588c0899725443f084cb23224af43f288d1232a165c31685cf0c5a165c70484ed1ffa14048c992c910564b7a265c95109ea3bbc27884f5099625443f08faf033e400c7f1c5971fc53ebe27a80bf1f5d4b7e93085f6a5bb390c26f525f8f5a497a721c6b50d661dda265c9510996390c05b92bda3221fac8c64eefa00a1fac8004e439e921fac7a244cb92a23bbc26592bd11a3463c27f8ffc8997390c3f084cb098e13042cb862f0ba6173c0aa819b0312149496e8f4120ce428c01680c511a2022a96ec4f52581234645488ad1332262c46888c102960f3407352bd89e24af2960c0b71d593bbe96080b7017e3bba96dd199232613f48c7519989e613c48cc495192a2449a96ccf4125af02747fe51fb810647ea958c63125614b5641985fca5a700dc09b828b00f14b46415871aa59f1e2c40b52cd8faa0eda963c6090b754b1629c80faa583434c0598f40a01304cc038490f92fa243a721c2a505463d22459c9111165254626484c109ea13c49629009036a401480186c912de25d44cc897d11a2254428580b7017a02fc7568e431f5e020c01981c91f324b1c04184cb098e13040a485bb018a40040d28f80a57b02dc7a3494d93362532804c4f509e64b1427884ed0992131c26092bd200e401480190091fe64b2441586c9200225d44be895125823ebc31885fd0b463e640b4850b0b754b0626384c10c3e4b02965c97523c216ea964c597105618b42fe52c5a2320a9489752bd907e13c427984f509da132426384c1257a1b244ba897d12a2142c05b80bd017e3ebc80390031d5a390c9628083006640042dd92c782aa023a962c62f033e165c2fe85d10ba620c4961c79510214b060ba85baa57f02140659210a57b13d480252bb833e023a95cc7ad0f52180295bc7ad0f5217da95ac1a104154ace3a6871a91bf237c0e152b1905617f2957c03900e94ab602a84bd094d4aae1588316a5531c244a952a788be11b41bd51cd865e0cb401350dfa39a1b2286ed0dd0c2e189486f50dda366187c86e52a59eca185c7ae51bda54a4a9c306861723794a9e95291a70c0a46b2952c60f0c4618648d152a3a38e0dec25384a904c2135c28180270a42154a950c0430a72121294fc039090d25de275802d01164734363470992be25da2ffc39f028117ee2ff84d30bf51c0e384870309bd4a768ce9019013e3d7294dc1170aa524063d4843b120120e63d48838a5331f143d088430dda208294bc32901de0e541a75295810a0ed619583b4a52706840cc853ea51f49dc04192931f56) (ReplayFast.packedGroup 6 0x338a5d5cbaf17621a245d554419e5e1514795543f8d4e13cc44d52b390564acaa1ec1670b1e05229e1d3c3115150ee2c484f1125d50e60258494a86f01c4039826323b150d601993c092cf054c4b3814ea86706a415b8092a863005c04750df89d6437c045542f88c60c6aa16c1cd0396267a908c189242150ae2a294298096124a9a6c58f26994dc6296934088d304cc01a845b08c611a49c592f701924dc2a13c135284b0cfc07c54238b460542a10c027239a09a41bd541f8fa21f4c26f541d88562082a0dc2c11c3e38fc05b8e44a833067c2e854178f1a48042445415912a224c3c58bc6a8271f3c436880ea8231f3493a540f8f0216d43f7540d8f8a2082435c86b087e1c2c90c444d908a108422652498efa15dc42592490f3d502e2b7879ea8131e5c94b412981ba04a2a03c6ad0db94b1e2c492c6a80b165ca01c50709bd4c060229300926311f449854018c0e145a397c61d0e5e145a9ffc29b01154ff635287e10db9259e21c8966a7f706242ce85d0a7f313642e85249a492112a9fbc62d269d4a4629e9290a69f141c9a744d189a247842db53f58306072484053f3855a448a03cc0791c814fb60c493eca7e3124c9dd93ef8aca038a9f6c1c9040d4fae2e786af8d621abc29b93e98a621dda9f3c46f063d4f9644d893691d723ac4bc4931a4c61a9c49853a78cb24e9a980c65926014f8e28b93e1924a24ea9efc58f125d4f760528e28a7b7190c31f80270952129c281929aa7b3140c90653d78a06129a0eac5a303a94f3624284a50a62154a958c79b279908be1458285045e03241bd492da56224b29bed37d0bd14f5600e80fea7a716842cf93bca7a31c2449653cf8c8609a410a4931924a24c29e6c24906994f2e0c59328a5bb141496e53c980664f1e0c9808ea78b174c2e887950fa21dda9e1c9490bd14f0615d91e6a77f1c8c36353bd8ca6195c3bb537391a64dca9ddc56d0ab2124a9dcc54519ad235649288d492fb00fc4be53b7897a4a829dac0350a7226d407d81010f3604d41a653b39166022a9d8c11b0aad475e35391d6a65b473c99653af872a0d3a463c8c712a94eb62908554a757063c06581528fbb137c0a987dd076d4ea611c8026913306e42c881488433086444c45a5808a169c2d292f10915498e27c9262a74f0ad400c443b88761f6c1db53a5826a4bda9d1c01f04a54e8602c837a900f0314071453b900e14ec2ea539f8d5a476e04291daa6f74dec3bb535d8cb24d729cec65913694e6e1ca8140a73300cc047539789da23524c5c1bf13154e562a2938ea6d703e43ce80fa93234dac4c853938a8a4d049c0938ea72318cc2e9538f89f2198c248538d8d621abc3bb538b81f203ec9c4c79d06994e1e3cd8352a70b03140af8980a70700e432c82b50512122c00c82510f3a007c0378133026e0d3a9c0c925129d4dfe2a28492a6fb24bc4ac537b819a148a9bcc02504a14bee32c92ec82074bec1a740fd8206005c07e53778b4a1dda9bac15f26954d7635682b526b94a8e0388073026e04c4951836f05214dce4ac85e8a61300e49845371933e01ba9b7c8010db14db625e8659253d4dae3a585050d5a015401c84bd2612121403984a5026e04c490692a310660b6c38d499180aa00e425e9309253e121403981330ca60a1c3378990a6d30aec8f653678fc21b629b2c0450cb2122a9b1c897112a1f3c41e53618c7e19ba9afc6ad26bb1d2c36d51d1826e47429a0c589268126464c884a8a6b717a49acc95d124d4d5e32b86df0f2a122a9aac6a104421a729a9c79510254d4601e82b301194d3e41585f6a69b03140b181488233045408c8026a69703140a453498fc21b2a9a3c03b01194d1627387e30e7a1b329a1c01d00e14d0630285b8a3b7141c8ed533f890a4cf63cc865ca67700c411680e70c961494245533980aa009a99bc4d9130d4cd606a8026a667139c3f1873d0d914cc609080e2a65f226c996c94b0b714cae97b806ea65300fc0475327853647b210ec0e7043a227a992c4d90e294c8e23782028683007400f92f70682094c24080fea64311bc104530980aa4c2298fc20f004d4c76237874d06394c6e48689aea62b05e4016808aa5fb133c2dd49a9830626a2978c6550cb61dda972c5a3130d4b564158892a59b04c44cf52c9923a113a958c97f0df149ae01c8055262949a6062814aa4c7198c24a51c592fe24a28ccc037233146ae144831ea3330a2403750818196053a5e6c45b25f929de0999080936b010c29c848a9367141425249a9819603ea4d0c5990b3619543bb46fb8d4e0b4c37d499f850e0a341bd499b8eca4b924bbc07d12ed26663d3926a9323146c8e2498b805a498a4c4c2a525e120962108824930f141c95849858a0e4b524c0c08124d125f60418bcc8f6f15f453b43a986460ea228cc7a50a311e7e3cf87b690471e84411481f8f42207a410c7a11041052e040814a892311f4248449588fa125233cc6770cf10526040814886770c8419d433586420cd219cc3210671025e03f8096892711f4249423d883608f2045c07d0115259e19592cc926746ac2779198923f141c964490d923e243246dc91f11b5233e48f88ce92232644499489f9222227a475c91111d5235e48888d6918f244446348b9922222e231ec99b0c7924be4cd892e8023266c00848e39336238a2cac9670b29))) (q (q (ReplayFast.packedGroup 6 0x291c0e08a450f7a290c4258f228ed723fc4358a11148a051c3e492748deb1bd452388730e1610fc41d46f58dea28443e683ac8deb021421b83bd0eda1f548df8a45145e17940e0407ba9da27d4041830b13fe01ec0fb81fd13ae53a44e5407b94321074a6a81d913720e1c03d89d703e6272c1ed8449122624244d386f511c229142a4c549148e23fc90f8a108a93107404288450f8a50342a486e30de6284451f8439077a099c3b5866e91c30e1c43f8a17239218d45218a470b8e492451346f58bb217cc31885f1148e28bc0e08a45142e290c425856b294d070642287c5104501ee50c89b9070e1074a6a81d9036a041c04a820302aa01ec0e086350bb2070c470891b08920efc1ee88151489070600a85c9091501ee0838387083a180c4db807b107e221443f887308a2290c5228a47122624543bd83dd0f8a269c46e897b2492507441181c10fde1fb437a86f10b22139c99754ed862a27d4a6a8083004600541289217244a07ec0fa830d1396275ca75c9ff29d3022404a8ea6a42f27d44dc80830046005400d89e304a201bc02f9216a9cf10dc1de54e5a9c6290c3c88bc6a9c7158c2b7857d145e289c4dc80f500da29b2a6fd4e1042e020c0118015140e0df4a6f825505960efc2249229066953860419225059227d2a6fc7790efe1eec52154dd85ca0bc416f89fea9b7085c1df8023002a0fec20183ed140e094c5228a110f060e0c18487c9066a27fc47b84231b55534e179830105fe534a921c0830046005418784632485536642c8452a9af050ca2854d585d20be417a94d393fe286418489e2a9a3020c88b87b31e55280e3f083cd1405533e04283f9241d533648989a7104128360b18ec89407283450183d9142924764d7891d08a1273634289cca95b020ca568f18a85b50b403748e591ca08aa91cc3fb07fe48e22fbc08503a2136c26b927d110621bc2fb54cb900a174a962c01500424b12a64c7cd104506c62e581b0a98f0e4c3cd824306a1531688682a32239530e3e685e1104553063c88396a97f10cc23a4397872e1efaa5ec1ad0b521fbaa5dc3970f220d3291cd23913f152b6a568fd6a9731374041839304760b14166834d06221e6c3cb86d8a96f481c1dd83610eba0d3274ac3eb1325289674a8a3b0b6a2892a5ac74f10061b72a59c437240d52c630e8f62a95f203436e54ad813e44caa55c4eb011552a60418fb31de6027c86a54a7810646847b1809f203d52962408072a947020c8cd8f5b013e405a74ace950b5e16cc5164e95938e16b44e94e2d81063a547168f4f014a3ac274ace950162027c7234e95a016026474a486990d2286aa50c78f178520be41781cd0bf9527e1b88552a93b49e45278076a93700cca42480b90161ddaa4ccbc30415525e7219404a92b00f415e91e6a92722041055491872a0d2aa1dc4e12875523e0259262a91b460c2dd548b8552022a9f2d3e50a2d4b7e4a2893a8027004c96f401f803e11ec25348a78c7e19b2030c061114e038295ac463256952260ce82b70119071606781c5029d521e1c9834aa90b06740465483868a093207fc0c9025e03faa40c46708c61d52a3fc039091151f61c18338a8f71fac35390dea8f302a472654778716017c1404907864610944835475872a03d409f547388062052a38c2c3012551be2c484e704ad51b6329865728d74b6c2e7546981a6148aa33c7950a7d146640186e082530e04094410b821614629d0c3830f3d015e02b93a0a8cb00fc2455463873611d2a30c37106c20502a2fc02504a551769d1806ea7ab00d49ea806ea8b700e424554598a8250a627d9428a8af03144c05455834e03f2a29c5770efa1e7aa28c5c70f2a203aa27c1a901194f5e2aa93d70aa5513675880ab1e9d512e9788beb808a122a5edcf9b013239725d8c2af17d52eb65ed8bb10cfa2eb2a24cded1be202f46ab54418546488c889541ba8823c9a5fac1a108252fae15490ec950b2a146018bf307822ffa542ca8517ea0f345f64a85878e0f645f546cd821e075a088c0f515090436088810d004d1b1636284c50d9936e66dc8d6d015636426dcc09d016e36e26c0c1a1100a175a66cccd91b01488613c83330459486e0558ea4a0231d24a034f019e02027c7df4f318582506c9108e829b5724241d54d819bf636ac04f8d8099b3336404e80b71b6933666c680ab1ad12a4608b802695130b04a0d922124352a163ce835094eb3a7c0558ec694e729cc7988eb701563d52539ca7322da027c7f74a73816e027480847fd8ffa1e642eb4a718ad229c45428a730ac629d2542c56b0aca3372538c56919aa29c42be8cd88ad315a45488a850af22a22548c57f0af634622b4c5610ace15a45484963934e258aa23c04b09f6025a910c0ab24411a4e278860d0a2d1a36349868ca88b0a9c15082a51e01228e26c87490db11fc63c183e3066e1fc445189a4a8871a145934e93921226725edc6970d02339a34cc67f0d2a1a645ed4e9189ea3f9267ac4d909a633be3d587a90e292eae813860d203529e602080f8897312e453c84b3096a3a5253cc4b9231612ec74844b9896212e425b8e928f6f29e43db8bab0aca157c67d4bab99ea15c468c47b78aee1edc2b58cee8d272eac34986990d162f52349cbab17be1a4c69d4bab8d2a1a6c3478bd28d1b2eac3468ce10d2233a2346c68d0d2e) (ReplayFast.packedGroup 6 0x1e442b78a42923327d451a84db0106281c10f83d51e0e3c0431186171e1e3c24442c1a12995152651a85111446145452094d5143207641468885140e0df41ea830b00da27fc4dc8209083a112448b8913131e24244d38549148a285c52188610afa1dfc9d048bb81063c5a442c015003652b4a728a2300e215b40888a2690e7008c00a876b85120942226c9f529aa4a1203dd28100f627d4a6a9285018327d403c8a3529da11bc2318a4113261454508911b07a244f4522885d1436290a03dc0790106005400d807b13ae07d4226407b946a021400a801b036a01ec1898305061e490c52089ff00de3a5428a809503f628447cd8147139501ee0418023002a0b2c1648cd907f6115c2008253250a08141428db923a101e60418015003601ec03c81ff040207e44e589d701821136037830f0ed60b242338a4f29b6290a060ca1d060a490c4ff8e951176284203cc07b03b2286403c82c113fe1074178844d13c60e140608e2d123220fc442887f10e611445218a45148e244c3e289a710461a6c3428a23147e12fc24d8a2f0bca15ac4eb81f7137124664f180831232246c04a89d703ee26e402f8e9d013e38ca48dc0831ca23aec0589014923328644f1838505e210740ec80830046005448c8a4510ae21145218a47246223fc503825314060b3422484110342244c0fe81f30c6a23744dc89d70bb2041c9274919a99e284448c89cb081a172c40a49199176275c8e48a471096290c3c5c78b0f7122ee0428095028e2f6c71b40c183b201ec50c8079058227fc20e82f1089a278c00a801b00ba01bc0fb81fd0266275c4e580951236281ca5680c12462290c45d884b10ae291c52287cf08121e5c40848bb810a020c7d38ebb02be3e3a060c38505e210740ec8085107e2214319887f10e6114452192eb148a291c48c89150f621f1445d897b0fde03040b381791eed246e12d838505e210741eb88cd8892244c47982d6889b020c18882c90476281ca6f875306fa20fc43f88730dc6114452288cd148d0b0650c8083060e493416582c905be291c1df86e3084215d411d82c1140e1d5c206837d107e291422688cda4de50322bac9e305fa4a12160c083060e0b24165826304760b743ab843710fe104203cca1900f60764042808314820c042ba807903ee07f44eb89d51396246c16089ff06060b2450e823b00da537c511928f0a26425a160c2c114320c0404280950f8628440a38e371f3601b42898a228f870efc3e18a1885830efc50c830101060b0418189ff012a2f6c0a38a110f8723fc1fc87c3119a4b244d74bdb80ba02140418ea101622f6a48dc083059652e43b58303140e27fc1eb809522363aac0588e4080f315d450c8a41060201ec0ec8083002a26e41c3807900ba0b047168303024a27fc20e891b059a52e410b8a0709164804521885f0efe1144914947c80f328644dc83870aea2904180807b03b2020c03c876b077e246c4ff830304c60b2416f923d05ba08ec37189d5040610fca6f8449081a291c41f8913148a269ca06476b81060b2c14482cc80f32864520830109ba020c26b8f31060627fc48d94b9140e01e450888ff252a533c38d8a4713ae2914376809507b23fe203cc3c100f21daa48dca19083a26e41c3830103b20efc2248913134e1f0c50888e1148e246c52287c91422076450c841d13720e1c1df89d9889226de6d58912923710348e4820291c31bb442787cd28391f0e47f83f9148e4a6452245759432290418080150036278c942831d0aea26e4037805f0f861daa438ce37013e2f6a3e1ce3d013e39d23b5c0831c4915d650c807b010a020c0fb81fd13ae27544e5857505621bd450883c5028e446c7cb809f1db51bd604294b28aeb28641c2830103b2020c16683bf0892244c48a89a712f615d437a876b028e059c50888ff07f20fc45238a45119a281c3e287830fdd1dae0428fa30e6e3e6a37ac083059a021404f86f5211915d61c2830101060b341df84491226269c04285750dea3b7439b8ee48deb051c0df8a1111fe0fe452381c1148915d60418ea680f7008c00a89f529aa01ec2ba8251242e4894100831e8aeb01ec4fa80830dea275c2ba81ff061253ac4e5457593ea535403d9285063601ec37a8a1913aa275c52089f529aa076413187c3148e213c4388a3f0aea0b8c371876b06fa0e241c38a07148627644dc4575a9aa076400a801b06e210dc50883c3089e244c48489a7282253240a385d90bca272c51781fd0aae154c4dc849b0a36288c0388a270aea38b2438ca41148e213c26e84d70cbe1ba438a82e3086e28441e187cd299a113a3e1ca190f860df41c48a07148621c491847c393ea286447f8a11078627544eb807b148253540ec8449122624243e189b903fa272c0a383a88f87076450c88ff14220f0c4ea94d50892245c4c7812104061f0c3608a450b96504c3c587951486289c42f94528f871f0c89c883b813e3f723e1c0831e3d1bd652089f529aa076404181f903ee07cc50c89b913960e1c1ed80890dea0c6c131843d05c61b8c3b58a4711fe472452284130d823cea3b5c0850842213c2288913134e20843e187cd077a284237ac08314e61cdc794407b93ea535494289f529aa076404194ed143201ec4f19217062e0e140fb81fd13ae27544e583db011211244898909134e1bd42ec86310ed6)) (q (ReplayFast.packedGroup 6 0x21404194b913ea030485c81eb03ce26e44e5817f81de06aa060c3dd078629148d78a1080bf01e4042808313c603040bf8a1905fa0e140e089d713aa078402f823d148a0c8c0f280d70356272c1ef8eed02be41f2191c3bf07e2101c2248a111396244c3e48147121249d20f2c0c102fe286411e8a4503c2278c1c282fd01060b3410b81e5142223fc37a8a4713fe211412d809508a2245c47789e1050107960f0808503ca0f1c83e903d028e03bc4e5423d83c20214a67840914220794a04923b1395017e03c80c102fe28640e089d703c227544f1838505fa020c0118015140e094c02f82cd077e112448b8913122a23ec484897b047a0c8c523837f066e1dfc3c18a43148a0e8c434437f940e28640f0837f107e0f54522885724f2290a1eac83f081a1ef44e58a4301be410c4308a270b8e28d21bfc0d7142202141bf840d1396051c821880521050dfe50883bf140e02140418a4508221e0c3e494bc864708f450883bf010a020c3e69411028e272c2068a450f06211419b87ef01ae16a40d6423d877e23fc1fc83f7148e29144e587830f8a211419b87ef0b52410a0e0c079010a07045088439039e043c02f41c1810601e40608023002a05fc50c81c104a60b341df8a072632176493989e3070a0bf4042841b00be043c0e7813d0882035c5238323047a20fc425884514861ef45224323922e244c47d89a7066e53243bf883f0f82290a02fc0c1002a278c0bf805f1431070698c85d913c60e1417e8085295a0c8c1df840907e2101c5228a111396106c0f384491226269c0e08a47249617d42208a35145e073c2b2810f13710c8e9398083252a28440f2810f027a03bc4e581e7078a3ea4776809f223507964f1801500bf006c4dc806f03d6017c731417f93c602140418023002a05fc10b825307f63a541658a1105ca0c1419189ff04b6108c0e989d724fa10cc0e78a2f020a043c3d289b907162414a3b41d3812a3ea40ee81e303b60f544dc417f810a020c16482cd060a0fec1f68455080227fc5038a111396096c211817f13ae02540ed81471f2105fe1bf8321010a49f40e78a2f020a043c3d288a51372232402f81e501b2049a060c9e3010a008c00a8251242e03040bf81d313ad05fe042808302fe01ec7738ea5036e3b520bfc9f5043e05fc1d081e303b60f5651a89cb01de49020bfc08917620ab44e583fd224503064fa94d5002a008c1289225242e286418b80c102fe275c0f083a1055a43121d0c0831dd105fe04292e0818300540118251010601ec7738ea5015222ea03dd0b501363eea03cc17f00f2290c03d83a30742485a03dc0790aea290a03cc17f00f638b403c8a350106008c00a857d0ac615bc4dc8a2f144e044ca3a82550182278c10f8fc2818301e451a807b143a05fc716857d1372158c517856f144e044ca3a844d140e27d4041839f14da03040788a1913960f54044911b27ba3aaa226ca070efe0e0c17281d9077e118c50c886108a6245c47d8335066e087c06b8a6d13c505fe03d8a1d1c5a01e451a808302fe0b342268a430af215f42b1856f144626e45178a270226146c2aa849b147e1a1433e89e306222902226ca1d08c638b422683a30aeb00543df878f0915113651a89b9041615942b88a2f144e146c3c7929282ff01ec03c8a35004600540bf8a43089a5304129444d802a4804245417f943a38b401180150af215f42b1856f144626e45178a270226497ca3a849b04a628fc188867d148101ee03c8a35010601ec50c844d02fe0b2c1648575077e085c11d828b140e0df41d485b1148621843bf879f131a0cd22d8ca350f822f1c90087ff144e48bc52285ad29450ea62a48a2300da26e42be8571075115262bc856d0753290c9008a2682ff113403c8a350046005400d817f05620a248cc8253026e04cca56834f0f3a246a0bfc2e5089a01ec50c8079146a020c16683bf02fe101c20683f7140e2914508885b08361f244db823c82ff0ea4041844d059a01ec50c8079146a076426d80851396082c09b813302fe3b1c76e81631ea2174c4028a1b1eb22184521417f93960efc1728a35010614545208311060e278c4ff8385083a112448a88d902fe152426d80831e323c6c31185d3100a3c8a2a4c617141905fe042808302fe185c76f43a98106113416683bf05ca01ec50c8079146a07641d48515013e2904188830713c627fc1c2841d04b623321d4c083089a0b34172807b143201e451a90e7005e0ea4439840d034229148d285b1100e1522439c0852156272c105815f026641c21d4c02f077e0b9450c8a3503b2021427585490266201c4e58873299e10245088a0708360df42248917122623ec48483a9066e40cc3bf8167148641b440287bc8753057c1d44873939628d426d8085148a174c2d990a702be41b2403c121077e0a6c0ec8155080e10341fb81ef0116281c5228a1113aa22b41be885b0f061f2422484ed122e244c48a88fb121225ec19b92752396201a2a4c3bf05ca28640ec8015003626e4105806f070e10341fb83030622291450889fd148253643e489b6889b27d422688731232152489c89af855a439a2a4c9f5123201e4226887300f6027c2a489e3242e04dc4d7821f1f7526be00a81110915246603c8a35089a21cc4fa807b143222ec2a489e3242e04dc0998919295a04441a8891b944e) (ReplayFast.packedGroup 6 0x21400a8021108221545238a35248e49ec0fc89ff0402275c4dc80f9012a051c06c8f768387108c3e487ed1b5626720e0c6b909ba136c41f88030db229143a481ad1432100444583fb08ce272c2e98a35140e410c2d983830fe106c603c805f09ba03c440186d9110e1d2450c81ada9ba4a12078ca4f002a006c4f180f124f201ba078c07923e249e450c89b905fa4a22056c05f09ba1b7c4018809015a1ee452140ad93ea535403c805f09ba1b7c40191170db602b450c840513960224a6840ada9aa21844258a35148e48cc8e489ff13de275a03cc05f09ba008c00a82e500f2278c05686db0dbe09443a780f1077e203440487b914860e340d68a19062e21ac52384211096529c2258917122623ec4d381b1235e2844a6485d90c6a46f451a41b1871a281c10f877f066906b64fa808308c60ffc202863b043e272c51a808903d23b9a078c015004609444fa89e3010a020c9078a1101e228640d68a07043e0f2478090f481e302149078a11002a008c12889f513c6020c22183c3062e446c060886b1e02291c10f884b2976290a056c05f09ba021415c82b5015a1b64522874f0e960c4c50c80f101820f1c1ec8a11296e281a060c0c1223503c64228857148e290c3dc87c10eba0d8441b40ad80be01e44f186d5015a286407b80f1148506b61c8813b8f2e0d3207bc87d073a286a078c697148102b602f82b9056a533c50880f1015a446a078c3c1140e1e5ca5d80f1148502b602f86d500f2110c18e94cf1422106c4f1838514820ad415c82e50a2a28d40568a47109e1f3407b87fb10f6290c07889b7089503c61e083c5140e272ca568353281203c207bd4a701820f041e28a0713961e5ca5d83532812290c078c0f7137215dc51340c181063fec04f8f3e815b145451a843f10da48643888681147d01e6172805f09ba02140418079015a0c3c1818311057228644ff8a410db252e4907841d140e28441be83c10892244c4d388e1148e446c28a8a3510da293c52180c110be3cfa060c09f1fea1ecc7fd40ad80be137404280830db61b7c4fa8315143202b49078a110786446c789809f1fa102b626e805f0db60c5450c86df142e290c1c4830b13fe10743a7935f015a01e417283bf101a1fdc2248913134e237447980c1146a18d42ec80f1039a275c04a81c306b60b5a078c08524320ef45238a1110965322060c861294e158c1d485490afa28bc51189b929c61132056c07900be137405686db0dbe27d43a7831529522864060880d218218ec51a83a90c2e287a060c085241e28441e190b8815b01e402f84dd010a0c3c18882b914321b64a5c920f140e28441e090b880f3017c26e80850106076403c830f06220ae450c86d903da079c51a81b1139501e60ec805f09ba1b6c36f874f062a28640f681e7146a272c2e5863a80bf01e402f813b143202b40d680c103c207ac0f681e713ae26e451a89cb263249cc087813d0be217fc0788a2f051201b45138a230ab643a2060c1ad05ca02b403c805f0182281c09d8a1906fa0794181831103a627fc52089d7083a4c640e085d9148e1e84427891d1049074e18181d313fd0796011801504aa42d20d6c07900be04ec50c81e505e227fc92e89d703c206b477b809d1f5106b603c805f027628640f282f113fe534c52094dd0e1649744eb81e1018206b426d84d7058217f20f2c08324ee4a320d6c023002a27d412a94d5244902b603c805f027628640418217015a0b24a7082f913e902b6172821700f2017c0608a07027628641be8083015a27d4166830306220efc4ff8a41083a06b43e184491422244c4d388e1148e07044eb81d3812a3ea20e0c085263217d4220924b145e073c51a85f9295215944dc41ad948227fc26e84d703c207ac0f681e713ae26e451a89cb263249cc08791ff249617c409e806d148e1c6c51780f114461bb48a2855b144d02b602f8079038202b47ee809b218902b603c805f042e02b409d8a19002a06b20e0c217015a04ec50c8015055a06b61d081eb137201b4243413b8182020c0118015027606b44fa825529aa489418a8465148207048f88a4303a60ab439a8f2283a7455c3d99142815b074c0f282e1015a43120f2c1d301060e8471880a11d6d074e04182ad07423a9c0508e248383020c03d8f0d0e6a3c3a0d6c0c102760efc18489ff140e020c187840307da10041648a451422085c3e48423035a36ac47b41ad948a1e0c4e584db066a0cec1c19043148648042ea413b8106264c508813b061e0b2a09dca070106008c00a89f504aa0f2487193f31e2503061c980c114320c2474a89ff142204eca5c81d313ea275c219847108ea0c542fb8a41148a1b041e891228277020c1fd83ff07fa27d452289cb29aa02249428f1f062a1b0452040c1872652b404180c1077e070409d89cb035a27d411d840907e20b245228a1105ca0c0c188841b0f9227fc5208859089e244c48a8909134e25ec93a9299281e051c5238a2713ae17d4088924b145e26e42b28a34835b04ec4e58393038202241d0413b8726070406083bf295a101c1f9840b13ea284452294d502760d1c07780f71372289c2bb8397148504ee3e4841b027626e41c389d88277020c04281ad072652b409d813d00da044c5118a2f0ac2156c51a85c9144d07060f081eb03ce275c4dc89cb021e06ae077813c8183)))) (q (q (q (ReplayFast.packedGroup 6 0x13642ea446982663b7c23451ff8196474e0c180f887eb0fd408051cb901a1b7a8e4c09f01323a6a8d7c03500e64e9403b50f5816a43d28b0c4350e3543d604f8fac90d321a488d508385b2420a876c465063d4376194832d0499434604d80b51fa9420e16d837aa0fb027c85e4a178652285a821c92111513fee232831a9f873f0c7fd5009816248727fdce450136399a7e1c0870132278248ec75b0eca1ea448e46b78d6e137a5e3c17d02ca429a41ed363282a2f1c3ae883c9f23118c9554f8f8c26145a48cc91911613cfe8f085bc9e7701542544f318d3225ba792c2d1288d3c0604f8bda9def04840744edf979a466276ac7e50d893a763d481ea9d2b3e6c0af8f829cc30ab41578fbe87db0d141f64983806a260a728c4cf0b6d0fb64db83ec9307066c4c14e37855e3f42719c6230e76145a718c9410a2d38b60bb808a946b118c51a4dab8f4e1ea444a4d81a39a4742087c10f04152f6e04c8e74821f043c1034bb1a942225a5d6c2ad1f7529b62a2840a948f1a9c39286c8948b1a9c39286c6948706d4a234a418266485251fd1d1265528d6158831e8e1705f43854a2f85b620b40f54a278f421e8c37b4887868a221a512c5510ec2146c06480ff03320d32511cd17040232f250fc61111f5287645589390d2521ce0c488729437066c2eb4a1982f21f8c86f496384de19ca314c0090929165641189630c51031e06380c50b29285e1c8837a94230a7c87642bd807a0af2506c94b0b79038e092816301c5261631785971309281e95486c4940725c428b42bd857a52124ffc7ad0f5217ea4fec2a513eb1fac36249e38cc61a7a4ecc7eb02d216ea4ebc4f12801275649d86928f2f03641a787970bad1e9601b81370f49272e28b89b992e21b1244cc8d3113126de0128a78931b1a9c27c889a926b222c23b45958b2a24d24c5c2110c911a66040869892f71fac35386c8923b205c447491b8b120e8234cc58f0d312336466851692331c24362491786520cb4129491389de13c48b0490786ca0a42482c61f22f10cfe0d482c68437068c046412f84360042064c035025e032407d4135826a0cfca2a48ff85160a141bd418d831a054a47dc545117523de087837a91e7248493148ef8c2a437221fc43f08622242470c2a525cd2376224802682af055c9a548d9801a039a466c699126d22ee0dc85910bd11d664838758910f032c0c68a7890e716740a8486d8b12182c9be486b8b3a4eaa434c17102ee4102430c24b2751216e00b9378906f0ca41968254905f0aa487348258b1e059c2dd480988c6105a403c4d90db91fee31185168fe3163c2c48e6089571eac25547ef857252ba3e1c6d909b2173a3e0c4f30e56145a3dcc32f0656054a3d2c28b00dd1e1e26c86de8f071ecc2c244d589aa1b7a3b5c79b06990ef6207818707791cbe40681a11fc51c764ab89368e2f13f497f471186b208aa386c10f02790b8627c82e08e170abca3d46fb8062488237ac76727b51b6e2c8898a8d33138ca1f463d89e61cba2ffc7270df517e60aa8a248bef18c441745f589f650aa2e9c3bf288116c615392228af31a645d64575806a509a2adc77d281511fe23f863c83f310cc0fc40f18ab203c207fc03501fd152627d9438898f18cc6c04455884e5042228c4e9262911360e492e4889700fc2424111872a0442224c7ad2535110e231831e8207040c00c44218b3a06242e9441d83ee4842208c80d0329102e2c485e8880f1494202c035026626a2200c0370ed50fe60e3845b040d0fde31f8cf087e7165c1f8c62f0ba10fb6020948287bb063c95f43d5897a4a7a1e1c59b277906562ce81950ba90ea60c383af038e0532038c3a900e24b3403943a980a601448e8899f00ed053e0e485a3030e053a1d1c2c323cd0e86308854509ee17a21cbc03520110e260999198870700dc8e9437f8a5a16e21bec18526510d6e07580268677170c26f433789ce253493f85b9099e1b1a19ac00b04510c8e2d193f48617122c9a986d885f300e425e848485c301fc02584b312610b0628d8550847b12c4931421f8d4e4efa0fcc1f528c507b621387cd07564c6c41041eb8e3a135438b41e78c0e50fc4a5946e83cb032c0a641e180b24c7a0e9c4f726fd070e089813c83831c3438984de83631f243f741ad8f0e0cda085c4c721a103c62ef810a81b31e7407a93ae81830e3ca2940ad884e530a03cc4dd09ae4a0c16f405f810a036200ac05f00f2030450c80ad0029036690383bb06c21d743df40ad815a1d240d64015802a03c452140c1802a290c02f84dd01ee1b6444380f0802b017c00a84dd01b21b645228079250a030450c81b114221b7c0418a1d250207043a4888b05be28d44ff82ed13c60ea4a5c944d140e02741e68fd0838311cc21a84330862291c4eb89ff108202547f040c18362284442b94dd078e1d2406041b193261bd450c82f113fd036600a807900be02b436a89f529aa036450c8881222e53443d994c481b31b544fa94d5010a483c508808307863c92056ca4129a64a1200ac07900be137405681b11486070400a8a410db2534c201911710be286200ac1c1057e1b5452280151432215c88b82f105fa27fc91f89e2802b1b54522877b077e1ae494283ed08020fec5088a070f920e0c50e9281002a1fb40e189a313fe23ec184833504f2278a00aca071396) (ReplayFast.packedGroup 6 0x113e194839306f50d562298355089d182630491230fc6461a304c7e50fce46d2177c5d9237a1822173c2ef05ce277417589e685cf0bdc1738a0085df27dc4ed82ef13d52d165a28c17168e17946124b45983a2d142ee8b4c983b177c2f08c1c8a77210c6a4853b1991506602a84bd00724c24039920d07ee3cea1fac03907e94eb601c84bd00aa01d22e9c5d32855210e40d8842a49b13a49264a4589c62912523c4e3148d275e27089d691df076447745ff8a0217fa98ac62f2831384e022931486731e2419c4b81884e2e0228cc74f0a3126160e68984822f045c9d64dd79baa375a498d37f1c250866018821883cf13840f347dd810a1f72030c02900c113e627c8930a78b13649e254398a5a0dfc46380e286ff138430b837e8567020c01c82b307e926a63cc853e87bb06fc2c8860d1eed07de2ce80430a720f748fe81f7135150662cb9418a4b7496c2a453258cbe1504415934f0a0e4c924c6c47d13194ace28392b2a85716c48915427905a224a8ebc6a727a2475aa0ec7710cb9504e3b8875f0a7d50468f489991ddd0e6e1028207073604fa9a1c017268528461538a10982b48f41014b09982a0224584540f8266066410151e582f24794228540b8f6612cc674540982fa492a8e2d48f238a500639186630d4e13e437c53f58b1e18149f9c1bf1eed4e4e2599392a7bb005c00e8072a7b710f436653b582f248ba882c29f054e441242fc53b1a92216629d88589087210c6a4853b2769210e423884f1086332a42cc8591a9914ee42f884b0a754ed64238841198d14ee42b8d4a831b169c0c643f587aa12f402a86f525f90e8696d853a832b074c9ac83a0831f00e4065818f0a724ed41fa8194a77f4f842fa539190024e429d9c64b28c94eae01c929f090a1e64320865ca753141c38f871910561d5a9d2c2c3289d4e8e35784dea6b7140c02a84a707ee01ca99ec53907e11c9e35384e70e4e2382908c1c924214b5631892d49f5f3ebca0250119006404297ec3d5267a0be2412c4e91049191e13586470ce121ae97e86ca87eb069c06583f510d546e629c8982868300d4038813307120a241a04f7789fe15149ad9428944b28942ab43398702037419c4dc782ce371a76dc16502ee3dda12ac041068a0952761cf391d86058c76d46098c1246dc30391a097cf459c795809f1fd12dce5f38b7305d22e125f3c2ed05ea2f9a304c6090c26466a8d9d1bd2372467430e91b29183165c9a788c1123d2e2601b93a300e92e063e683aa832f065c9cc45218a42045c06a430197120c041798b8097132e241788ba6a743027c6d351d3806a474a9cac09f0162354a9bfcdf926fe369a8e9c329065e04cc8e9537fa6fe4da404f836906be0db41b590dca6ff369c0558deca3bf00d48ef52d18a0e4b429bec19d28e11ee60c487b8a6f71ab4a025379830a4e629bac2e3062d4dce29f9464a6c737b414f8de0a6a701a40318026a697200c36c534987b20f1c62e4dd59b4e02a46ea5339899e16f298fc083263d4cbe15988e6845700c4115531f80664bb298cc2b511cd4c5619683290cb2095297fc6510e6e1b1a473c28911cd4bb6196832f2671064e0c987b8a5d70b0c04647b98b3a1ee2972c32b06524b949758ca5078231c2975c32b06520f1c1ec8c5aa5cb0cac1948c5f18fe0f3466152e18c964d242e752cd8c961494244418d81960ecc0c6527782ea49da964c80522354b1e3128f5aa57f185c28b4ef38c2e3bca479c8f312dd4aae14c88a708f6094210dc4d30ba900ee01d821aa5371384a1d893913ad4a5615b91eca52714942254797872a1e5a947c4bf25d938c62728e30a51b20043e1463d89c218f21e1c59907854a2696d862d0b9e224c29888290eed38c630b8e3108a14a0e065818ca5034ecc4bc5265a4c649943634a5394a65244563527d82f616fa93dc17b24ef1fac2df52738f66151468c51cba71a472a92fc7b3127e2274350525d91d61b1a927c59126e64dd2926c17908a2478c9b845eb89f2207430785450bd5465e27184e1232d492e017948a8dcb12443728692a4931ecc69849618f663c8a46bc8d712c12756258872b13aa490a923c64b28b5490e259939493ab24944ea49e38962278a920c52528b548ee328923aa47f1db4408522f8ca248ba0b6c03102da0ccc070521f8a8a345a6b9c1130aad08ae199822a91cb05dc19988e50115086e15b821a92b725a449d48bb8a8a06e445d859102b625644ad88d3124a487c0a44d719ae635c41bd4f5d9eba1ecc7b850dd9afe35f41bd48e7806e4372461c8c311cd3dbe27984f11edd48ee6138b750d0a30aa91ac15f213d3e3e3a08f8e9b0301ac6c0503588de18cc1055031a06205940be90349bb7376c6ee837a9ff70ae43a78ffaa4670c6418b84650ea117c62f88552a45f0ab4353872312ed202e3fc880aa4530f6456a5225a2b2080a57dcafb15f219f457e52238a66033407d41d58af233a46728685175d054e0ea81528f07188c3c14b03956e2c0c3428b069def0a24009801923320cc477b4873838e0ebc439522186ea0d8c09e482f905e446a90fc00903a548767e882a91f75485e1b19216a433026491a4f25836a3c923dec5770ae2308207bc7bd01ee082a90bc36105c514ee29d85d50fea4dea1f8c59703360fc290ac19908c6082a907c7e7258d146615c85189dbf)) (q (ReplayFast.packedGroup 6 0x2bbc3418af08693148c3ef87768633222c1009463086a0dbc1ca8b1d02820e0c1ca879b069e03ac06c9365238233243a8922b09ae137438f425981b20964186c0f309150a063d48435142d09661ca813f072a0d3c3ad80f106262c74200820f142e116c09e40f1860a0a0c66f8b1d072a0c6411a8249002a1a3440c830d04e20d6c12c91c301e109660fa870c81e3337c1418b1d060a0c641248395103208d400a868d061a09c41ad834f163a0e541a4813f163a0d243b08cdf0506113c182831904921a1c11a80150d1a20641868259042e0b9406c805d2166080423787971dda23c41c68697050233fc68d8b651a5223b44a180f091e32f4c5db8bc9151a21742d791b68d170e3414088f10f3d1a1e590869715750c363d58395142e116c673835b02790c162278283163a17941ca830508620c343e888190f360d3c94b80eb26a21a1c1368a1713ca1a5c3428cab185a1a2c59349e593ca19f455e8b770d162e624f2cabf17361a2c5bc46878d0e279433e89e710c127964f28cc88d0f1a5c3428a491991113e141844f061a1f4440c879b252e1a1a3e8c4310f5609bc50b4687963a4d44227830d08620c1414185e501b20e54194879b069e03ac34384990fa209b40328a17195227a46178b7b0d0230ca4f4c7ad13d2292c3408b290d1632b2525cb2d0d1632c24f4cac1173a2ecc1e780891e6d1f463e88a4b0d0227a44304a4b949a21823e8ca4b10c11a1e3d5908323d512660ea85791a7e1a1c5ef444f8506337c58e85e501b20e5475e9351194e0c64613879b069e03ac2278a1317fa2bd45ce8861011212646438687181232b224ccaf5142632540328ca90fa2328c2d78f1a889f0e542f28b1d19be3af46538c270f360d3c075828306324d4406c844f13f22dec5698c1117d2218424c8ca90fa230842d78d271a7a07d4901c153039d34f656981e51692051c04a8f9e9a4f10cc22d81e5021530ae31f826b093e19c2604c7ab04d6285c219845b03ca4a84085449980a6019402a8c0924561a1c617444f872a179458e8cdf1d7a329c613879b069e03ac9a88283089e12640328c2a889f113c4e8886098574d441c1805300aa48ac2278afd95fa2b043438b288933179458e8cdf1d7a329c613824b01b212141ca85e5163a337c75e8ca7184e1e6c1a780eb05060c649a88c2b13a2332424c84be8fa3175c98187d0995308040a0449993a2126465483d116661f464408a210da220542cd87d109bd32a67898e7101323f42615cb1d1d7a4d442274c279952309c6154ca78506337c58e823504920ad4189801516461a3440c8d3b194e09ac1ad8ce780ca127c02d4ca799be1794654839524a634f41e991230e6a4494237813c835707ec0d5428399be2c742f28395061e0a241218283195230ac61381fb01de04e2613d3511646113e1e780891e250a0e58e8289072a050458e828304860c3c18a8cdf0bca0e54194820108b607ec23791c7089e4d446938ca70cfa21746138b1f01123682653cc29194e2c84345c089079e361233cc6790d16339c3448ce4a38312f40a050b3872a04f2840cf551d9702a475b4ebd81de470a6eccee91a7302a47534a3d9a7228f475e81691d9528f60b08a3c9a7305dc8184d379a6e2acc56183d1155934de2fd90b3168a0f941e78b9e99c70d3c3b080d499bf192c5e8cb1d01b22faa58ec0d929220e543b58eee9557274434889ba92db01b4244467f92da19fc69b86951a7119fe341867f1a7525b66718cdf0cfa3382345c68b0d1e34fa3aecb290cf62b020a9c153029909ae135875c8bcb0e5421785e524060d3240cc4a1238234ec5e88d388ebb09c41ad45e5885e0e541948aab0bca0edc3b2896d13260e5421783b70eba0d3c40c835a82070c4c3a688a702052c46360912292db4bdc4b64aaba4064a5a550c2af0fd62b523eec5dd1bb2366c04d8dbe8bcb482421785e52102481a2f2c4d30fb9177e0448b448bbb17742ef8b0b0bca2c722efc5e10bbe2c422eecaa3154217745555209872a10bc1a792038eba0eda8decf2d01563aca776c49b0aa93a4e0578e8e9a932b3456a85ad159520661078818999321843b5435b81e60d6a3ebc2650fad16e64eb85b9095a4a4a466c4e31199038e014852d01c531c601e808e98c713842c789810c0e4cb2622c3d500e6146c2528f3b0a0a0fda46bc4fb037e181446b4c1da6b6506247dc1bb0c16162447ac4b31eed1ad635a84de917718643f18824832b18440ca489f9dda02a475544538476114a3ebc261004d0c963eb883485af15143078580845b0c94193889e844f23d416b4005845a0014113489989ee22ea0cac591037212cc27b88fb032a2564004889896a32d4404a8c44982f1d749044bf38c860852545cc710782330a1cec39d0f7d21ae4a6927f10d52a0654b8a810aba2a2a5f6d41506392f463408bd4894312845e88bd30cee2f625e8c6910d0a34da250c6970cfa1a245e842c38892009c250811d0aad068e0d182c28fbb481c1db80cb0b4e1f72367d3d30d9e137a5a6c6ad280528060df924e91af151446b49eba7024dc246bd34d11ae102a1f1c0c50b1e00a4a1c42c385864d1a1efd32923da067416343db87b60f7c1f283e118c50f7e1ed8c0307c62fb21edc3db07be0f5c5f949dd8f921fb44edce9324e9114e1c9813a870b1e8c1c2825d2405) (ReplayFast.packedGroup 6 0x9fc4c790f71d1e1e7c97b803702660d3c22787610f3608d453d417f81b20e545078c8f19221e6c135834e82b70f4c0d8415996762e54212814707a61f244ed81b082a74a1c79640efa982054c1ca805701a60dbc23881fb03ea080423980d90da20f443e8815924a62204077415982b6175c24e849b155e2b0c54e8ab70b5a15bc04a901682a70e5402b80d306de11c40fd820101b21e6c3b5823904960d3c075813329821a6c0f0835b04e212fc33f40efa98209ac08140d3a982034c077817f113e056402b815303c70e5414891f900d2018c03682430462078c0f4868f13a2009a0f4c015004d078e4e2802682a711dc06980ef02fe056423d843306e6250c02b80d90652054c0f485d70692056c24e849b155e2b0c54e8ab710aa16b404a81e3204a4a9c7da449b8d222c9456d8aa5160216b404a849a893b2c1c5998adf0cf22b042d6849b85da3faa1e8c3d10eba2c8a1e8c3d1157619dc55e43d18d0a1a4458f434981a603bc0bf847701b2015c0a981e90bae227c0ac847b08660dcc14085e5072a4ac434383490936127c032805b093a1f7449a8d370d0a2bc459583d1159d127e1ca879b069e1dac11c835a893727444e689ba86931e6c194922b0c7e4d8424f849b0e02332426d83488d0f0e54476876a82a711dc06980ef02fe05642f280d9072a2f443cd876b04724ac4125834f02a61f4c343835a8da32aac00a447781b2056406980ef02fe0e5409d925300ae11dc3688eef0fa703cc11c824302061a6c1ad8c2b09091b4602b847724a6034c077817f01b222044418a210da21f4c2e888149107036477744778402220c23b49c98ade461a49acaf516660f4456941af8efa1e04599417f83f605fa077cebd01de06940d7455b871a156a077c05701de11dc0fd93288e1b3ecc7f480bf201519fe3868afc81df0e5406c80d3065211ec1b992a701de2c0a33ccaa7012a2b7a0d7cc71292103be07781ae8357446c88380bf1569034e1ca81ab01a5169e30586072191169686c90cd01563eda069c47b08660dcc2f280d9065207940a681512922034c2d3944a83d3080449a415b96322c4c3488ab882b311ec21985e5072a05540ad820102b2079409e41718cf219fa0acc15b040205640aa847b273251820adc15508f610cc2f285a5139207940f4815982b205c40ad81651dd105c676b817120f10566789908902b242e2588cb110b5e16cc6804b1199f216d46954b03a8ca4ac404941e982aa47d44e441db83b607a45aa85b516c52ad6883911b01563eb24e4c5a521651e5e55a845ba37a3d4211ac1550f2e5244a11889f08b6023411a80268b4b11ec21983730bca27240aa949118e2169257cd10720ba058484c4aefa23605ec0b490328b4b0554a4880d9065216943044ab5956a0274883817720b92ad67c381771fed2a86883905d02ee3cb24e4c47b02aa10cc02b85e503ca04cc4e489fb23ee28f45469107213205947964a8d815e292e0518eb2947b397c71781651d1d27fe05180bd201927ee09991f713d227ec4ff8167015e396a4ffce2901463aaa4fdc17d02d238840518ea093d3441c0be81691db127965da85b5179d27862b78855236d274e89291210c26446a4e4c1a5138f04cc544447b872a015c2388a170eb60d3c09985e503ea07ec0f2820108e60a0406c89c71392441c6ad847b034a02bc6c249c98eb60d3c6e289ff02ca05a44e4847b0f5a06942eb88011b3a360c16582a5168927266cd81a51c35271e4ff87ad0bba37da23dd1f708f5270e4ff87ad0bba26f66cd8d61015e380a4a1c05708620b72478c43104da285a44fc39501d6338a177c2ef23651a6e4e8869b2959216e86883188d37271c2b789c88b4b16940a8460982aa1e5c22d457983ca053442d94908933083c128447b88f612646e38e04893305f40b28dcc88f70ddc1b98d951ae205a46c2445b947a116c81881792469116e51e8ec2889f02140418a3d20ca427c0af8f3882a7273c4de84dd02a61b7458889d287cb0f944f08e1e87cb0f9477880a11c550f9605280a91c450c666ec8f16860b43d444f40f183ea03c2141c141133e46ba12ccf3b094a141423d41f98f4e1ea44464057a982015a0eac49903aa15e4341869b17b1040e081810b157a19f455f410b8d2e510a081cac1165a1a0459440f18866480a02bcb1d01b24d9406c80f104b21e6c94b831911e2040c4a1844f021607e458e9351072a0d3c2f2830506260a0c19480570502205430487b308b6449469383e5142e1a143d68a8c9287175c510859b0ba118260f288150c1244948dd91b71ec642c40b48aa08c13447430492cb0d0a2cac61883cf195d1f762fd85dd2241015e1bb836f24264bdc02b84be87cb1f742b78c0d07ca341a3eecd2f07a6327a22dcb030ade2c543428ab882171e6c94b8395069e0c4c2f280d90f56042c22d8a1704d6136ca5685d10f6644949288153938627ec50a83cf13a5042e31f946306de4704338410391e22c7412c82390f3603c4141839508de042c8e08102821709643cd92970632036407888810bae21d4237845d11e22c749a88395069e03ac18282830bca050403281532426042c0e78a170f5a27fc3ee470d8e1a1a0c34d8abc91e32c7412c88ed84960364242470d956a1a1457c4319963a09641ca824b060a03c406c83190d0f12140328ca88803))) (q (q (ReplayFast.packedGroup 6 0x2cdc5578b8d170e2dfc5c5878510821b0c0f440ef81de18ec6a4838d16e503be07782f31de902ce118806900ae0e54233813d028203cc075806d00ca0b9c05941739ece0a8478440b387f60ff40468347068a1164232846707d60ffc19480b3061a0f4c1328d49063217e40b9816704c241ec941818d26ed0f4e21283d31df910967958eeb0c3643846a48c0b0b6a308a1e9c31905ea0a847af8ef90c360eb64f28ab8863335242fc8319071b16cc1a4c5af18250c66a108b72861b02340a28f2d05ff03bc77a4145828a432c179c0b721ad02ce3d583d105e62c4417f86511bc637440598d7885ff36740b98ddc85e71eac7008d951c3a37ac14f923a85cf015c1ca8467027a1164232888b0502206203cd28500f20b9a140c05707f61eac3e88a1704d60b9c942426d89ba009a134c85b1f5241f418c42418b3a166406a423184620804069945b0481099650890e084c30ca450b92f70426009a123c4db0ba909061188201273508c602b83fd07fe175ca3a805707fa0ffc2eb811107f600dc1188235850a1262118c05700d20ca4118846308ae474423387ab0f4e4a7c0368757103108c602b83fd07fe034c2eb420f868a08541ad40d3872a03d409e406980d203cc07a848a80d30e5402b8069041e0ca41ff83fd07f60a0409e820108c607d422b91d126fa034c1188d9b1c0602746df42318f5a17745a280891b72360a107c0690502015c1ff83fb07fa4e6c100846303ea115c9be80d3142e1eb44de85dd168a02246a88d83014635b20bfcef51ea202a47594069872a01a40bf830d027d07a60a389dc83c3389c13e8efe82ff51d4034c06900ae0fec0bf8111041e00dc128417f80ae0ffc1fd817f0d5a1b7a0d8ccfb18222ef4687808905ea16cc796418190aa0bd488b417f80ae0fec1b7839506ee0ca41ff86e100d252040ac91af02790566035848a828b02cc0a2414d816a02dc04f8faa828b02d48b440d389aa1e1c2fe4069872a034c034813b81e604fa069c39501a6044407a814481a725b406940ef8166029c75940d380ae0ffc1fd86e1062a0e541498345027d02b65928b010b5a2c4a02bc3950bca015c069836f08e208040fa81fb015a03bc09d9491028b0a1409f413b81b2175c130826501e603ac0f28133298205144fd80270106056494240ef81a602b41ca805706de11c40fd813b24a6114c120808d01dd051634d87d681df0dbc4e38470815b0e5402b80d306de11c40fd81f50bca03bc056813b24a603cc0a689c7257605120a6c36f08e207d40fd81e5026627ec0bf81a5151102b6077839500ae034c1b7847103f607d410085e501b2175c056879129760d3c0f28133029a27ec0bfcc7102b32a3451e414d872a015c069836f08e207ec10080d90bae07d42f2814583ca27ec0a240ad872a015c069836f08e207ec10080d90bae03bc239883f03ea07642f280ad029a05646528cb5173e16bc2b7855b028a26544b2815b0c550566077839500ae034c1b78473107e11c40fd81f5040207642f285b502b2328c5098b4f173a051417a82ff05da2ff46588c4310ea09b41348cb706b605fca48834f0ab2091c3b08c99046a46fa0acc0ef0b6a0e5402b80d306de11cc41f847103f607d410081d90bca05645cb8b390ade05140bf8ba110ea2e6c17982fb16fe2dbc3e892b1094105fe3e285e1085a16520acc5b5072a015c069836f08e207ec0fa82010bca05fc0a282f517f24ac43488c9c828b441c0ac814502ca2be48fb8f2c82ff015c1ca80d306de11cc23881d90b6a20fc2b7855b132a2594315917102b702ac80b414d815a0e5402b80d306de11c40fd820101b2175c0778473107e07d40a685b50f020f4c3e4815b220e26744d2890911b605fc1a7879b030206c44e48b3d0d222d720d8c057220e03bc1ca80d306de11c40fd81f5040211cc59f82ff16d221d40d88b6d028a11520c0c425075905fe0ec80d702663a4c0c0414d872a015c069836f08e208040a68d35179e28ec0bf826b0d0a34ba0bfc395069e1e6c3488d2a829b02b41ca805701a60dbc23881fb040203642eb80ef03ea17940a6829b079e05fca48834f041e1e6c1288579007a18220bfc5af03ca427c8c381470ade2daa0a6c39500ae034c1b7847103ea05345a58b6b16824ac43488b66829b03bc05685af072a015c069836f08e207ec10080d90bae07d42f28147029a2f8c5be856f03c25244123817e83c30794857414d8bca015c1ca80d306de11c40fa81fb040203642eb85af02b205340f2813304fe397a0a6c5e500ae0e54069836f08e207d40fd820101b2175c0a681b1a65218220a6c5af029a005c0bfc08f0f2d056684c81e5029a50c455040ad81de0e5402b80d306de11cc23881f50402179406c815919fa343c64b8b59177e051c05683cf18264ac43488d00815b20fc88382ff1a1621d468980ad263611520acc39500ae034c1b7847103f6080406c85d701de11cc41f81f50bca05645da8cfb16aa32343bd8425028e0f4c3e49275220e243417a89a518161a440ad92b116210566077839500ae034c1b78473107e11c40fd81f50bca03642d9815916ae3254212814707a61f2493a909f121a07944d2834f0ef2056a0acc0ef0b660e5402b80d306de11cc41f847103ea08041bb85e501b20ca43bd8159071a1a44342817f07a6056c88389a304f2) (ReplayFast.packedGroup 6 0x34ca6083eb077e04e450b87d70cfa28aa09cc0ef0b6a1eb479d813903c606bc6458c83192a123c2b38e0a83c7344467b8b0919a6123c2b38f42835f109c37484552636503209cc15d02ce35d203cc05708b2119410080d300d20ffc1ca8079145a04e45df8243298e03cc07587d7142e0a3c3b38063041d04e602b83ff0402034c03c94c11a1e1a5c08540798216015ca6083eb07fe01e465a81390d2e2e7a09cc05707fe0fac03c94c1196a285422c846500d20e5419491c70486531c0f28caf01e603ac64487d70ae6285c14787ad1e76088464d4079821621dc445805708b2119441f820129820fec1ff839500f230f46a6877d035e285c3d687ab1a4a35142ae8139068a078c0f2828f19da3cec110c48f1c15078e5f282f71bfd04e6a60805707fe35341fd8c3d00d20e5491394c70272085c5f2805d05ee097434541af872a04f41bb805707fe29441fd8c3d072a03cc075826b0fae05cc6a28be503d6316437582f7222901e60858103028a21dc445805708b2119441f820100d20fec1fe83bf084e1f340d788211356242c22a815d02ce078c1108a1700f2531c13180f303d6023477d4221812635d203cc05707f6222c43b845908ca01e4100839506ee04f402b80eb01e621dc445820107f60ff41ca809302e607ac77d41e39116015c22c846504020e5419491c7044106bea60805707fe1bb437481af04ea08c462b87d11a8506be034805707f60ff41ff8395035e31445ee94c704c603cc50b8c3105f602240468d82835f0ca43e891c71719042e08181451116080406994c100ae0ffc0858d470b6a3422085c103028a21dc445805708b220fc10080d307d60ffc1df83950652042c0d787d103c616d45dd8d0303ca1a0c66841e391162f846a081e50d0633aa0d7c1e30b6a2f8462a8d4b1966471c0d78d4083c72eec6248d0d1926471c68181af8de607b2085c0570402034c4458103028a1164232839504ea04f4342810b0b6a0a04681410b84ea222c02b845908ca0804118410390ee222c02b8459107e0804a6083fd07d60efc1ca8329053e040c4e78b3102162b740f686f3164e1eac50b826b0279042e02b83fd08ca222ca608103165a01a43e8810b157e531c13180eb03c5040e194839500ae0ff41fd94c108b2222c0818ad30d2e08d4556410382060ca41ca8057077e0ffc1f583fd29820804069883f08b2222c14f81af16660bfc5618235a38e079417941af8f921b043f681af0ef62c1a081c329072a015c1df83eb07fa530422c888b053e2674484826104ea0bfc3e48697046a2b7c3e8810285ff09d4445805708b2119410094c107fa0ffc1188b3284c326744d38329072a015c1ff83eb07fa0feca60883f08b2222c43b829f05fe098456b8aad084e50348e386e9159d0bfe5618b35238e109c3e688210dd22caa130c99d12120ca41ca8057077e0fac1fe94c108b2222c43b829f04c20e5402b820108ca01a412194c701e603ac0a082fb250a1f5c5f9935285e71a5457d429f95e62bd434b8ab3238e0794200426197022b1211ac423075508c602b83ff072a1a5c3428d4104430a0409e41e580da32a20a2c201072a04f402b83fb07fa03cc046814500ae0d1444584590402034c034879b07f60ff41ff83951dbe0504a5781e50ece19720f2c05707fe0ff4123834501d603cc034879b072a098432e414583ca080402b8465028a0bfa0f2c20100ae11940a28f2c83b73c6c887829f21d502b605683e482e710c4478942081eb2c1458b85ad165d01a603480f528e9056622b815323a103d602b83fb00d204440a380f50f3a08c40ac8153142d056602b806901ea0e5422b813c82a71da429f4147806e08d209dd0e105423bf2078cfeb014a3a12077c033011902ce3eb829080d301a4241407b80f64a1a034d4c100d102b68048fc280f702bc04e8e4880d7292c71740698462015c1fd83fd07fe0e54077806902b204fc654814101e60ba4231808d02a501a607780b3046201a402b83fb07fa0ffc1ca80ad00f604ec036806b01e202340a38f6b1e5a3d6c7b384630d8604f477a83450c4e3c241108bce828f08c40348057072a443c231813d068a43ac156914a827708c4034805707f60ff41ca813f028203cc1a28463011a43cc8bd82ad1e5903c605980ef015a01ec118910f00ae0ff41fd8231016603bc056807b00d6118c046817f072a015c1fe806d00ca118c09e801523820d6c323808907a102b611882010c7501ee034805707f60ff41f583ff072a04ec09e814101e603ac1a2806d011a0b9c07880ad044201ec7918ee71e1a1f8c31081db163502b658880ac8277015c1fd83fd072a051ca4d813b0119051e02b846300d2051c036806b21c2115c23183fb093237bc50b414780ae118c1ca813f068a4382077c0b3046201a402b83fb07fa0fac1ff839505ca03bc10081f528b604fc079834503ca02340a3817305ea0a4c173414785d20bcc0a38b4716862d2c4f08b4885e72ffc5fc8bf713c22ff2174cd4905d20d2461142e98b6a16cc605414785d2051c5658ad3159a278456a42e99cbe02bc77042e785ce0eb42d985ad156d0b9e5df8bcf0b5e2b0a0f4d025013a3daa077c2e5016608c402b83fb07fa0fac1ff83bf072a04f40a0847901e601b420c8433086a10c404681e901dd05ce882817283d30ba417a8b8f1706)) (q (ReplayFast.packedGroup 6 0x13d42798eb881eb11bc96a40d39bda016e6f893a100b5023641592ce80f71ecc39a80798a8a347a02dcdf10ee61d8c6ea937f0d72016c8fd897d01a5016e02d8d8700f64dfc35c807880b7016c01c803f00f5016e07a937f0d7237543b98763030203d4246937f0d7200f43b9876306d60d7c1b68d770272016c338865d0e6e12c43288ce100ce023209cc0f51aee4dfc8e686b90ee61d8c328865d002903d64be8d7c815f210c42f8cce811b1efc40c403d81ea0234057803d0536384c9b140f5811a37b4057803d054e37e2057c36b06d20d7c1b680af21b903ce1968329008a0932046c08d0d724dfc6f8408d807a4c9c0468de1007a24c41568d7c815f4c9c01e408d811a00f414d88e71aad02366f8897d011900f66f88139015e4dfc35c8dd5007a1dcc3b1939501e619744be807a81e703d46bb804501e60c4441b40f5a3f603d209cc21726fe1ae46ea87730ec604e40c0d1fb01a747dc32e80d2827301ec057c0af007a4cbc09c4173809608f209cd37f0d7237543b987630cba04e20acc40d04150506194832f23bd00f601e8df126fe1ae43a94139920603d68fb80d281e7011448b403d807a03ae6f880af86d60da41af836d2742437203cc773262e4bf201ec03d0ee61d8c1b5836906be00cc98f867100f21ae49e08749074602449bf91e7146e11cc88d82911bce37ec70b86d3088a09e45d48ba30cee2e9203cc0791be202ac6d34079807a00cc3b7876306d20d7c1b68079015e24c407594331206064c8f3881108ea37546eb81cf060e385c6da911b088e1f945a840eb8ec61dcc997865d0ede203c0758df481df19444e540eb81a600ec8f691f7062637546eb863b1c2e446c31092e481a71d8c3ba9372815f1d5c03cc74d1bd900f601e874d289100f603c803d015e353c04e8d52815f028c0578d68807b0d7c1b5807905ca0a5c069803d01d603bc07980b901ea4dfc172836906be0ca42398e171bae379c88d91f7088a370c1998b9081eb0d7c1b5836906da03d40358dda81eb4df46eb40f3a6fe3572077c07906be0dac172829701a600f40758763146e03cc6b28d550ca203bc5ea40f38d7200f4172876f0ec60da41af832b0652028c05c80f3102211cc07a82c7150903d635c8de50ca20b1c5ba40f386be1d8c51b80f300d6377a079c03d01e62f543d98dba81e719440358dce81d709fc13c8d5481a70d7c1728763146e1dcc3b7836901d61974a4a881108e6034c6b18d591aca1f942228ccb01df1ecc6af40d381460b9407580d31b8103ae36991ec81a71ae43ab407980f2034c6fd403d807a245a069c0791aba1dcc3b7876306d60d7c3a589311c2e36d405080991bae36348fd897d101e384414a865d1bce1f8c328827d17ad01ee03d808d814a02c46b4407b9aa6027c6a740799aae02946d3406b833a4ca2034c4af0a2d015e0698395028201a402b83fb07fa0e5403582bd011a03cc913406b80ae118c07a80d300f253041fd83fd07fe0e54a3a813f01e603ac1a2813900d61f5c147406b81a651d402b81f508c603d403c83fb07fa0ffc035807b05d2022407787a9138503be02b83fb072a034c09f80eb01e6118c23383fd00f20ffca3a80f503ea01ac03d82e905ce0bd488b94c1011205641a2813902e627bc077406b80ae0ffc1fe83fb00f2118c069947501ea0e5409f834500d60ba417382f503c101ae0358f2c82b32aa45538aa3153a060454f40f581a601e402b83fd07fe51d42eb40d380f25304034805707fa0ffc1ca832901a6118c22b84670266489ca6380f502b2019497b87ab25f61d5c0ea41598bae092ca6394a481eb01a41ca80d30266489c12594c70f36015c19480f502b212040aec05300e503d6194839500ae0fac1fe80d303ea115c0998069244e08e412594c100f2118c23383fb293605740ed94c707fe068c0d7911701ea06c4796905d03ca078c311916883cb057c84c942302a24ba42ef91788363445c174861903c60224760852d0f6606c20f1caff1616157458c40f5a22e0e54913917120b63cac0bc936522ea1d5c8b3873b01e9068e194839500ae0fac1fe80d303ea115c0998069244e08e412594c100f2118c23383fb293605740ed94c707fe0b9c5d981a322e1076e3d692f7004e1124a118520835f034c02b83fb2936118c03c83fd07fe0bd4174845b00ae0ff41fd807907fe0bd4174809d016e40320d1cf5b013a405a0aed4c707fa0ffc00d9285295a01cc240869b13be17e417a923903d1051686685a7219504e634d94ad0bf2076c4f889f30ade27e2085c0a91d5103be56c8ae110aa2b7a069c05707f60ff4049826880f301e410080d300ae0ff41ff863b0c723b7c10d824701dd040e141813c81df165c26f407981de051408180790b6a042c43b805708ca20fc10080d329820fec1f583bf02721b040f1815d03462e5434b8c948347068c3bd8d11035e1154682890b0fa226ac94c8c4a834727742138d110d2e2f020aec15d02ce058c77590cf034640ea0f1c2f705d62f045ca8b830fa207b43748bb882732dc434b8c1081df08041ca814100d2531c07580f3072a015c22c8329238e051408180790b6a042c232820101a60fec1fe80ef027228a460687d705f602246c18a168273015c1fe83fb00d2531c07580f3072a079422c8329238e051408180790b6a042c43b883f0402) (ReplayFast.packedGroup 6 0xc425783dd21861cdc32881e9218e501435286c712de25cc384892109da24fc9f88516843301fc27a862d2182138c994815523da0adc14d897d009611f417290b91ba640e485a87eb06661cdc25886510d8a25bc4b989750e1224842768359121e24fc2a49429045600141f383e90a2e003410c841b0c3a04241c2462da3da0adc4be93cb20f2430439b84e3217242d431690be8d1f1a1c01f93c121891a1e3438fa88d1719440f44687815642da33fc589043519e671c80ab1cc90896112867b0a9119ae25783dc899b16449f9400f801e133492e82288c931cfc15287eb072919162c486070b7518b630b865104c518ae27092be8c4322fc471933a8c13253c27680e48bf302947d445f1900a0a522f4c64b0d8917963d58e9c8bc30adca2745df90560eb22eec59727ed062e0c5907884af05f412b45d78fd6138c36484c1140516d60c485d484a3094400c82110f3a1dda2d9c79d07260d422d7c26724551446301874f100207e435c937f0cb2194c32b92db0b9e14e429884810d5e4ef43f783530b6614542888c650b5e4484306911c8b5f33ac1ec83cd1976321423587db0b5d16ce0fc928908d620a42d7c7bf111916b627688d88b4f4cfc94f45a18f324b8a2cac4e710d5098e3f582628b071494a3f457d81523fb2074d18d0c0a463a072c0e9000603922bcc09f1f7515ce1c982430ed515ae01680d50115159e23e85892609156e0df860f1eed10662cb84188a67014c139421f89d6087a26dc4b109de09d434985450c1a24dc49d8921128a074c24880470d0a01bc090858289ab027c7f244d192de25cc384892112d224fc9c78e8b0ac6145a264c04d0856089a253c467112d128e2c4860509a110bea3c8e6887df41fc88d43b78faa10bc1f783b6894336e46d68d83013e37f224fd15b0cc645ba24ece65015238fa24dc09f1f791266053809d1de1123e794809b2191120e7ea82d3221511d6018847488d3050423442138342084a14fc4e1053d03d63a680f488f70ae4a5a426b8c5a09aa23cc38124ad096602a825888e7213c23943e382c60f8a23bc4f7143d01662828058864f01946c040c7864e031a0f3c58903cd11d615488e4857700b450c42b385760aca239c72110b111c627491e488b318b446044558e56278a229c4e724ed113e25b8782887b1e9c48e443589ce2382219c29d0df510b62189160884f1eac1b983770f520b7438f4425801a0892211c09d20290e3e9c288d50be9077e2d086b4824f041c0ef8126825704241c7856b02561e7a20fc8ef2336182c8ce44198072167c94f89a9090910069df869287ff33041788c4e87b7016c4cf42bf857e44941ed8ac92452294a1fec17724950fee3b0923e87d7163c0b1837e87cb184444c43d389e23e3a1e8c741222d0eb6137922b0e290eae1d583ad184a211c61043ad909a217461d43ab986630dc4248c1e87470a5c24343998ce219cc32288330a0e1c6a1cac4e7089647bc292864b140e16f21c6d27f129a138c30e87e31ca24cca1b6d271297d07961cf81e486d3299c2b8857d18210d8625e867086bf041c20f88a486af046c2f843498b9a481209fc39f021a4d4c09f433f89e6233219cc23b290d0c3e1cc830f08e109be38a826f0e35099632380268277099409d42e78072121215fc2e7057d098e2c781690556281c2dd41e584c60792179d3db040d057e4da91fd26262682020c9b500824bc206ac15f05e60354438432d836a080a186cd311a66215c66042138c66532a0b5c78f2931035619f815f01aa425c07bc09d1f3503560bb833f22360c340b5815f20f242947cd8dcb1b92035c0aa80d5215203dc8518213215a151425985f5124e251c136c7b305ae036c175421388c6201419640f793220ce206ac039214a118c6e58dc90b2e18bc3978fe304d617441058207021e03dc85590ad0a6204dc0e687b30e6a202c06a92f723a201c4109826d0902009c3248a4d0cd21d4219fc15f013e3e4a19cc039097a015498b930907ea04c426b93cc865b18cc10385d7206a14dc7f186cd08822f0c448432b85f214c429b83d500aa12f401c84d309b6166c17b92ed0dea1dda194d1e91332122a18cc46725a90c360bc815f214e027c7cf42ff896617d217dc7b305ad0bce04c82f285ef1eb43d584a285eb0f0c3c342f38162035c74a42eb8f66183c2c142e9a5b62342173c2e71806210460042e79096211461c42bf987a301442b8c3a853f12dc30b87c0852f4f4c5a642958b2e18b446085ce851f123433188a71a7d095615f82548507507c961428186de0d8414b426b8b2e2212130c94d125e4ff42dd425d809607a2071c0c501c5093604183f4849700e460e42479c861e4c4a841a78d5e4dba080d26d1f5503360a194648083033402081a7068a14cc08042398f6633a211ac4b3277108c630792728443301c9778bae80b3016433584a6843713848c98516841f49fc4fa41f589de151430685e8827b043409e41ed8b9217142e6895083d31a9c39184b324c9079621e88f682530ce4916812883c700e43eb92ae83b70e1c46581da83c30e1c47e88f91142076e48a8357024d047608e8a908363146c9eb41af8fd6291a0d1c5252765064e8f6833f265106062a284cf098a1324257860d030225742f386e70dde1a4c9f08490830312bc2a284c50992249c49e86e48273))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc9bd801b14164c1c1a5400d86660ff411288a9115a003449084ed01c250a4073855f22651a1e25991328b5b0ccc1fe84750b5a22b2340c0d51db63dfa112c3330062022c23a88b1115223a44908224853b446c43a8f16816702cc3408fd51f9e13bc9cc8155032e4df4481937909621d1414e8f7f1fee3e5c2c792f30436185c7fa429d8066240c3438fd91f761d1413c829d127218ac7eb4687832e3dea340d3790d02442c84386871206065c9be9107221e163c2588ded09f64e640aa80831bde1d244278297169a4434a3286170f2a0c6442c4749a222235c8864687832e4122340d39902aa065c9be890326f202ac89a908d0156446c8278681095a439c06280ab223600cc041827906660a746f88df32266222c491852d109e0a5c5a6854907a6519433b87950f3a1e3c4518c7d0fce44f2340c0c50156112c8f785250c96439c1e9c031066610cc46180e6863313843f3948d11cd02ce05983191d4d0f0e16085510b32175218cc0b311b202ac78840b3807223642778cd90942123404f80b709ca3ef4258802f07863df446d8feb17ce185c1e99107033202cc7ca858f02ce1a04343874910060c62343c617222e50443a087b313a21a1c10d468183323fb42a2868108ce4044a07829b036a4f0c0454681a22e504431a87b316310f4e30b802f09621394277848d0d5a0aa40be924b116222a445788ab11d224848f0893911ce145c88b872104523fb4283832310563e541d69367104908a62a282290d0212421e1c8d9013e02dc2588fbd09de0f0c7f5817907a6441c3b5939f1f2a163c5f386170a5a0dfc10d89550e8222cc88b8451053640423b5c8d9016e027c7de83c31fd60f4c8838179096213bc7f686070b122f9c296924d04360a6c3a09011222d0f4e04f80b709ca0aa41fe88af23c20f4c7f6939f1f2a0fac5f343d3816e221a1e1c8d9013e02dc25884e5007233642508be70ed61cbc7f683c3222e1d041e987b309b624fc49d889d128a1a8c16b86cd8c9649021e1c6cd0786084a3b5c09f016e3ef437191070cea4a143b5467589ca0ff445589391152248425884ef03a61514349800b092219d423a48e78c3a1d0428b48e585a2290c2fd422983a64d040058525248e08a2059c199026600d404280cb075215d4059932a91c3151463548dba67a0e8246ccfd51e2e027488548d189660e3a466c4d312ce1b6205ccfb101723912465cfd51f9e230605e8e3c884b109407348a5817e0862450cf1907ba3c7244fc89f0146029c733489f9d0602848644899a216028c73a488ba11a44dc46b9132891f12642474887a49a2f9a2adcedd1eb23d3c2c8855a910b00bc0169046910705a476e48778a8a2b8a43ac0d502ca40ca438d00b0f66405206dc0db161d0e8601c81330336488c29c89b50aa20e82435c0cb03064e2a20fc611083d148e0ef852290bf067488d485da10a43fc87d84b327e9216e4f585f490b3228c88b418b8316410214ec8bf11c60a7242bd3972699215642a8e8304f239b242ac27f04fa43c2427c083169a077c2cf82970eee504ca3241e5840e079410544158c6202321d8c80b0eee0dec1d88414909b0a247c8484b82ca3e7a424c345033229e2423c17d220d20de0be8ff702ce1e6a419d01702fa3fd212ac19904aa0d1409989b68f6304cc443447f8d3a11fc3d848318d5a1d2438a48299062266a410cecf0a5a49f2366c7490d99201e98980450916262c9f447f78f66347a3fac19901f91fb62c789d88fbb061c1d981508fb7094498047d78c463aea3e9c6231ed5005e00b945e8fa30b0468b47c9900218cc2378893105a00e43e480708f631ed43d8824e8f9b00e43a58d9b1ee220043e4846f0c66509c03847c990021b3431986570ca61204a3547c58e561d14799427b84f61ed4351479f853609823b1c72f03121d8a3cdd1211efe0c8c7cb46dd900218cc40381f927d61b723cbd41527cd0e8632b865307410bd617a85d48f2352c47ad4787818a0584073478589c613847b347838aea4bda3c0c17722411dee15c942e8ef31674109477385523f423b5cfed26f63fc23b4c79d0a7d10d693f894d0fd610d40bd93388ecf4cdc96845838c96160a368c5e70cbe1b423b1d2110c5e0724a118117087617ea3aec8330e351c7e0bd87eb0b120e52046c1df01191bee0ef846f0e9a0232379c7370e564602377c61f04310a76018817b053a0ccc212829d06664cea376c19d25d51bae49c88e30009177e28385de8dcb185c30390188dc31fac728843483bf141c0ef46df86f20dcc0e792b88da3206c0f546cd8d5a4dba360c8bf02d91ad615587eb02ea165234dd4590c01121e3f5803f0896121c292864b25ea114a34ac191265106be15581ae8d1f141c67a92b68d0f149414b848a8a47141c67791dd09bd020604093de848f13bc23e848b0c961b1c4b787091242226c49f84930b0e145c2a084df0c06148c123433591c6248419a849287cf1d2c1f344d18d4e12c439584e509de1944268862d855a0e1220dc121089d094601c828904a1069e24081a68433086413443e9856243b2128c2b526ca196429886af0dbe1fd412843e785721fdca03422b829a3bac0558ea2843342ec7d486870bf247b4994897d05360554731868f043206949e4822b20f10e1627192fe8457138c02584f5010640e485a90bf018a) (q (ReplayFast.packedGroup 6 0x86a0fac00d26ba02cc9ae80911e2102ce04f8fce801b003405981f5044b22647ea41f5801a02cc46580a5015639ba08fc3bd101103fe0528ea681a302647ea40b3a6d200340598f1717b63f52059c00d0166027c0588e3c81673a9c0528e24801b0034099803501660b94069874b0d5a047c07f8687016603fc0fa800d1faa0f7417280d30e960d0c88d83dd01a208a4274913481a304cc01a840523fe0344a60830b116e089403b4229a26a05f442e924b1152248489985f5226d07d6059800d07ba03fc17280d3286a1d2c7578f4f1ea212cc1a18f530bea4fd44958edd117203420e5c17d02ce3e5a07fc00d026600d405982e501a61d2c35680ff023f1fbc15c877b08f60f9c90a844326ae4d7c31a828d023d03fe0e5809f1fae072c272809f016600341ee84ef006a0b94069874b091a1ab425780ff0a0e33bc0fa8287061629dc00d81df052e48dc36c41f58a0e04cc01a874b091a1ab4237863125aa20ac10587e1282a0eb4418815514ee4f9c245865f0036011c14d8525169a12542c389231156253404585bd005e3f1a07fc1cb013e3f6c25781cb09ca027c059800d07ba13bc099803505ca034c3a586ad0c1a07d411480ff282218d418192f914ee4cac5e6915904110c0e2a281330e9612341468a251a2e335468c87b709021a2468a42299b6236946de82a9045103fe2378545026600d43a580ff06164be453b932b063e011c8ac829b03a6080c49181551156022c0178fba81ff11bc09980350e961ab429183dd006a12343a586ad01fe122c9af86d90a4a0c0c3f08fd90b1216dc4a5892112921b4424840ff851a11bc099803507220b6c84180ff00e107d62578133006a02140c18405019647fc435830b06ce01dc0fa84810b0e233426f41cb816600341ee943503963a9a291d2f9265601dc9ea9159074a1204990887b0db10e462d786530e960c6c0f586d7104e4a441c841f5826600d40c1886b08d2080c98381b5008e07d49ac81d287bb04cc4da8539033646e42b980fc83970034059943509620b94069874b06863c6425881cb1e390d0e09980350e961234356850719de0f74143830b25f229dc995801b0686077c14b88130db10c2e14685732712122a143d4110e961ab42838cef026600d414392f914ee4cac5e683a4850f1d2c356850719de00d4143828d06160b6c181908300e24d7c07fc48101fd0c2e28386ad0e3220a4915830a87bb141c356846f0c624acc415820905a220c40da865f24b6511a1c8c0ff27aa1e344cf882d111d089649284810a92197c40c41cb87ba17d449588b91dae03460998035030647fc4358391051a080c792831c801b02cc17280d3091a1d2c3568039001a0ae43bd847b07ce110c9ab935f05b60b6414685af17e6047c41c871509ae03446f980b305ca034c3a5800d0ef60f9c15c935f08860a3424682d917e61ab42d782db08f600e49ab811f10721c5426b80d10f7608946d482e501a61d2c3bd83e705724d7c221828d091a0b645f986ad0b5e0b6c23d803926ae047c41c871509ae034416884630fde50d404f86750396364a068c2db007203420e5c4af0bea18d449588b9288e06d41038155030e14aa08fc65305b20b6c3a586ad0a0e148c67780210036420c9de91d10396153408f467585b600e4a1a874b0d5a20e438a84d71b36034684193bd25ee0344013452b87ba3b84270885a844b4d7c16c8bf3044a027c7bd422585b600e4a1a874b1da235bc3a09083277a4bdc76480d10f662934013400d81660b94069800d044a3dec1a5852b0e923eec27284ef0e961dcc2b588af1156478449c86751b623e5c88e84b107d63fdc3e491250e821fea33ac74b06661b3c33a937b0c5e281428a8a088d9f0ccc3b98681007250d43a586ad036619d44df8ac70a0e2d3467786cf0b3e122ca3386d88e933eec35691db00721d2c24687730cea36c4890911d249a3fdc0c4859d0f92071419485570f291a5e2ab88768ceb3f5c33a8fda8a5750d47534229896200bc27284ef02fa492c45888a9115e22ac474892123c224e411489d6844b00341a580b305ca034c112852b016612343c78039031216749c883290d5a476c0e28557013e50d43a587950e923c2c78386971e1d1e56890911d224a1a5e2a286968e9300e40c4859d27220ca424686ad23b607142ab809f286a0b940698f19066650d43a587950e921f323cac3330a8a2584635478f813e50d4789809f09621ab48ed8f191e363c74270876b82f6216a295c09f286a3afa293c52b0a4e244234bc7410fed089604f94351dfa027c1a594351e2612c43a59435044a027c199869724aa06cc57587410a2a2b9476b88a10c623c8a34bc3330d2d1d263a087b318f11a5e25894350e9635fc76b88a10f924dec79187411411089604f8ebe801b3f540599435001a3c5c1a5911b0d5a476c4178225208e43fc0bb869721fa493487d46978d5a476c87f8de900720b94069874b091a06242ce87c921f6071419491030a8a0a762ab87b3161d089635691db223612343a5904f02ee0ccc1129133226a493489b4225807206242ce8aeb27220ca457686970d1219f45588ae70b5e2ba2006c0b3286a0a7478b90e7223620bc343904f110a0034274913522360ccc112913286970d4c3ce865728b5089601c82e501a61d2c6f9908d0f920e3c194913d226e) (ReplayFast.packedGroup 6 0x3e6c9e393cb0c6e107c7c18d17024614b41608d7314f908d622582c1105e029c1d1823521a920be4128cd7201612cc7fe482d847e110a414c5510ec21dc432e8d730aae0d9408e87bf046e30cc2bb8a6a8c93303c679823711b9107e31b919b21ae41b439c8649083e048c6b98a8e82bb48ac2d7815c81270a6c152885f0125209680585451ff9205e87c854521f516b60bb85ac90271fbc29547fb813a40323f7c09d0fdb3e0c926900c8aff3d3c01c857f058212123ecc6331a2d1f262a2857f99ae2a1c2bf8d1e8ceb0a9c78b4649a1ae463420f921e8b4b0a841538f048afb19d48c5457ba26e16942bd8e87014a3fb22bdd17f0e6e15ec2be932923ee4de48fd806b02aa417c84d91ed22f244842c7829b0fd60e5425684bd12261f648b945a5a26e02ac8139137017a02ac72591370e7e02ac2d287c912064ca48fb937900d6055489090211f123e842c78649095a12f41f390190dca1f32110c22123dd15ee797856d813e3fb22b0c633042651141678c1f180e15842b68c0e8ac318cc10982cf288a301c60f857b0ac229ac9068c188fb3185c3e6c52d04351f2605b87c381563ad22bec57d2199169689b80bf0b4916662da93bb0b79094e07388c70b7908464029313008a119c10984c70c66166c2cc92db112e4bc410894c12402094a3dec817240a4c423ddc2cb18691e7609988488f2b493482c478f801a44ea3c4d46d0f851e161ea824b05f11dfe9b4877b8ef602d404f8fb88ef73bec0548eb8864b0c9441a87d909bd1a0e05480bb1c9d0f8604e900e879f39bc9bc90868797027c79943698d0630ca03ac36900e90f261e48ad117e20f2c5fd43c987920f841e78c5c87932bcc1e48aea8ee705ec0bb845a8ed3061c0a8474b989e0bb45e543d187a21d2a3aec09d20251d2e394874322dd1d2653f802713261f7a38dc99926c90fb60cc813307d91c6627088e6870f0e1c9304251a6320942200c4af0801095e273825688c347a4230441f8bb2107a2dac4e70fd916863d685a0893316742da438781561262093c387024d1c563a68a2e87cf13bc1f346d989ca1e1223cc78908f10afe20b82be851f1b8c147413b8d7204ea131c4e704c50cfe392833e8daf00349d4439986de0e62368c4e31c650d7e1c3835e83c7014c0f1424b8902092a21bc377086d19d692690668bcb07f403b443786e60b742f241198232075a145c901086e07aa117c28b25ee08ba30ac01701da1da21d1c21921a50036006809107450f1e793884722bd0e8e1d183c70ce910b6216826e88c348c45278018874b13fc500407594d21ef460540598a0a0154255805923a201d219ec28b067a118409b83a4828b051430a8904823f118c08f43c7801a02441e342338a0a0154255803700ea26cc119811d11fd0c3688d860d224105360a6830c8d9f15cc88d46ad8c8a320463083cd198d14862908026829b0bbc0a641cb813e072c4254689a22e02ac05b8eba89571eb425546878a563d3a33cca6b17e230cc60c877f02550f1e006936d0cf108ae88380ab016e3aaa0a6c14d151632920a6c14d07b20f3463f414d98b60f1c62f41018202042e115814d017e042a33cc3a3151109be13782dd0e350c36186911a8c8b4d2463d83c119650c3618691208c2711cc88d430d912e441c89287470c260c322b9c5731ea205ec763457382fa05dc836453b83e20c7a239cbc711063d421d1d35d001908964158631112902be42180af0a7611cc4298ccc81a3028c7c1400d8746034400682248a3b445c3d9917087470e8c068800d1cde127605588c0891f127405f8678874703441d1445da22e187431191708747029405e8fce81a34da4068439189c21912068c0d107223c5a068c39101a2003473a40d18722034207fc0b101fd0e461c8809f0746003471e43a381620e4607f8390873f05ec90743198b1e05a418c4391801a389217bc0b50431040e7a787b31eb104062479261020100362b9800d263e0e8a006c5730a0a01541c8800d0d5a0be425e845d261249ac4d982f70e96016c1cf811302064834841875c8747020c019851d0a0a12f417b83a28a3b1ab4041930f286a015417c84bd0a3a26cc02c85228ae715cc1c8800d0d0e3ff48ad80a721a51a1e0068391043215cc24a80bf1fc919d600683bc8a9b02a42a64573a86a0e4400685731ffa3d0404d90d28ae750d42a9c219092a153605a8eac892b02a410c43918722240c2a6931f092915360069127072250d4006910901563f4a295c09d20150f463a283d0884b0ccc0bb84248a4748342a98907275913560628c62892b0f5417c84bd00aa26cc329850505ee16841cb8142872300341c8845d877a110e25e930924d601648ec43bd877a4b648ad43bd877a3ab40558f26877b02dc26a4391801a0e4402d9127097a141417b89908723003402d874b0d5a0ef4677899107210f9e27884f520050ef628283919e2a02b604f8fd2801b00341c880ad077a0f9c05cc89f01723f9a1f3c00d07224da405643bd891a086405f80bb26d212721c8c3bd1faa00341de8391217a029c88543bd801a123410c80a9017e3f3c1c8d435001a09a20fac2db105a11745f6400d83ea0e4400683ad813a3f52006c00d03ea4d748854391801a0d0e0488f16861702dc181c0ab1d4d07d60fa80ab001a0a5e0488287816e3a9a114c58902f6))) (q (q (ReplayFast.packedGroup 6 0x1ef40f192cf112e10eca60878d03b5085e11084bb0e3e466a108c2bd008a519406687bd04fe446c10881e301a1084696788970876530490081da83c7028c4ff932920161fac0fd81e1824a2a520edcb9317360f045d341ad886e1ddc2828e43104e507c2168892828318cc6d58210827f0a0441e412d80322a22095c85701c504a639c8019052621540c5812901262de403582c68253006442a82930b4a0b245bc40198e72006208ec2c10aa203b4a2d40f38aae0d945124019803203cc0ca80f987aa12f402a82f901f226cc12540f980aa112490681d5275903ce12685a500c70e1c1fa40198072062c2bd8019265247dc9bc8903033a47b488d806301ba449c079946502861ef489985451a421fac89a40f38cb608fc89980e98966151466b8bc509020bf465e81ff03f60e743db40dd81060b042ab9465046e0472031d11b00c603e4a328143240a03cc40b80dd0a8a463407490a30ca2098a06ec65101b903e688d864b2416037407988170a8a46340748263214503ce88d8d210fd643f4836827906662f1419c8c6881bb466c87d906b13fa23ac21940c18072112ca0985a680c70b042a880ed28c900660c5857b00c603e408280c10032516c06e868701e615148ca8f410c660a9c60f85630aca30cca508a6a81e7346c60c86c3054e0a9469092c91eb103760c580f9003203748ca8e071c1203ca06ec57b0316018c07c81050182006434385451a36042406e8d8d1eb203ce10882ca81bb151468d8109059603ac04e8211202900662bd818b00c603e408280c100ba037407981291e8246348c582a7249a306461482910c9e04cc535812b1866530490080188253149420f847d09ee1a1c2a28a311a36306435f86c3054e128c7a840f381e63d048c582a71832303c148855f026629aa079c6870a8a19d460c40dd877a15ec0c5806301f2041406080dd0d0e151468d80f300da52845e286911a3d03ce2bd818b00c603e408280c101ba0b2c34385451a3604240798f1682131eac3d3824081e70efc2a28a871a3628cc14d805d03b21fbc06b8535033221241a281410c2a31a41178381035a115c47c81db1979037614d813f077a01740ec86870a8a05c45438cf3298215c46348d170c6a222443d80dd197a0f6469040c18902196c0f180c102120a6c15382a501e63d646c882112235042624081e30cb619543258129021215140968cf3178a2f0c68f82fd0ade288a084d1951c0e3d04704863325b613ac0af93fb0b9e0424833412d8a8a05c45438cf323d215c43ec4129a342383c7068f4f0c664b6c275815f27f6173c83581098fc224642b540c183c6091433a821700ba076460c8c0f16f20304535813303c20a42060c38b0abe04240968129119e2fc44cb94c1018230ca122c29b048a04fe0998291102604fa148cf410afa4632122c2490536192c02e81d9048a47a43df846d05220efc06e836103c3151489940dd950e33cc6348cbd08f203740f04291a2360a443438545150e33cc6348cbd0ae20f6468b887b1a41091614d824505ce0d867a0918d231649343fa906685cf05c48994245a2360914148cf41231a462c074858913fa4aa412b424582e21a1a0f1c05d00da1e3411f82430ed20a9c7a081711e9d041601c81d9058215442ab877106ea01441b0848b0aa21d842ab83650f7e11240ea81051492279c3428a4c820b155c0828d7308920b042a08217023a218411b86750c922fc4535882902510756122823f0cea27da07cc57b01f207540f142678c66201425342419a3e19dc68e41e38b4a0b246148c190ca2205a0eac0390aae35cc1b2837500a24a2a07cc0630af61204076855101f201b40ea40f981da154407c81e283ab16940ea41e381da15442d2857b03ab0b245bc8c1904f2205a07cc5a500ba1e3407c80d70592303c5358c3318321df409541718a8a2a1c68f857719e503e63c685a500ba531c41640ed8ec25072031c06301da03e4a3f817129421a320b8cb8929821a3207cc06301da01dc32d803901f104fe7a7870d0a8a33ca07ccbc3106103b601c929f282e08fc2d78675180e0da461640638af6018ca3f82c1105e03e404e80ec81f300e4031941701f24764133817081f300e4a0b857b00c651fc160882f013a15fa031c8350ebe18fc03180f91786075207cc06300ed03b67a08f051e9e09e42598bae80c720d431f8643182e192c2d28387275600e40c580ed2542121429280f90262018c8ec813f286e0dbc061824109be14240f588390426158488d8f4f21f641ac0bb83d281f300e407684850a4a4a84a0b88350ee21544325818b0af615fc275888501f2078c1098561223643ec2d6906a83c746843e4919481f31704538852a81db20d401c818b01da04cca09848481db00e4a0b88350ee216941c3818b05ce504c07c80ed0726078c14840f981ae15442d2805d0cf20b3c0cc934301f115fe2bf8f410a8a3d3a41ac0390b4d20c60ae81d4905b0b243b4cc0f14d62fc406e86788e1b3d44763852d1e9d0ebe0e383af0ed1107e27584e71ea10e1e16489f6846b2eec06e8b92831702e439c83870316065617c83d523da49ac416824a83170e1c01f857b2652055411a84ad032a0e8c86a8fb10bea248c469841f21ae139c42d93f50315107e9e381a520f2515c8204195a652055401f80a70e1a3ff44128611032a) (ReplayFast.packedGroup 6 0x314325865907a63c2a094c5a91ede1ae49bf812d0e6604a47a68d891e8606b4400860d096e06063c481a719b504a639985a9096202ac75881810cc6490c494897f113a1bdc37c881b05da1a843d7868902522004446412d8b521ae49bf8d9f1ec23dd40968f4b0c1a1514400874503bb1f443c441b981ee03cc05c800d03723ccc7978f2b1e5a3c9c27089d4837303dc07987c3017203cc00680f70e8a06e41de80ab1d6227542708eb283733d847b48f4b09c2100475c40f79e2e03ce05c86b901e64dfc0dc80b7222e18cc40080930dba07e407b41b981e602e400680b703ba08dc499856d01d206e48af905722ba45942c4829f230608820dcc4e500fa11f40fe89d522e206e482d85890c0e05e449c802d04c222ac9ff41fda2ee418c8be860d0a8a14b42c4822102f2252c4a7821b12422514248867d0b01077607980b70ada02e4006813303fa0ef405c80f3016e003427281dd13aa2f9a0eec09f1fe106a630681dc81e702e407983ad222e37b46fe86331002024c36e80f78f121abc9b78659058903ce03e80b9001a03dc8b7916b22ce45a427485890c0a03cc82c823702f214b49c9915a81e745ac006916f09fa459c09981fd093e456c079847d0a8a490c4918927125e25742f386e70de234744b18c4c81ef0f8405c80f7046e14ac3c787fb03520ef211bc039097a0be41ea80550cae311429f41a98c0a162427484fd00fa11f404e92431f061fb449181790f3d0426453866d2826122a07bc3e1017214ac0d484230ff6003409981fd021203da0fec4bd05f20f549d6936d00aa14d43298cf109524f5c093c3750a4503de099800d00ba03cc39680d725ae18142a28d1701ee059c58681ff197a027417e8db71b662f1414c8126821304cc98480f30e5a101429a853d23a6060c0fe8481021215141de4109961a346c0be810922364e349a541fd813a20ba079c2c126ca03ca093cd171a3a2a1c58681f303fe19945ad8cbd06be232409341dd8a8a12bc0c0847d0b124a6ca1d892312b2124437485e6837345c48bb86070f8106a6006875c828b3f9c0df909681e322e4a2340b98172006488940b9803215ec0fe80f1017205140ee93290352441c01f93c7043202a47f28f951fd212bc1f24145817215ec0fe80f10032051431b81b903bb06540ab41b9843202a47f28fe90a8a1cdc0ee4157891e02ec0528faa817307f407880190af608dc86481a520b200fc9e390970b2206e40ab88d312b202e48b3819508ee456a11bc0f1003207f42bd90c922d2182c27391ed05364ca40aa8fe7017201fc27f81bb032a456c23e863722ce151448d81dd10da256435e86bb0b2903c60fe8019221608dc120803f01e10906481910e846f15ec00c823703f908ee052932923ee3fa40c28f7d07c63e5211bd10b0b1201ac88387eb265205548f6829b046a181c27185bb23c224f439b89d6846b12b4289839481e34aec07841dd9a2e35cc9d88a8f03ba2d7a0fec1fd003208be0598f10844305e41bf42178332082a0fec0192215078e1ea84bd00720fd42d384d70c7e4ab20f0c02d1c590536796860709e2441c0a684bd00aa0e5c79581fd23a9062e2968228829b3aa41de84011e5503a625b84b122b9016604f8feb0b121fac303873708e201648ea84ad09620e5c02a83bc80e73ca42d89169151201cc25e805522ce0e5c3ca40739fce45a42c48f29220e456c02591670c0a12cc0e9938104ad01667f58ea90fd605f4068405191fe016200cc01900a208840398217029901ce1108019114a15ec00c8051044207840c5807307bd03763a287cc80e700e405f80ab23da086403980dd225e1d148118589265205548f680ab09e2084432d823f01d2406a0a6c0b701563ada039c60d0c0e46d2028c01903160784110805112062292028c221003222940c582210af600640f083df114a00fc271873f09e24ca48fb9379057a47b405581e3046e192c32d8249047e08bc49c8517095a112c96980730bca01dc0a181530a7e1efc02980510e9607ec3de83bb0eea053421f837a845f47b414d932902aa0af48fb84e30e7e253493f822f046a3f6429681a3209508de15e932902aa078c271873f09e247bca3284ad0a4a145c49c894d24fe08dc9a08fd8846f405c0d18ff4846b49fc4a6911d034644fa0a9c75b02a508be39f83371fb108860f081950315085e8fd88a4842347bca328525095a086a0fec52d096e08a20f1c60d0c0e44fa0f0c49d0031068e4fe81a30dc1076e1e08ca0835b3d343198f4483170c2c00c416b895e4ee209fc2a1243504b67ba86331ed104a675d86331d6503464eb91830721033602a851f0a3609640134019803244e2049c6330342119c133816b098d006639c818b025a47ec00c8e75031604b406680190126028c7fe827f096a12fc11040cd803239d4094818b025a0af488d8093003215ec06691a7102a1fac13f8be1186a0a0411d91f318f6331c1eb8645165e061490340cda3ee04fc068827f057a446c0498217019a120499491ed03fa092411f823514c9033615e911b008a03343de80a313fe4ca480587eb03fa078209fc21101a2196c32a827f057a446c0498083042e076c3b681e30ede06b409f41e38902196c13f82bd2236020c23681e30f7e507c051849723da402c11f8bb2827f0b7c09f830083b709fc15e911b008a)) (q (ReplayFast.packedGroup 6 0x9842e3848b0c961b144ba896b02b6219a130c13f1a6108be0cb808c83f7446c15280b90072023441f806306524c4c30181fb10221f3c16583aa83f7023439e81fa817302e4117910b01730c2c05c425f896e12c47a141fb93121eea05cc08d01721f8c3fd8f508173023441f8063017207ec33a825f0f161cf40ad8c3328e6103466282f105fa314c5ef828500da305212fc08d107e018c05c81fb0cea527439e803902b630cca39840d198a0bc417e8c5317be0a1411f923d0912503ca6b820683f71cf401c883f02d6065e0ad8d4682d749e49188a4f23d2517205cc08d0e7a20fc40a911b0fca111405c8cc7013a47c44388d4682b720fc081813f813a21c2031c3df00c504ee27185d70982133ca468516823b1874311815a80c7023409f80630e76047409d816b07aa098417c416b9e56188c01c883f02d618bca0d825e82d73cac01c883f0652492209dc063013e04fc7e7411d827e37b401c813b00aa12f408e8d8325450476031813f011a04ec24d84bd00aa1cec156809f1fd6110c1cb8ff1023a475209dc08d00c604fc0b58eff1e5a3c9c09d80dc82d7018c09f849b00c604fc04f8fe500c604fc04f8feb00c6023415680dd89de12c40fd4063827e02348788f29055a037439a8062823b1a9c15d40dd811a1cd409f80dd22ce456c79490f1055a00e4046883f02d60ca43d982671866120416781a107e645ac08e807882d704fc0b5915a81bb023439a813f21e23ca48b49167011a1f8c1568039107e065c32886c512ea25e48f088b31176114484b9059026603720b5c08d22ce20fca4e940a827f023413f828102d604fc39e806282d70a0413f816b2435097e194811d0fed05ae12f828104fe0234055816b095a138c39e8ead1d6213bc31182c512b6145a0b5c73d007212147568eb1095e188c66d862f058205ac75a425f850209fc90d828104fe02341508291097a02ac22d84431d62097c75c8939053d0b1639e82790f6612dc32886a285230a84140827f052212b48de827f01560a84140808d1d5a13bc0fd4291850209fc8de827f01560a04271808d0e7a1874758825f12720ef4034c4ef00d1097e93f825f07190a0605b827f8072023441f83290e7a169489987b3059230ca137c5510f662a4c684855f1a3d099e3d986511a750986221824a84bf160c9a24197907e446c3f282cf032d07ee32881da83e31f8c3f28ff683b71cec3f189b90e31065e40a8c34831b05e43f18451057622bc2678f3e8253331c1788c5481bb066419180cb031a0bbc31a936b101e34ca05ccf4f107e20547a88cc70c3234cc31a9267034e2cba046c129011a445c0558fe0811b076c7e781db017218c40cb932900d606548fb8903006604a42ec808d001a024416f81090e8a0d2c06e8fd90347185c7eb40dd83b234b462783ff18da1e8c12f81fb03e20c845478b5f020e0e0421488de811b076c0cb806b032a240c09480b90e8a132c7ec87450c6247b4994815500d606549bc89030066020c1ef8fd3011a0b7c7ee84e11fae185c25785170e9624e411f894d24fe08440d1858f1f2d0236318868f01ba023421882dd08da07ec184836b2655076e05c8631032e01ac8fb93792652240c094826104ce0034048834b221e076c395911483b70b7c883910d0c2e31b4627809516be07c41da81db1981099e0cb82611206443c05c81970252098427a8631032a47dc9bc826f22ea458c84e9061095e0fac0b1894b04ce1bca137c1290e6e065c130812909ea06548fb937901d2443484381632091099e49082638a924c94a144261815604a2126c4b71ffd09260b4821a832f065c7888197016604a2120c52527dd058e30b852d0b1e058c10d4197861604a688588d90482024401986ed2236065c0068903032a04a207bc10901ed0916252801f0a41090689e88d9120602e489a913900d6446c994815523ee4de448184e70fd6413c12094650c9642342c791330a5a16f44a987090e7227f2120d11b0fd6139c0aa86310a4a050c902908d0b1e16f44a9894b0e12473c393934d036a44ec12089870a0e20ac22f84d904dd09065d882088453224c44b83b929821ab210bc4670c6203ca0fed2e1091507762338631031506e63f5847d0b1e020444d8923129616620d6c3ad1e2d069e30983230d9d06767ab82d3096647120c5c1c9030e081a096c631039248440c48421022e081c43785fa81e704cc10b40dd8ece4b440f884dd011902e60798195025a02e40798903001a037488791152212138488689d52221037605c800d126604b4079890301ba02ac7ec40dd832e00cc481810901224e640ce834b02aa4de406e81a7031602ac7e8418b8e6606b4894912d096e185c0c541ad8e6606b4257852d0372185c10d858f212506e63038228835b43a4199866318e9069e82684e120a2275482940dda73206740aa81a7035a44848c291890b12181c25780dc835b44c48a29153095e185c29687450451069e0cb937920d241dc83a90370cd63e32096c0f32216065405c800d01e64e640ce911b0066240c0cb809102530d2c084913b01ef449c827872d0cc631d419990e681e702e4006878501721ae407b937f01e600340dc8129222e3cbc6c18f2b283618cc40087c50c1a0772094c6b926fe04a47b88d9b0c66200404983a10f1210848908ecd0a4a1abc771816126de) (ReplayFast.packedGroup 6 0x104029911b00c6240c09f8f411b223abc7aa8f4f1d8e12cc15280751ea617d449188e302b63c140cb8edd02c20756062819c80eb18cc2cb891f052a11642e881ef10f20b2c03a419d8bea23544c04197a62618cc01e80850b3a4fec21085310fe6390c97884df0e0e201a031c00d2272446c0af80631faa01043909127033a44cc02981f126f244d43f584e70966065c827852d086a248ca148541226e18c441581d483f7252c318882b038107c67a8841f0e1a3b1c25987eb086a216c4918f53285218c4415854103ab4d3c26c858703822832031d11b02be0104390800d099647dc7a08eaf1e9e3d4420f84b30fd6018c0d384731ea610142c486050bea14949c085b680c7446c3f5804b00fe47dc2598d8b1b1e04cc152800d0dc60104029883f00c63b742c793f503723d4c35286a90d5618c441581c1129616d42de85710ade149c4d6881f153621e454c41c1916a24842a494290cbe150447286d680c747dc099818300c60b2c56a419d82aa4ca42b94197a7ea216c819415f816e0eb20adc651086504fe3198039007a04cc0fb933d136a14e40cd922323fa1ff450d93f901fa4c0c2cd8881084e4bc41039159069904762778e90820b24840e9916a81f313cc7f8405180aa1414255803700a103de03b93dd083903ae2578162811b12dc0b1406390fe524a029c757001a1d52020c041001a1e140319109008203dc97d84ad011a20fc38d809101d600341e88063020a02e45f3845d0cc603e43d98feb1a7e18f433980530207198c01c893f127622744a28e8b0d42192c13a848b00de1494090858481ef03ac0208063001a02340818903221244547e7804b221e08f425880f68207040c1de8105808200e4046883f065203ac00683d100c637b425080b917ce188c3d98d31051e2934317945b0a1217049d14103877a03ac020800d011a20fc1e88063017212c433180f91d523ef47f5863d127224fc49b88ab113a248411e804717ce1ecc9aa86a108a209d453b91d481f312c404f81731e5a03de492893b0c7903ae031910a81730f2c7f8406381d6018c020829701d6018c020800d011a20fc1e8803901ee240c19492c1016e3f7c7588ea50cc61ecc05c40f781d6018c020800d011a20fc1e880391fbe13cc07b91f700d604241a58fd31fb23f5c257862b127e227433187b30d3a31d435082231f7503de05b83bd237a3a9412f8eb10cc618f413c925e81d702ac03140b984f202e2031c0631fa902e669f829917bd018e020800d011a20fc1e88039013a02e43c7806305a6240c1de83290206198c62989631a7d02e604e83430081018e04e80410072018c3768f1680c701043c7809d001a023441f83d10072446c222806323ee0d2c07b4063907e116c1de8f4f02061f9c33186190966219c2a489211361010602080b9008203ac046804100c645b48bd861d22c613bc8ba84af14e64de4035909d0632448a05cc19514e501e630e86232369018e07c808d00f21d1c0208039107e04140318083265201ac0b59123102a047405580b90fce408a094c7b31ebd01e6046874300f104161ef806281f301040754079808201e4075c90314e501e6020808d107e4694031932900d6448c40a87e7088a331c9338d330c32467a031ca73008300e4046883f00c601044819329032a0af48f6816b02aa205414d8079220e1f94885873b08ba351c28e80e9027501e603180411206023441f82bd102a00e40b5932901061cf403c811d017202ac0f840b9811a20fc699863503fe02bc09485ed03820b7a03cc73d22361f9489987b31a8d010603180b9008237b403c82f907aa12f402a930924d6092c14289b30f5a48344c291d080f3023403c873b008202e401c883f00c60ca498980eb034203e43f08fe307860ef45f387b31a3e506c2a2856c81f30684046873b09c600e441f8329077a2f9c2778623095e1ecc3688d311a8e2cb449c893f0c5e171c93f889d0916192c36286a30112136c79740eb8e7620fc88387e5077a2f9c2778623095e1ecc3688d311a8e24fc2e5881112be2cb43ea8867078a32c203cd10b00830c2c04680b900c601043f087e5223606847f1873d01f21f843f2911b03423f8c39e8039107e0ca41e180eb1e9e3d0408180791ea503ae3f087e5223606847f183c3007220fc194873d027e347c04e8825201d0106046873d017200e441f806306524c4c0ad81a1067a010402a930924d60f5417c8131050a090c11f81d50caa14c4125832f086e0ec2020c15f0172056c0468063007220fc19481970ff21cf40208d8d1b223abc7a78f41020634c4259862f0b8e170c6748f532896156c08294688083057c05c815b011a018c01c883f0652065c3fc81a10e7a098431785c70b8603ac250809d090a512c02088711f060414a3480d51659057e05c815b0342023439e8039107e0ca40af8d8d1b223abc7a78f410206183c5268f5307e63ebc0ce415f8c06023403180b9007220fc194815b032e068439e82a701d6128404e815f0d0e21c47c1860f18662cb406a900f0806062a0cbc73d032d056e046873d017200e441f806306524c4c88d822f10221f540ad8055276e49ac1ea82f90f4a0d3c11f85cd0791056e05c8039011a20fc194873d045e0fec88d844503f6056c41f8f4f020634c4662862f0b8e0804137415b888a0a9439e883f0652)))) (q (q (q (ReplayFast.packedGroup 6 0x398a052c063014a38f207fc2af03c10296031809f1c49018e07f8075014a47ec031406184fa0182052c0a51fb10506231874d0281072e15c880d03420bd20c0c8010e9e18cc0c041c185560e120d3c2b908ca3fec0d394e7081d06c6395902a835b1cac3a0902e834f531c9139217062d065e0fb8411076614dc298835106ce4ef48e541578c0620043a7851126de07e4357928c80c303140b0833300c1050e7af860d1ed903e6952860d1eb501d603a8e6f00ea055c03a823b151102ee27a80f880eb01d40a180ba827312c42eb40bb9c7a04e405d800d23da0adc04185a90152086473881970c0618743038e810df639ea0cbc0bb001a04e44be8197015208648fb8e7d0fd600fc047815523da0a6c72c8e6b1ca6163c11a87370165065e8f682b712fa0df49e582190dde10bc0548e411c7638d41998e47024614b402f40bb8272065c739847d12fa4da48f682b71cfa39fc72c8e71017639aa0cbc13909c20df434a82190dde1a0c054936912fa47b49e58e4d1c8238d471d829b0e4a1a9c05984ad090d05be25887c082d313840a6c72b02e612c49f1414380ea050c09c8e7f029a398c0afc0a91c79053601f808f02aa47b415b829b06fa47dc0a6815f09ea142c28684c11c81057e73b8737096e056c72d808d1ca905360068e7c8287138409c803f26d247b4047829b056e05540a1842f0d4e1c940a68e411c721fac30f8487095a04ea0a6c0a91cc5050e04184f30dc616a41be91f71cfa1c940af8503029a39dc31584ad23de112c3cc94130a7e050c2cf86b682bf13cc73d86070fe21384108864b1cfa29144ba870923c224fc2dc414d89c224e44a6814d1caa396c1f58e8c829b24e493f897b1cf904fe01782ad250218b209cce25013e38f208ec0950df902de92c80b6820b415484a84d522a1040e798908e81d345040ad912081773cc40d740b992e201a205bc4f10c0e102a058d41f0692482ca324075814a01d40588ea681671fac0bd82ab027501d603191f706fa02947c98f7b07c63f5a039cfa5001a3e8a031c0bb0bf1017e0b7860908a5017639b813a80b31c9438540538342165c7f1862f0a0e4adc405405188ce2014109863311221ea496d4021804201ac028805306063c42029c05301660142029c0b700a3008403588d8808315c4073403d8c0e19fa010c05d004201743c2804100a601740ca805f220e00f400680632616078c0288f110ba601645394063801a017425e819500be441c01c80410e4245a48b68f29083e1fac2d8817d00c6416401681e121be22c445784cf0e12478436292cd0b79018e985805d80be017488589031e22017c059405d80c6017c020872100ba1d4c8858073265247b40aa86d3023a443488786170422163c1e7407380be018c88583bd01722f9c0598f2d1d520a7c9f0817280c7018c481800d00be0104029813f14e601cc029800d220e138c5f383bd23aa12c403a82af1e2101d6883872100ea03a475484011e5d03a604f81e1143a3fb2039c053001a441c7f3915b22ce45b47949059009612cc2d884eb03c201d408288a880c7003402f910700821c84029806326524de48fb815500e60474074917b22c645d4258909d02c64182074d1ed00e6443c14d80e902b64432039c00d1fce45a48ad916722da416484b807f00961fac27384b309f614b42c788d7037216f48b586a503f5018e02f804100a60034883872114e6018c2268073023a1b64081825f1e563cb476c862b0fd627a430b858f2919040e88385b10206027c5f381cb0962056c7f54103a20e457c1e3915d01d2056a039c04100a6003402f8063105611343188a73220e1c847f3916922b6459c0d38f29083e425c03f804b0fd612cc27d85b10b1e06e435281c112de252c36286cd0b79018e02f8a7300c61b64020805f220e1c8403985b100b101ce0a68f2e80b3027c02c8fec80c745b4039916a80bf018c081805f032a0a1a084c4bd00aa3cec0d882f8820702ac02fc063223600840818785032a3abc151900b097a0154020803d00a6110c1cb80510fda403a010c4bd253e0be412582f90a6214dc19580550072010401e850500a64ab425586330e02199c38292dd0eee008401187f30fbe1d2402f88908207018c0ca810880a312f402a89b30a0a153c20c85f700a103ae19989ec80c703ac03189030615018e020806301d6040c0558721027240041268fff1f02401c27981631f3202dc9bc8eac82730104031875301d602ac39084ef06164ca49bc91ed02aa1b4c7ec91ef28ca068c25685250436163c7c9410381d60104031872123ee02ac05b91bd077a04e412f8eb91d62138430b89d50c563ad449b832312423a8411e938f0b1e011c081855d049208aa075c0eb120606b2084c09d1e2d03ae7ea911b0082018c3a98039013a3c5c9bc91f7012247b4084834b05be1b4c36a946502860eec893913b05a6198c6288c3f079a3102031c15f00c603ac481830281d7018c0208721001a132c055816926f247dc0f781971fe63fd47fb8f9701d63dfa0f7d0052036408c7d180eb1f15065e8f6829b265205547eb8197200209340ad4197a3da0a6c9948155095e056c7ec416980821c8400684cb02be018c055825f1d661b647588eab1d6e18ac30b82a51272056c4a6927f0ee605a43708a75080e3a820adc7eb0c2e04ea031c15f001a) (ReplayFast.packedGroup 6 0x3c7a093c127015905a69c383530a6e516a09cc48d043202a40b781691d49047e03180ad091a13cc09c82890562047c10c80b50e5612c40b7908109c6145c49f897f28020b4491941398272062c2bc803d015a027c7eb848d016a086404f84d10c462eac135902c831704e4056803d091a05bc10c850f1e3227543118f1d04d63c8a0b7c0a90c4a3ac20b4c48d04be0b942798219015242043318d6b1ace3ac427186a70ca201a449f893712fe227449094010dee1a7c13d823d04b61322026c04d044d04e605681390af2044c7524139824e027c7eb809f09a23f72093cea7022713cc0a684e31e3d04267a186231e9903ce9d683f71e76049c084401f897a00e400f80f30386044c1b1866f021103ce02a8f3b094a4d8426b8200815b07ec05681fb01e60864088803c81b306242ce842127f640d44b387f30a6203649788016823f018c144803d0342118c4268a350ea218cc81a826b0ef20bca088c06312063c52081c463034220247f18111244a0d42079c1fb009f02a47e9401f803e4f6412c403d807a453401e804f1fb102062ac93ee809f027c031804f004200f404094351e35020601e804f00c600840408f1b12fa43aa040c1fb007a020489581731246452c88f80aba4fe1a9c0e04081807a02047ec806b013e3c6a040c03d03f608640548219017e02d47f5929502fd00f60408fdf007a07ec04080f300c600849b480aa81e7086424a80bf0efe3fc2055c09f1e4102060fd803d0102018c01080f30156047c9c18103243a04e414f8fd68273138449c89371156248411e800108a2022c41989d5106d047e031938326d213847f98ead1f8205f492588ab127205a2079c08100c600840fd846301563f4c08f813901e60a7c7c240f389c2018c079860302dd04e608f810303f600f404080ab1fa624dc490893f113a24e446980630042118c3958663096208f402380091ef603cca078a77036a09d4a1e84550d42192c28c8635064604e208fc1fb007a02040558fd300c6008406b811f08c6018c27084b102de0a7c31e818b203e0ae4231874f08f6146440181908317180c0c586e4832346ac35881a682733e743d98fa6823f1cac08181fb007a02040558fd300c6008449b8921127222fc4a6802d02f20ae427984e10cc612c411e849100123f5c2a286170a5a058c1108fdb0b7e039c7c985870fc20cc40e483af0fba047a081c03d010202ac031802126d23a9a059c41b040502ae040803d0156027c031802126d20842055c0630102008401e9369027102060fd82190102125405f8fce810300f40318059a86a09a2027c1fb092900f601e9155007a07ec0408219009e02ac8038ff909de0164157817d0e6e12c40ad901c80b307ec10c806300423ae44be80591f9902ae0fd821900c6008404f84f500b23c844be90ee80b3018c0fd913100b24ca49bc91f723da055414d91450e6e12bc0ad904b02b6058c85040599e7a1fac1558737096219443628709127e18ac7b0404f9fbe027c0358f20807b00f40fd8fdd09e61384897814d0c2e450a01ec4f30e4a040c01e81fb01020864031802126f201ac8fb8f7b12fa3eec0608fd7034612b40b180b31f2d00f608181fb0102086401e80ab1d4e013c7fa84b10fd60164157800111e6291a027c72509c2185c034893924fe013c3f582af148d013e35384f30e4a185c2708069127e25fc51389371242227449c894d00fa11f4257833f0b1616342c781a91b5e1e6c331823d280205e42968e310dee002c027804d0b7e10ac361847e81573ab47f9807d0fd60164157817d000e00b452381e71f0225bc80183230d323e6201ec1030e4a1a9c27981fb01020864031802109c200f423e80ab0512213451a82d10ea206bc03e81910cc612c4496929b0b1e4a740ee8f9c835f3ac40c8d4010e3a0a7a055c1fb010208640318021020600f4753819101563f120c8c4d11fad02ae03e847d0e4a1384257861700d20cfc49c88ab24fe15e4270802f055a02ac045403d8e4a13cc0318ead03223f0414482b1146a0fb43a88fff049a3e0404681790a5a3e6401e81dd20050646353862d0e1224fc0b4c29f1ffd040e0fd80810432018c010819108fa086c9bc806b12fa05a430b90e9223a040c0d7416989e605a210dc191013e084627984e1029a06ae30b8f18832307ec040821900c60084270813926524de48fb806b12fa055405dc0bb21c904e604f81fb1e2902ee88c908b209a1fac199858f00620314129852d2251020627081fb03b2187c09c80bf020202a48f6932901763fbc7f88fe505360554353872508fa12c40b785d7127206ac04081911f2904e609c81b181523f7a09cc1390e4a02a40d8413983f608448f6932905360adc0aa80a91fa63f7430f86a702723f42108c1d904d108061b1813c83ff504ca3f41fb8f0a018a0cac4bd23de092c225410b80c6065408540f981f2187c77940f9a58e3bd205bc4af0a8a02da05ec0f90c0e4a92055c5ab148d018e05e8063015638f2013c48b279e009a05bc0b713ad02f605e806283c3003415c9374833f067c7f193150c5e165c0418507256e0a0c0f0845883e3452c006914c83df420c98e41e1810650143598505033e4c543178fe3278a0a0c2a585dc82bf06841f940a581fe3de203ac1890c5e0724a118fe3076e081a031c0a500ea018c73c815f23f6)) (q (ReplayFast.packedGroup 6 0xf948134009824624e449b88bf124205b400480c503a63e8202cc2190c4a02a4031805b000200342838597280a1b7c0f686a528b6192c7ee84e301721b1a026c0a91f750106031800107ba05a402080631206097c0068f431e923c0c79a8ec509c60aac3288737066601347a3860d0d26016449c80e71e99013603189031e063cd4199800d1e920aac02680c70211010603180410159039e93f8ed4818f1d341668bf0815b240c78c404180c60f740b48903000200340208515018e02b439b8eb6818f1cdc76740ad801a018c48180bf015a0ccc02680c70cd6151439b8ee50e8206242ce81c51ee6155c3198c66818f1cdc7b6404d8c5e0b3402640bf8e6e3c32056c737224501361998bef05563c7a020c0631206097c1ee8001001a00e40208eab1d4a3adc74f833309c60aac328804d1d6a136c3758692809b018c4818eab1d4a00040068eb705560f7474f833302d218bc1668bef17e21d3405f404180c60f744818ebf00c6240c789804100c60f740b4890300b60004006804d0a0e165c31792b71dfa0ccc02c8a051f5e077c4a8835d28b50136020806307ba05a44818001001a00e402b833300b20ca402680ad28b6305c1ae80c7093219ac20084e31dc902b602682c1015a171c0638545080231ac2718128818f3db476987e518f901367b9804d1ee102b66338c6f0a8a3d7202cc74d0c6631b202bcf0d1e16013627184008083018c4818001001a180c3118041061a44943a68459123e20ac23782cd07e6505429d40418002003403189030c06188c306804d07ba05a412f805b066601042838597256e015ca2d85cf01da305c3c98811292e1d34504405788b23c8a020c3330c1a188c30180631206000400681431ee2365c6cc865100821d346398ee318ca12049fd404d9e1e3c2c3a6882b08de0b34a0a831e807b0ff445684ed1152248445888e902ee0ccc154802f0b5a1094073867b0c5100060318001007a013402b8195043202a48034057807a00043bd404d807a000424681b1043100f6000803d013e3f7a01ec03d00c6240c0008f20808300c4199873709c612dc0b080c500821524a1486610cca151c2a1804d01ce157c070404d818a058415586510e6e12dc46288bd0e1222748e781c10d8a09ec26786ab0fd249a43ac81488083248c49288bf127601040344001815a12340318081009a00f4031803900020944989865905120ad49ce837906ce0dcc1bb8013274e0d3c037805703c10006031803d015a123402686b926fe000402c80ab85722034397846303422fd420b819701560de41b383730eb6075ca07835081570ae4406846317ea068420b819711b6072c29b81028117531c2d9945a8003018c026943504d21cac01e806307ba013435c937f015a11f424684f3015612c4063811300fa139490e8517127224fc49b88ab12fe248411e938f0cc600040458681010a1d8c2ce850909be1a949f286f70bc61e047c4411387ba0d2ca1a848d00723ac46b68ea51d563a7c0c0866306660ca475d87b3141631bc63b862f0c8e0b0c4708eb4818f02ac02686b926fe00f40ab8fd70c463f8205fc7d71d6102ae01e804d015a02ac2468063286a027c12f83dd06961ae49bf84f30072198c0b9814d1252131477e8f131afe3c6475f897f03020ccc37b83291e4620743d98f1d0c5e31ba055c0ad091a018c026803d286a027c78c8063286a3c4c30186230c1a3c8c78e88010e9e11bc0968228809b013403180ad091a02060108219017e02a47e7404d815a12342798063007a0b9404081a5136a4a8432584ad01560a248dc8219015202d40b790810e56198c6b58d671d62138c3538517127e24dc4bf889d1242500437b8e8b08aa08f421587b504b60132055c03d01024a842568539136a02b40d2806308fa123407680ab026646e41ee933d0336118c95a92c528aa1e3426385090aa20c943018751068e197432084df0676161c05780c7035a407c0b89028818f01fc04f833f1ee502ae2468219016a1cac09c4081815a123401e808123f608640548fd7095e18947ee8725015a00f48fd91ed053625f427984e30a2e24e493f86a7091a086405483851f750206056803d023e02ac39581131076027c25884e509e6020428b8fd1127222ac07f8f7a810312c404f8fd1013e3f5c04f84e509e616a44ea8f7b055e1a9c03e802d01fe05dc45888a9115a437c4bb897f1242263427687c70fd21934513938f018e0202089cea702263c7c246825f0d4e143c24680a90432012c03f8063051213cc3318173238a13e449482d105aa25fc51386f70bb61f2c6bd8f191e3a188c03a88231e463b5c4d6846f0b260c5c14d81e90c9e193448840ab8e56047c05684f3007a02ac272809f0962049c28b8939115602940c5912307fa3e2a052cfbf014a3f2a093c09f09621394093802f0316448c80d8f8b02ee492c19988a9115a2484276823d271e00242b280e083171a9c04f84e509a204fc88e81771f09049e3018063013e12c4272807d0b5200e47df8fcb1ef2368c7e282af01fe05dc353802d0c1a22c445488ad21be25dc7e487091242263427687c70fd219342cb81fd271e031c12040ab823e02b4093850f01563a7c7558eb11d4a3adc018833305561944353838503d225cc0058710815702ac77e4041818a058402080e0815705cc4918f130156) (ReplayFast.packedGroup 6 0x3d9c0348715026619c42d781fe80df00340318eb709ea01dc9ee92f902660ea4390806e80af0104000800d00c64a540278ecb0432118c7a48f5f096e00247b386171d6e13d46ce86d900b600e402b806d00ce01a47b9874108023db4a168203281e061c037cecf011a3b92034cf5f1d6e01a402ec05d017d015e0208001001a018c94a804f1d9608642318f491ebe12dc0048f670c2e3adc27a8d9d0db2016c01c8057003a01940378f730e8210047b6814f1dca058c7678199281e15d40e6932a80df3adc3a693e700ba01a67b6858927ea3ddc77281b5030e4c8a02ec46301ea18c40ac4057808200040068063252a013c765821908c63d240048f671ebe185c6ce86d900b600e4983806f14ee04840988ecf210614b418e931d0e423dcc03492df089d013e02092951d4e013c031931700ae1252027c0630002003403c8041252a013c02bc06300824a54004805b0002003401c805705120ac442680b908c20fb416d82d9067a28fc3ad87651b2a054c6b78d931b42203c29687e30f66343a02bc0630002003403c8041252a3a9c06880c704ea015c020929504be017427a804108c600040068009252a1b6439b8517127e24ec44e89450e6e018c77e8f190ca202a43518ebf0f66085c79140d180824a54753800900824a54000800d0db21cdc78e8f1508023c62063c05700824a5412f8041252a3a9c39b804108c600040068009252a1b6402d84f500ba145c49d894500c635fc78c80a91d7e0664a078a77039a02ce00e8782815314b40468ed7030e07740e480b31e45017602092950355015e020929500123c6a020c04100ae25f413440578082002402b806323da0acc10c805d015200040068fdc80bb018c8f682b30432031c377805d01523f4202ec4e300c647b414d939902aa1fac02e84ad090e133c11a405d8fd6018c8f6829b2732055402e40c7843202a47ec40578002003402080571d963be202bc06300120104000800d0db201e402b405f8a5a0ccc091805e80af08642a6821902fe0c140ba825f01f213bc02b80a91d4a1cdc155815a808300040068063008202ee98b80798a0a4ab433392fc80830104000800d225e0104031807900124de48fb800112fa00349cc8155232e02ec89540799e2a0106004804100c64e640aa91ed053625f49bc91f70106000400680c1095a01e43a6846f082a031c073914320aa3f742968104818f031c077911d0fd61cdc06880e881df1cdc271815b224210047e840c7a27e3f64848866b229101e600680c72246039c8ab807909de0c6484a40e78dc607c2063c0c701ce44743f591470e76187409d40e78e6e056c87180dd2249031e8a7913f017b13bc36889710e7602f43f2911e817b1b1432890ea80830004004800d0db2010412f80c701e202f475b8f5f1eda3dcc3a08400817b02f400686d909de018c39b80e70a2e3c8c0778939008e012c4a683891d563ad41cf8e9e81e3031c03182890002003400486d900b61d34237931d25f210f416c834123a2466402380f11ece448c75b8f5f1eda1dac76740f1817a1b6439b80ef89de145c49b892109263c742a28f1881cf3acc7ad8f650e6e1002063c0630002003400486d909de016c06d80c701ce3d9c8918f5f1ee60c6438c87e71dca24e4191894d1041039e063800d0db213bc39b8517127224fc49b894d12be248478d8f231e321f8c3d9886510363c4c28385b51dae3a9c2d181c90d35031e063879081b70a243a6844d08de18c498e868f03ea0b641a091d10366082a020c001001a002412f80db1e3e02f436c84ef00ae02f40208ea681b7000400682cd001202fc78f84ef1dfa194478d8f130556076c79140c78c2e1f4a05fc74d08de20ac318879680af447478382ab017d010636c87370082015c20082ab224102fe7ad911d1e0e1fac39b80ee80831b64277873700ae145c200865112723d9410791208013018c0049317008102b61448039109a050416d82d906520cf451f4041808200244be855302220106004897d008202b413440b98e9a0fa2056c00912fa018c144805b0002003401c804d109a050451a82db05b20ca4390833d147e36746c98d9b09c610046b64041801225f4134800912fa3c64004897d1d4e00244be825f008101663d982eb01b60b5a020c00912fa00040068f1f0e6e0164271800912fa0102039c63301b10166031800912fa0a24000805b0c5e0054031803906524c4c2cb80010a0e4adc0068f131e46188c3f287b3147234d41fd9496802b18bc3a68263263a247c49582d1036a03c2004c001001a018c0f18009002a018c01c85e11e29005603180390012178400a804f9a720862020c4011e39005603180090072178478c8063001200e42f08ea70012018c00080390bc2003478f80410e6e138c031800100b6100400a404d8342118c2838597130a057c3178fe30a6e14c495a92b7021e202ca4b813723a2267c01190830cd214ca00ac0390bc235fc78e8651130a057c0388481002a3eba020c46300c6000402d80390bc200346bc8ea5017e015c4c2815f04d618bc7d7807106523c3c95a885100da218c92291d08013010410c804f0082086403180a91a72020c9cc81a523da4f2414d8fd7043202a40048001001a1cdc7ee4009843202a40268fd11ef6086431280a90962000400686e300b2002403484e300e6))) (q (q (ReplayFast.packedGroup 6 0x1040f1815702960e8a020c1e30b3a084c231804100ea0ab4328821f12de24840a280dc80eb05640ad807502c500be00880810b52018c01785a900c601bc0b480390b3a1b8c0c493910f0a0ca40bf812d031216749c881c502ee0ccc57687b30ec602a434b8138805f00bc0f180d5207a411481f82a9028503560cb8148805f078c0b48039010a06240bf802f00fe1b8c0838177066648bc4e0816300960514331892315d2229c14c867304e209945738ab1018604ba008c0810b52018c00882e501a61b8c06a80e180de02ae3c280aa81ab078c07080d5207e41140a5c04b09d60ab434540d581aa0526917815681c3078c070810783260ab40a940e183c600bc06a922f0216058c062814509660674491815b117e057c317852526624ad2008c0810b52018c0bf86e300721e140d7812d01ba0ccc154802f0a0201fc23e804b028a198c4918929125622ac45f88d312fe08b492584c3098a044406287870292052c310801101c214a42978107012a06f41d3838b04ee083437f87a1049d064e0a980b9028713ac328825c820b0abca55401f80c6007c02e40f38376041200fc01f018e029c066c97d01cd007e06381c3003e029c0508e6e803f050c0c993c9007e020c0ec86e30382015425e83d505f203349db86f5048a007c28180f2838300fc9d2817f034a07020a1c0a70285070e06381c30397028407441c381d600cc0d293c70bc21b8c0bf81950383020406e812d0222051409180c50d82248a0d9c4b3028a24a444e8e8a828b12cca474001800205120d8c001083d06be0008874835b000442a41ab800222120d4c0010905069e00083ee834700045774197800221a20c8c001135d062e0008dca8303000470a417f8002446a0bec0011ead05d60008f5482e700047154171800238620b7c0011d3505b6000910082c700048c84161800244e20adc0012351056600091b082af000486d4153800241c20a6c00122dd050e0009166828300048d2413f8002469a09dc001234504e600091ac8263000474c412d8002413a094c00120dd049e000906c824b000472b411f800241ca08ec00122d504560008df282270004819411180024232085c001215504260009084820b000485441038002429a07cc001215903c60008e5c81df000485140eb800244ca074c0011ce9039e000910a81bb000489340d9800244da068c0012279031e0008fd4817b000489d40b98002419a05bc00121f102d6000918c8167000470440a980024652052c0011d2d027e0009102811b000473640818002439a03ec001208d01e60008f2880c304940304077851246e203ac4b30096498c493895d125225fc33185010e52207408e85ea80b7066c02d406f800242f2031c06300d3000489a4063800201748fd90bc80bb000478b405b88d2290202bc52d24f5013e199858f009b0314129404785b60e6438a403585ca034c01a8008808318bc9f6400180c60004010810b00c600040404027a80a3ebc35292bd28b5006e28292ad0cce015425e89b30072020c8f7844b0b4203340ef920d293e08ca004c463281e066409981cd016650b2000c041000200340048fdc80171d3423180f5044a01743ff8bc28013018c000800d0176002c004806300b60004020802700823f4c004801b008202d410c800b000212c42778bad0e6e3f5c718846300c61cdc7dd8f7b01ba04cca078fe100ba06d405b8fda80370104005800900c6016c000801b004f0bdc15882890072213402b82db05b205ac19e8da9147d006e00482f70082002c031805b0002006c27783e7009a400200dc0411fa6006c03180410016002402d8001096200e46d48fd900e2068402692a106e221cc7eb8fdb0aae3dec2a280d515ed006e0208fd300c612b40048bad0e6e002c272805b000200e47dd8fd71fb200bc328804d1fb6151434984db12720cd449b400b80c6002c02a84bd0706018c000800d03c5002e00580411fa5002e25887370012027c0058fd71c6e3f440be815a8017002417b8041004e002c7e9873709623f642778063051201dc099801b0011002e01380411fa600240438001001a0b3471b87370962301c3a6800b202e02f4812402780823f4c0208fd909de018c01384ad0012010439b83dd0037006c2728fd11fae3dec7f080ff12821b4200dc06305120024272807d00b6000401c874d08de18cc02b931d1b564be414d82d901b228fc8e887a50412007400d804722b250147d785070d4a091a013c0411fb200240318e61010e000400682cd095a1cdc02d80271fa6002e03183dd009e002a013c0390e9a11bc31980571b560c6c4fb828d00da019ca0a81e52106082438981ed022a009a005c00b1ef5015e3a693e6809f018c1ee8169001239840438001001a0b3427280750d023eec09f86a5280a3f440758f7a801713bc39b800909ca018c000800d0072002c28b8939127e22ac44e80a501fe194488e912522421ecc26d86a2801700b42778e610e6e13944e980ff116222a44558709124224e402786510b5a11d4362800b0fca4eec80f404f9f8a1a4c7e44041813e0026000800900c61414956866700aa12f4006838325f90026000800d00c6010494a804f1ebe12dc0048f670c2e3adc6ce805b00723b2c10c805700e20b6c037941700d23dcc0948cdd188e18d404a81cd16a501a61b792951e92) (ReplayFast.packedGroup 6 0x2401d9435006500ae053802a8067029c01940098136002401dc00d000f029c003403380020532003c0e7000e006600080bc801300040be4007800e00240d280070012034c0e594330066479c9e4939912fa020c15981690076074400c812d024600fc9108045008e519422580ed17e6019402b40478e9a48842e485cd0b8a52840fa889703f222344a8830f08d61c3c09e8bf31031011600c81d10c720ca406886270f662d8201fd43302fe011c52a803f28ca305c07683bb0aa2295c0248045078221f452c403f8e9a17242e681f5240e012201dc97d286605a401991e705664f249cc80830b2e141c0ef9405007e1b7c0f683bb0d664eac194946506ba03b42e7812d024600ec9108065042a015e0869334807705fc01d81b700920db41ab85f315022a0c0688845108229ba024ca5514c60f3452b403b8076042a023c63914be18443138138807703e43f2803a808b298452d855d14b900fe3a685dd0be2247c14a811b039e155402383fa800f001c073401b80360fd201dc7b3152d00ae0508e88800f01a40b081cb0012001c8f682b301ba23ec06c4007800225f499491ed252a0acc00393cb017a186c0bf80dd0fd60554041850700a200ac3a683130c76330c22380d08057141c30d84b3009613ec3f5807f005602040888651036e015c35a86a51246137c2ef82630bde2d9a015c63b1a661cd40684007a52a05fc4be861b025a017c04040018002029c00380e6803f16a427481b102e900660db80f28013026c02e4007800e026c0004007800e0284000c00100dd001e003800901d216a400086e300ba50d401d8195279605fc0d380dd0a0201fc025816102221a9c02b4009801225f402e4009800e03a4004943500b90026000805d252a05fc0378081025a186c02f8160800f007c034400183b2006400380010122002403c40018186002402e802b008a00fc024860503521b8c16f8021035a0a4c5c28021052606b404780a3030a07cc0008b3680270084074400983b200244be80128013001c0ec936900110126051811c805707640318019810e004a003c02b014a0764058808700c601140248007057a05fc05186e300c20b4c098816f0d4e1c9c4b7875312ae1c5c00c40078146001a030c7210e620062003c1d90162021c0318045026205bc0468589000d00ae05280e9016207640438063008a25f48f6837d00d647dc14d817f0056056c0a9800f0215011602280a301850116058804526d2039a022c04901620114035817e808b028c0ec80b1010e018c052816f09ce1c9c3f5896f12ea255c8f085ff103647dc092852d02f6011403e85bd0c06134c2c780f10392018203ec7eb09ce14b40bd80450b7a180c2c3858f0bfa07240784061830a07141cd4049816201ac05880cd02fe030c02480b100fa05b41be91f70976042c030815280fb02c40ec808700c647b41be91f7053600ae3f584e70d4e1c8c364897309da01f4015858f022101f603e80e30211030e05280e88163076400940a583b2004c052897d004102960ec801303b2021c0318021286a00cca44817f0dc61e148fb80b123da0a6c48180c1095a0292058c4e702c102960b086a70e461fac364896f1242523c06e405789ce06e2028c083016101162738056806f00dc0b54041a4f2010200dd31f003500661728018808714dc174403d933247a45f5401380ea004c02e80091e024c5c06e4013891a0b94069805d00121b8c01e8659056a4bec9b284bf0a4a0a249c18147274e3e44009825505c60cc48cc837302421f6c0a28923117e01a4096817901c900f602e8009007a123425f84b905ca034c0228051239213a4025850100fe1a9c2b3804280a34724052872309d6198c24684bf0972012c3719313251e192c32a88a703d206cc67282af0f5e1d44028817e808713a40a2892912fe248c93f8663091a0b9428086e30d4e471439182e100860b5437b858d02fe0ac423192ab197233943a8883f104649bc1aa403d828a248c93f803d00ee0e2400e879d02fe01a40b0804389d21a9c39182af25cd00f62598145124622ac0b084eb238a0b44426817f01fe04b2007c1bf0255001e39682790a0201fc27382a10ca2475c003800e802305e442d400980de01d402e8011010200f4004930b1e01002617280d3013203740a28923115602bc0bf80e908c60514493895d00861404099940f242a06d43018a6d022a002406c40af89d25022008c01100d101e60108079014605ca055c35b0232080a015c6a70056140403f86510e4609f4365800f27a100f6037801100ba0204055809900d206ac096803d046e03a201ec0dd0a5a05e4274850100fe11f402581450966216c01e8923125605fc45588bf08a2087406180c501b2053c08840a581320292055c0810156026437180af0f0a05bc9da9218815f041c0bc922f02c102ae3718141055a194404c821f014a25bc3c28921028a02d2020d231133203f2008c0110082040403ac021151101062d4806301320b94069806f0dc6010407480ab07b9010637180e90a720fc40cd92a1095a26d49db91b902660f74284878d258a4854a2a903508c60c943018751068e503c32e81b50c820cec26f80af0b0e02a47bb8138802300442d48f0100c500be27580fe8023004401085a900c6027485b40118102004401782e501a61b8c07085a900c6)) (q (ReplayFast.packedGroup 6 0x47ec283805101ea001c03484e7010204442c7812d006214b4199804c801314b402740058006001400091fb06fa47dc06c811100d2003c09640078fca1fac09f400581d2000c0418001120600849bc91f700364ca44be80c102aa12b400280d909ce181401d885b01b9001609d80b502060754093400382c2000c04c805c8007000403a8009000e01740748003036200e4000800b002200740bf881500d21fac157800105ca034c00280d10e6a1ecc30c81150222163c0238081006e0d040e68014803b000400e800100d2001401a81990eb61d943d3818b02e2203c0b387e30f662cca00ec2e501a60a6c0c88461022a0a24426833d05b20b6c51f40118002000c00581b1064600440bf82af000b01a40688005025900565b58c391a8e02541838c568023168c28381c92572021401c82e501a6118c0a78187075e007401280cf022e080c038930707b61804193908304e61c1418e400b85ca034c05f800b01b60b32003c00900ba03a4001803900220ca40008003003e05fc28385970c5e4adc17280d3130a00e403884ad000e4cf400a8110803f141c2cb862f256e0b940698985007201c4231815f03424ad47d78531021e04dc03291d100da008c02990830cd209ca00ac12d02ca0abc27580010a0e165c31792b7000e00b4062856b116222a445680dd01a21c2449084ed09f6012c39a87b3004e4fc451c40118a0e165c000862f256e0b940698985007201c425680dd000218bc237874d1056505400a4009800201d405d80e8800b14b40194003800a000c04c8174800b000c000815b02de05d40c080210056058c25985f5124e251c00280090022042c266838f0c06016c0a94011804200ac0b1803902b6063c2ce818902a607142ab8049096615140ac832900b100160018001004200ac0b1815b096617d449588b9009613fc0c081750282007c9fa810b000a00440a9400980020084144802b02c612cc0ad8545126206048dc80ad02a605fc1c78177021601cc2ce818902b200f40e2829c8007002404e80090132000c0008017804239ba003c7b9000d002600180790001000e06c805d0132000c302805d001203a401c8017005e16a431a80010c0a162401f813303061014102804104160b040da84690ad23ddc059403f8002181427382e501a604b4016852d02f249349b8829b055e253c0bf84ed030e0fe457f8191022a01c42408ef6802f005c302802f822200bc06e40178002005c92680390e9a18142c485a9025a04cc0c19323036a010c01f88f5016500fe099818326461d3423781c7019604cc17280d3261a4cac18f803f0599010e09981832646071c23782e501a60d043d8843c802f1d34237829b055a46ac0404009805603a2001c00300d10016000813305ca034c0c184690416080c31a81b5261a010c04b400380ba026400180e90056005c06c8009000200e402292a10a720f740cd81331306001407d80fd08c64b140338373004a02aa022c11f0c1e00ea002c00105ca034c95089b50a720f740cd8133130604d403b8469095a192c06480fd04ea267c2d7908304060cc4220843903d60644390831108261f84362896f12e624841ac85f5000a02da01dc0b9022600be25984cc801300e41948001010a07dc2ce81890252047c05c81c50e6a12cc3d985450aae17d468f8b0f1246249c381808924fe251c6918c1b00120c4c2928cbf28b621142f44017800200ac27582e501a6005c06c802f02fe015405680450c1e027c01d80f880ab062c46880b2808b13ac00082e501a600bc0bf80ad008a15141d2810909660ab402a90430ad5011627580b701de00ee15686da805f13ac157802f0db622a4077892105fd005e000802b0b3a06240e2855700760364000818907f24fec21080390652005c059823102e1005e29b80010b3a06240e280d700720b94069807107b612b4240805f0312167417280d3015a259c00e8017275e466201dc0d9000200ac2ce8189038a155c01c83290076015c05981710a8a12cc2fa87b3124e2c3c4a3804480af167404287030002062406b803906520b94069805700be12b494f848501ee305ca28808b062a4c3418882030322048415f405f805a03742fa8923124e22ac4a3819129560344022c54504d900ee000802b0b3a06240e2855700720ca401d80b300f605c201dc00103121674015803905ca034c02b803b095a4a7c07b807102ba4c341458150807700042ce8189038a00e419482e501a601142fa8923125622ac45c802f02fe118c43983db063a0b4416c803b288d011605b80a9055a1cd43d980451866099c5968481182e1754684835d01be102463c405780020b940698289015a03dc0bf84ad005e22a449085f501b9000e02b80e9000218cc3a6846f0056290404980b9025205fc25985f50092248c08981af1156234c4c080030209015e07480010c661d342378dab09d60b9406980390056024c0fa817f00e20abc01784ad1152248402480d900ab1b6c2fa80ee809318cc3a6846f1b560b940698189040e40d4087930d026e07ba021c2d12639001e04293fb000e1acc0214047815e478c12b40458e6a08e201fc199284900ee8e8832c80671cd40c6402b8a0a015425e9317261212941ea80ed237d002625982fa800300040374007810a167426f4001800e002401d800100664da40154033800e) (ReplayFast.packedGroup 2 0x31c0758019001a058400380a3000600048fb80030002001400580d3033e01a4005817f0fd6139c0078007000600041be81a3025a020408880290011002e0058002801f001c05180cd0005001e003800105ca004a005c06b0001001e0018001002e01ac1be8005265205544be91f702fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29311 : (runProg 6 (evenMask 217) (s29311,get4 s29311 0) p29311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h85 h98 h102 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,(R Z7139 u71 71),(R u1 Z3 1)⟩,⟨Z822,Z4406,Z822,Z822⟩,⟨Z1540,Z5461,Z1540,Z1540⟩,⟨Z2434,Z6472,Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3305,Z7301,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1010,Z5027,Z1010,Z1010⟩,⟨(R u98 Z1752 98),Z5659,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2654 52),(R (R Z6817 u21 21) u85 85),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z510,Z3572,(R Z7543 u104 104),Z510⟩,⟨(R u8 Z1221 8),Z5159,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1974 37),Z5805,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2833,Z6948,Z2833,Z2833⟩⟩,⟨⟨Z697,Z3830,Z7685,Z697⟩,⟨(R u27 Z1397 27),Z5329,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2244,Z6054,Z2244,Z2244⟩,⟨(R u57 Z2952 57),(R Z7044 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3233,(R Z7158 u71 71),(R u65 Z28 65)⟩,⟨Z896,Z4550,Z896,Z896⟩,⟨(R u27 Z1560 27),Z5491,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,Z6715,Z2451,Z2451⟩⟩,⟨⟨(R u8 Z358 8),Z3337,Z7351,(R u8 Z358 8)⟩,⟨Z1108,Z5065,Z1108,Z1108⟩,⟨Z1811,Z5689,Z1811,Z1811⟩,⟨(R u52 Z2672 52),(R Z6885 u71 71),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z565,Z3642,(R (R Z7583 u21 21) u85 85),Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5179,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z5833,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2859,(R (R Z6969 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨Z713,Z3875,(R (R Z7802 u104 104) u108 108),Z713⟩,⟨(R u91 Z1429 91),Z5362,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z6100,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7063 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3265,(R Z7194 u104 104),(R u65 Z69 65)⟩,⟨Z923,Z4678,Z923,Z923⟩,⟨(R u91 Z1598 91),Z5527,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),(R Z6737 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u8 Z374 8),Z3415,(R (R Z7417 u21 21) u85 85),(R u8 Z374 8)⟩,⟨Z1140,Z5085,Z1140,Z1140⟩,⟨(R u37 Z1873 37),Z5734,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2768,Z6905,Z2768,Z2768⟩⟩,⟨⟨(R Z616 u108 108),Z3696,(R (R (R Z7613 u21 21) u85 85) u108 108),(R Z616 u108 108)⟩,⟨Z1347,Z5206,Z1347,Z1347⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,⟨(R u52 Z2876 52),(R Z7001 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z745,Z4139,Z745,Z745⟩,⟨Z1501,Z5389,Z1501,Z1501⟩,⟨Z2356,(R Z6158 u71 71),Z2356,Z2356⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7086 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z165,Z3283,Z7235,Z165⟩,⟨(R u91 Z964 91),Z4934,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z5604,Z1644,Z1644⟩,⟨(R u52 Z2597 52),Z6774,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z480,Z3465,(R (R Z7489 u21 21) u85 85),Z480⟩,⟨(R (R Z1198 u71 71) u85 85),Z5113,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1907 37),Z5775,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2805 u102 102),Z6926,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z677,Z3757,Z7655,Z677⟩,⟨(R u91 Z1379 91),Z5295,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z6012,Z2228,Z2228⟩,⟨(R u121 Z2933 121),(R Z7020 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4286,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1517,Z5413,Z1517,Z1517⟩,⟨Z2392,(R (R Z6350 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3158,(R (R (R Z7106 u21 21) u71 71) u85 85),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3202,(R Z7144 u71 71),(R u1 Z9 1)⟩,⟨(R Z828 u72 72),Z4454,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1544,Z5470,Z1544,Z1544⟩,⟨Z2438,(R Z6572 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R u8 Z261 8),Z3309,(R (R Z7321 u21 21) u85 85),(R u8 Z261 8)⟩,⟨Z1027,Z5033,Z1027,Z1027⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5670,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2658 52),Z6827,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3589,(R (R Z7569 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1232,Z5164,Z1232,Z1232⟩,⟨(R (R Z2009 u71 71) u104 104),Z5811,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2840,Z6953,Z2840,Z2840⟩⟩,⟨⟨Z701,Z3841,(R Z7716 u108 108),Z701⟩,⟨(R u27 Z1401 27),Z5336,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),Z6068,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),(R Z7048 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3240,(R Z7166 u71 71),(R u1 Z37 1)⟩,⟨Z906,Z4602,Z906,Z906⟩,⟨(R u27 Z1570 27),Z5495,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2458,Z6720,Z2458,Z2458⟩⟩,⟨⟨(R u8 Z362 8),Z3372,(R Z7372 u104 104),(R u8 Z362 8)⟩,⟨Z1112,Z5071,Z1112,Z1112⟩,⟨(R Z1815 u97 97),Z5695,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2706 37),(R Z6889 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z588,Z3649,(R (R (R Z7598 u21 21) u85 85) u108 108),Z588⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5184,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2121,Z5839,Z2121,Z2121⟩,⟨(R u52 Z2864 52),(R Z6974 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z717,Z3881,(R Z7809 u104 104),Z717⟩,⟨(R Z1468 u21 21),Z5370,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2329,(R (R (R Z6120 u21 21) u71 71) u85 85),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7069 u21 21) u71 71) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3270,(R (R Z7215 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z927,Z4694,Z927,Z927⟩,⟨Z1627,Z5555,Z1627,Z1627⟩,⟨(R Z2537 u97 97),(R Z6742 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u65 Z434 65),Z3432,(R Z7426 u104 104),(R u65 Z434 65)⟩,⟨(R Z1144 u85 85),Z5091,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1880 37),Z5749,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2777,(R Z6910 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z640,Z3739,(R (R Z7618 u21 21) u85 85),Z640⟩,⟨Z1353,Z5219,Z1353,Z1353⟩,⟨Z2193,Z5870,Z2193,Z2193⟩,⟨Z2887,Z7006,Z2887,Z2887⟩⟩,⟨⟨Z754,Z4162,Z754,Z754⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨Z2368,(R Z6262 u104 104),Z2368,Z2368⟩,⟨(R u57 Z3112 57),(R Z7090 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z181,Z3291,Z7263,Z181⟩,⟨(R u91 Z973 91),Z4959,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1649,Z5628,Z1649,Z1649⟩,⟨Z2633,Z6790,Z2633,Z2633⟩⟩,⟨⟨Z485,Z3495,(R (R (R Z7494 u21 21) u85 85) u108 108),Z485⟩,⟨(R u8 Z1204 8),Z5122,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1914 37),Z5783,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2811,(R (R Z6933 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z681,Z3767,(R Z7661 u104 104),Z681⟩,⟨(R u91 Z1383 91),Z5307,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2232,(R Z6030 u71 71),Z2232,Z2232⟩,⟨(R u121 Z2937 121),Z7025,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4302,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1526,Z5428,Z1526,Z1526⟩,⟨Z2404,(R Z6372 u104 104),Z2404,Z2404⟩,⟨Z3176,(R (R Z7111 u71 71) u108 108),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3206,(R (R Z7149 u71 71) u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z866 65),Z4490,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1549,Z5478,Z1549,Z1549⟩,⟨Z2442,(R Z6606 u104 104),Z2442,Z2442⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3313,(R (R Z7326 u21 21) u85 85),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1037 u116 116),Z5039,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1786,Z5675,Z1786,Z1786⟩,⟨(R u52 Z2662 52),(R Z6848 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3613,(R (R Z7573 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1240,Z5171,Z1240,Z1240⟩,⟨(R u8 Z2029 8),Z5815,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2850,(R (R Z6959 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z705,Z3861,(R Z7773 u104 104),Z705⟩,⟨(R u91 Z1421 91),Z5341,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R Z6072 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),(R Z7053 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3251,Z7177,(R u1 Z43 1)⟩,⟨Z911,Z4633,Z911,Z911⟩,⟨(R u91 Z1584 91),Z5501,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2471,Z6728,Z2471,Z2471⟩⟩,⟨⟨(R u8 Z366 8),Z3378,(R Z7382 u108 108),(R u8 Z366 8)⟩,⟨Z1132,Z5075,Z1132,Z1132⟩,⟨(R u52 Z1824 52),Z5702,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2734 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z596,Z3665,(R (R Z7603 u21 21) u85 85),Z596⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨(R u98 Z2148 98),Z5847,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2868,Z6979,Z2868,Z2868⟩⟩,⟨⟨Z721,Z3887,(R Z7816 u104 104),Z721⟩,⟨Z1477,Z5379,Z1477,Z1477⟩,⟨Z2343,(R Z6128 u71 71),Z2343,Z2343⟩,⟨(R u52 Z3066 52),(R (R Z7074 u71 71) u104 104),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3274,(R (R (R Z7220 u21 21) u85 85) u108 108),(R u65 Z116 65)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨Z1631,Z5579,Z1631,Z1631⟩,⟨(R u52 Z2554 52),(R Z6747 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3441,Z7438,(R u65 Z447 65)⟩,⟨Z1148,Z5098,Z1148,Z1148⟩,⟨(R u37 Z1888 37),Z5757,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2790,Z6916,Z2790,Z2790⟩⟩,⟨⟨Z668,Z3746,(R (R Z7624 u21 21) u85 85),Z668⟩,⟨Z1357,Z5266,Z1357,Z1357⟩,⟨(R Z2217 u108 108),Z5956,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7010 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z772 u71 71),Z4178,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨(R Z2377 u102 102),Z6296,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3136 121),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3296,(R Z7269 u104 104),(R Z189 u72 72)⟩,⟨(R u91 Z982 91),Z5013,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z5636,Z1653,Z1653⟩,⟨(R Z2644 u116 116),(R (R Z6807 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z498,Z3512,(R Z7504 u104 104),Z498⟩,⟨(R u8 Z1209 8),Z5133,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1960 37),Z5790,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,(R Z6938 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z685,Z3811,(R Z7667 u108 108),Z685⟩,⟨(R u91 Z1388 91),Z5318,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R u121 Z2942 121),Z7030,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z806,Z4334,Z806,Z806⟩,⟨Z1531,Z5439,Z1531,Z1531⟩,⟨Z2415,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2415,Z2415⟩,⟨Z3184,(R Z7116 u71 71),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3210,(R (R Z7153 u71 71) u108 108),(R u65 Z22 65)⟩,⟨Z885,Z4530,Z885,Z885⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨Z2447,(R Z6628 u104 104),Z2447,Z2447⟩⟩,⟨⟨(R u8 Z354 8),Z3317,Z7337,(R u8 Z354 8)⟩,⟨(R Z1041 u116 116),Z5055,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1798,Z5684,Z1798,Z1798⟩,⟨(R u52 Z2666 52),(R Z6858 u104 104),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3617,(R (R Z7579 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R Z1250 u72 72),Z5175,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2067 57),Z5820,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z709,Z3866,Z7789,Z709⟩,⟨(R u91 Z1425 91),Z5358,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),Z6083,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),(R Z7059 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3260,(R (R Z7189 u21 21) u85 85),(R u98 (R u65 Z65 65) 98)⟩,⟨Z918,Z4662,Z918,Z918⟩,⟨(R u91 Z1591 91),Z5506,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6733 u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z370 8),Z3390,(R (R Z7412 u21 21) u85 85),(R u8 Z370 8)⟩,⟨Z1136,Z5081,Z1136,Z1136⟩,⟨(R u52 Z1837 52),Z5712,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2753,(R Z6899 u71 71),Z2753,Z2753⟩⟩,⟨⟨Z612,Z3690,(R (R (R Z7609 u21 21) u85 85) u104 104),Z612⟩,⟨Z1331,Z5196,Z1331,Z1331⟩,⟨(R u98 Z2161 98),Z5854,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u52 Z2872 52),Z6986,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z728,Z4098,(R Z7826 u108 108),Z728⟩,⟨Z1496,Z5385,Z1496,Z1496⟩,⟨Z2351,(R (R Z6140 u71 71) u104 104),Z2351,Z2351⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7080 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3279,(R Z7230 u104 104),(R u65 Z130 65)⟩,⟨Z936,Z4926,Z936,Z936⟩,⟨Z1636,Z5586,Z1636,Z1636⟩,⟨(R u98 Z2586 98),(R (R Z6766 u21 21) u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z471,Z3452,(R Z7463 u104 104),Z471⟩,⟨Z1181,Z5108,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5765,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2800 u102 102),Z6920,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z673,Z3752,(R Z7635 u104 104),Z673⟩,⟨(R u27 Z1372 27),Z5283,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z7015 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z4250,Z777,Z777⟩,⟨Z1513,Z5408,Z1513,Z1513⟩,⟨Z2382,Z6332,Z2382,Z2382⟩,⟨(R u121 Z3143 121),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3301,(R (R Z7294 u21 21) u85 85),(R Z193 u72 72)⟩,⟨(R u52 Z1002 52),Z5022,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1657,Z5647,Z1657,Z1657⟩,⟨(R u52 Z2650 52),(R (R Z6812 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z506,Z3564,(R Z7531 u104 104),Z506⟩,⟨(R u8 Z1215 8),Z5152,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1970 37),Z5796,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2829,Z6943,Z2829,Z2829⟩⟩,⟨⟨Z689,Z3817,Z7673,Z689⟩,⟨(R u91 Z1392 91),Z5323,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,Z6048,Z2240,Z2240⟩,⟨Z2946,(R Z7039 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z813,Z4358,Z813,Z813⟩,⟨Z1535,Z5447,Z1535,Z1535⟩,⟨Z2430,(R (R Z6438 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3194,(R Z7126 u71 71),Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,(R Z7140 u71 71),(R u1 Z5 1)⟩,⟨(R Z824 u72 72),Z4422,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨Z2435,Z6476,Z2435,Z2435⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3306,Z7306,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1016,Z5028,Z1016,Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5663,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2655 52),(R Z6821 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z511,Z3574,(R Z7545 u104 104),Z511⟩,⟨Z1228,Z5160,Z1228,Z1228⟩,⟨(R u101 Z1995 101),Z5807,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,Z6950,Z2834,Z2834⟩⟩,⟨⟨Z698,Z3835,(R Z7697 u104 104),Z698⟩,⟨(R u27 Z1398 27),Z5331,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨(R u57 Z2953 57),(R (R Z7045 u71 71) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3234,(R Z7160 u71 71),(R u65 Z29 65)⟩,⟨Z898,Z4566,Z898,Z898⟩,⟨(R u27 Z1564 27),Z5492,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2452,Z6716,Z2452,Z2452⟩⟩,⟨⟨(R u8 Z359 8),Z3339,(R Z7362 u104 104),(R u8 Z359 8)⟩,⟨Z1109,Z5066,Z1109,Z1109⟩,⟨(R Z1812 u97 97),Z5690,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2673 52),(R Z6886 u71 71),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z578,Z3644,(R (R Z7585 u21 21) u85 85),Z578⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5180,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2112 u97 97),Z5836,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2860 52),(R (R Z6970 u21 21) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z714,Z3876,(R Z7803 u104 104),Z714⟩,⟨(R u91 Z1430 91),Z5367,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),(R Z6115 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7065 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3266,Z7196,(R u98 (R u65 Z70 65) 98)⟩,⟨Z924,Z4682,Z924,Z924⟩,⟨Z1606,Z5529,Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R Z6739 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z406,Z3417,(R (R Z7418 u21 21) u85 85),Z406⟩,⟨Z1141,Z5086,Z1141,Z1141⟩,⟨(R u37 Z1875 37),Z5736,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2771,Z6906,Z2771,Z2771⟩⟩,⟨⟨(R Z617 u108 108),Z3716,(R (R (R Z7615 u21 21) u85 85) u108 108),(R Z617 u108 108)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2172,Z5866,Z2172,Z2172⟩,⟨(R u52 Z2877 52),(R Z7002 u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z749,Z4142,Z749,Z749⟩,⟨Z1502,Z5390,Z1502,Z1502⟩,⟨Z2358,(R Z6202 u104 104),Z2358,Z2358⟩,⟨Z3105,(R (R Z7087 u71 71) u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z175,Z3284,Z7236,Z175⟩,⟨(R u91 Z967 91),Z4935,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z5606,Z1646,Z1646⟩,⟨(R u52 Z2600 52),(R (R Z6780 u21 21) u85 85),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z481,Z3489,(R (R Z7490 u21 21) u85 85),Z481⟩,⟨(R (R Z1200 u71 71) u85 85),Z5119,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1908 37),Z5776,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2806,Z6927,Z2806,Z2806⟩⟩,⟨⟨Z678,Z3758,Z7657,Z678⟩,⟨(R u91 Z1380 91),Z5296,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R u121 Z2934 121),(R Z7021 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4290,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1519,Z5415,Z1519,Z1519⟩,⟨Z2394,Z6356,Z2394,Z2394⟩,⟨Z3172,(R Z7107 u71 71),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3203,(R (R (R Z7145 u71 71) u104 104) u108 108),(R u1 Z10 1)⟩,⟨(R Z829 u72 72),Z4458,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1545,Z5474,Z1545,Z1545⟩,⟨Z2439,(R Z6576 u108 108),Z2439,Z2439⟩⟩,⟨⟨Z272,Z3310,(R (R Z7323 u21 21) u85 85),Z272⟩,⟨Z1029,Z5034,Z1029,Z1029⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5672,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2659 52),(R Z6831 u104 104),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3591,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u27 Z531 27)⟩,⟨Z1234,Z5165,Z1234,Z1234⟩,⟨(R u8 Z2020 8),Z5812,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2841,Z6954,Z2841,Z2841⟩⟩,⟨⟨Z702,Z3854,(R (R Z7769 u104 104) u108 108),Z702⟩,⟨(R u27 Z1402 27),Z5337,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),(R Z6069 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2973 121),(R Z7050 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3245,(R Z7170 u71 71),(R u1 Z38 1)⟩,⟨Z908,Z4610,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5496,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2461,(R Z6723 u104 104),Z2461,Z2461⟩⟩,⟨⟨(R u8 Z363 8),Z3373,(R Z7374 u104 104),(R u8 Z363 8)⟩,⟨Z1113,Z5072,Z1113,Z1113⟩,⟨(R Z1817 u97 97),Z5698,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2708 37),(R Z6890 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z589,Z3651,(R (R Z7599 u21 21) u85 85),Z589⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5185,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2129,Z5841,Z2129,Z2129⟩,⟨(R u52 Z2865 52),(R Z6975 u108 108),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z718,Z3882,(R Z7810 u104 104),Z718⟩,⟨(R Z1469 u21 21),Z5376,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2339,(R Z6122 u71 71),Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7070 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3271,(R (R Z7216 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z929,Z4698,Z929,Z929⟩,⟨Z1628,Z5556,Z1628,Z1628⟩,⟨Z2541,(R Z6743 u71 71),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3433,Z7428,(R u65 Z437 65)⟩,⟨(R Z1145 u85 85),Z5093,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1881 37),Z5750,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2778,Z6911,Z2778,Z2778⟩⟩,⟨⟨Z643,Z3742,(R (R Z7620 u21 21) u85 85),Z643⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨Z2889,Z7007,Z2889,Z2889⟩⟩,⟨⟨Z757,Z4166,Z757,Z757⟩,⟨Z1506,Z5399,Z1506,Z1506⟩,⟨Z2371,(R Z6264 u104 104),Z2371,Z2371⟩,⟨(R u57 Z3117 57),(R Z7092 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z182,Z3292,(R (R Z7265 u104 104) u108 108),Z182⟩,⟨(R u91 Z977 91),Z4962,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1650,Z5629,Z1650,Z1650⟩,⟨Z2639,(R (R Z6793 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z488,Z3496,(R (R Z7495 u21 21) u85 85),Z488⟩,⟨Z1205,Z5123,Z1205,Z1205⟩,⟨(R u37 Z1915 37),Z5784,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2813,Z6934,Z2813,Z2813⟩⟩,⟨⟨Z682,Z3795,(R Z7662 u104 104),Z682⟩,⟨(R u91 Z1384 91),Z5310,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,(R Z6031 u71 71),Z2233,Z2233⟩,⟨(R u121 Z2939 121),Z7026,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4314,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1527,Z5431,Z1527,Z1527⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3178,(R Z7112 u71 71),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3207,(R (R Z7150 u71 71) u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z872 65),Z4502,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1550,Z5479,Z1550,Z1550⟩,⟨Z2443,(R Z6618 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3314,(R (R Z7327 u21 21) u85 85),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1038 u116 116),Z5051,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1787,Z5676,Z1787,Z1787⟩,⟨(R u52 Z2663 52),(R Z6849 u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3614,(R (R Z7575 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1242,Z5172,Z1242,Z1242⟩,⟨(R u8 Z2030 8),Z5816,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2852,(R (R Z6960 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨Z706,Z3862,(R Z7774 u104 104),Z706⟩,⟨(R u91 Z1422 91),Z5348,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2294 37),(R Z6076 u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2977 121),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3257,(R Z7180 u104 104),(R u65 Z62 65)⟩,⟨Z913,Z4634,Z913,Z913⟩,⟨(R u91 Z1585 91),Z5503,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,Z6730,Z2477,Z2477⟩⟩,⟨⟨(R u8 Z367 8),Z3380,Z7383,(R u8 Z367 8)⟩,⟨Z1133,Z5076,Z1133,Z1133⟩,⟨(R u52 Z1826 52),Z5703,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u101 Z2738 101),(R Z6895 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z602,Z3666,(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),Z602⟩,⟨Z1324,Z5190,Z1324,Z1324⟩,⟨Z2150,Z5848,Z2150,Z2150⟩,⟨Z2869,Z6980,Z2869,Z2869⟩⟩,⟨⟨Z722,Z3890,(R Z7818 u108 108),Z722⟩,⟨Z1483,Z5382,Z1483,Z1483⟩,⟨Z2345,(R (R Z6137 u71 71) u104 104),Z2345,Z2345⟩,⟨(R u52 Z3069 52),(R (R Z7075 u71 71) u108 108),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3275,(R (R Z7222 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z933,Z4906,Z933,Z933⟩,⟨Z1632,Z5581,Z1632,Z1632⟩,⟨(R u98 Z2573 98),(R (R Z6751 u21 21) u85 85),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u65 Z450 65),Z3443,(R Z7453 u104 104),(R u65 Z450 65)⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨(R u101 Z1895 101),Z5760,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z6917,Z2792,Z2792⟩⟩,⟨⟨Z669,Z3747,(R (R Z7625 u21 21) u85 85),Z669⟩,⟨Z1358,Z5274,Z1358,Z1358⟩,⟨(R Z2219 u108 108),(R Z5958 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7011 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z774 u71 71),Z4182,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,⟨(R Z2379 u102 102),(R (R Z6297 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3137 121),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3298,(R Z7271 u104 104),(R Z190 u72 72)⟩,⟨Z985,Z5014,Z985,Z985⟩,⟨Z1654,Z5639,Z1654,Z1654⟩,⟨(R Z2645 u116 116),(R (R Z6809 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z499,Z3536,Z7506,Z499⟩,⟨(R u8 Z1211 8),Z5134,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1961 37),Z5792,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,(R Z6939 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z686,Z3813,(R Z7668 u108 108),Z686⟩,⟨(R u91 Z1389 91),Z5320,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨(R u121 Z2943 121),Z7035,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z807,Z4342,Z807,Z807⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨Z2418,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2418,Z2418⟩,⟨Z3187,(R Z7119 u71 71),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R (R Z7155 u71 71) u108 108),(R u65 Z24 65)⟩,⟨Z887,Z4538,Z887,Z887⟩,⟨(R u27 Z1554 27),Z5485,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2448,Z6656,Z2448,Z2448⟩⟩,⟨⟨(R u8 Z355 8),Z3319,Z7338,(R u8 Z355 8)⟩,⟨Z1095,Z5056,Z1095,Z1095⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨(R u52 Z2667 52),(R Z6860 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3618,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),Z5176,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2093 121),Z5824,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,(R (R Z6965 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z710,Z3868,(R (R Z7797 u104 104) u108 108),Z710⟩,⟨(R u91 Z1426 91),Z5359,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z6084,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R (R Z7060 u71 71) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3262,Z7190,(R u65 Z66 65)⟩,⟨Z920,Z4666,Z920,Z920⟩,⟨(R u91 Z1592 91),Z5507,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6734 u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z371 8),Z3395,(R (R Z7414 u21 21) u85 85),(R u8 Z371 8)⟩,⟨Z1137,Z5082,Z1137,Z1137⟩,⟨(R u52 Z1838 52),Z5713,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2754,(R Z6900 u71 71),Z2754,Z2754⟩⟩,⟨⟨(R Z613 u108 108),Z3691,(R (R (R Z7610 u21 21) u85 85) u104 104),(R Z613 u108 108)⟩,⟨Z1332,Z5199,Z1332,Z1332⟩,⟨Z2162,Z5857,Z2162,Z2162⟩,⟨Z2873,Z6989,Z2873,Z2873⟩⟩,⟨⟨Z733,Z4126,(R Z7831 u108 108),Z733⟩,⟨(R Z1498 u85 85),Z5386,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2353,(R (R Z6142 u71 71) u108 108),Z2353,Z2353⟩,⟨(R Z3100 u116 116),(R (R (R Z7082 u21 21) u71 71) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3280,(R Z7231 u108 108),(R Z139 u71 71)⟩,⟨(R u27 Z941 27),Z4928,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5591,Z1640,Z1640⟩,⟨(R u98 Z2587 98),Z6768,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z472,Z3458,(R Z7465 u104 104),Z472⟩,⟨Z1183,Z5109,Z1183,Z1183⟩,⟨(R u101 Z1902 101),Z5770,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2802 u102 102),Z6921,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z674,Z3753,(R Z7652 u104 104),Z674⟩,⟨(R u27 Z1374 27),Z5288,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨(R u121 Z2930 121),(R Z7016 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4254,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨Z2385,Z6338,Z2385,Z2385⟩,⟨(R u121 Z3144 121),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z194,Z3302,Z7295,Z194⟩,⟨(R u52 Z1004 52),Z5023,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1658,Z5648,Z1658,Z1658⟩,⟨(R u52 Z2651 52),(R (R Z6813 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z507,Z3566,(R (R Z7539 u104 104) u108 108),Z507⟩,⟨(R u8 Z1217 8),Z5153,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1971 37),Z5799,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2830,Z6944,Z2830,Z2830⟩⟩,⟨⟨Z690,Z3818,Z7675,Z690⟩,⟨(R u91 Z1393 91),Z5324,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2241,(R (R Z6049 u21 21) u85 85),Z2241,Z2241⟩,⟨(R u57 Z2947 57),(R (R (R Z7040 u21 21) u71 71) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z815,Z4362,Z815,Z815⟩,⟨Z1537,Z5450,Z1537,Z1537⟩,⟨Z2431,(R Z6462 u104 104),Z2431,Z2431⟩,⟨Z3195,(R Z7127 u71 71),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3200,(R Z7142 u71 71),(R u1 Z6 1)⟩,⟨(R Z825 u72 72),Z4442,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,⟨Z2436,Z6512,Z2436,Z2436⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3307,(R Z7312 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1018,Z5029,Z1018,Z1018⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5668,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2656 52),Z6823,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z512,Z3575,Z7554,Z512⟩,⟨Z1229,Z5161,Z1229,Z1229⟩,⟨(R u101 Z1996 101),Z5808,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,(R Z6951 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z699,Z3837,Z7703,Z699⟩,⟨(R u27 Z1399 27),Z5333,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨(R u57 Z2954 57),(R (R Z7046 u71 71) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3236,(R Z7162 u71 71),(R u65 Z31 65)⟩,⟨Z904,Z4594,Z904,Z904⟩,⟨(R u27 Z1565 27),Z5493,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2453,(R (R Z6718 u21 21) u85 85),Z2453,Z2453⟩⟩,⟨⟨(R u8 Z360 8),Z3341,(R (R Z7370 u104 104) u108 108),(R u8 Z360 8)⟩,⟨Z1110,Z5067,Z1110,Z1110⟩,⟨(R Z1813 u97 97),Z5691,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2700,(R Z6887 u71 71),Z2700,Z2700⟩⟩,⟨⟨Z580,Z3645,(R (R Z7587 u21 21) u85 85),Z580⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5181,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z5837,Z2117,Z2117⟩,⟨Z2862,Z6971,Z2862,Z2862⟩⟩,⟨⟨Z715,Z3879,(R Z7805 u104 104),Z715⟩,⟨Z1446,Z5368,Z1446,Z1446⟩,⟨(R u101 Z2320 101),(R Z6116 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7066 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3268,Z7199,(R u98 (R u65 Z71 65) 98)⟩,⟨Z925,Z4686,Z925,Z925⟩,⟨Z1621,Z5540,Z1621,Z1621⟩,⟨(R u121 Z2525 121),(R (R Z6740 u71 71) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3418,(R (R Z7420 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R Z1142 u85 85),Z5087,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1876 37),Z5747,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2775,Z6908,Z2775,Z2775⟩⟩,⟨⟨Z618,Z3727,(R (R (R Z7616 u21 21) u85 85) u108 108),Z618⟩,⟨Z1350,Z5214,Z1350,Z1350⟩,⟨Z2175,Z5868,Z2175,Z2175⟩,⟨(R u52 Z2878 52),Z7003,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z751,Z4150,Z751,Z751⟩,⟨Z1503,Z5393,Z1503,Z1503⟩,⟨Z2362,(R (R Z6244 u21 21) u85 85),Z2362,Z2362⟩,⟨(R u57 Z3106 57),(R (R Z7088 u71 71) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z176,Z3285,Z7242,Z176⟩,⟨(R u91 Z970 91),Z4948,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1647,Z5613,Z1647,Z1647⟩,⟨(R u52 Z2604 52),Z6781,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z482,Z3491,(R (R Z7492 u21 21) u85 85),Z482⟩,⟨Z1201,Z5120,Z1201,Z1201⟩,⟨(R u37 Z1909 37),Z5779,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2807,Z6929,Z2807,Z2807⟩⟩,⟨⟨Z679,Z3762,Z7658,Z679⟩,⟨(R u91 Z1381 91),Z5299,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z6026,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z7022,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4294,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3173,(R Z7109 u71 71),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R (R Z7146 u71 71) u104 104),(R u1 Z15 1)⟩,⟨(R u1 Z840 1),Z4470,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1546,Z5476,Z1546,Z1546⟩,⟨Z2440,(R (R Z6602 u104 104) u108 108),Z2440,Z2440⟩⟩,⟨⟨(R Z294 u72 72),Z3311,(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z294 u72 72)⟩,⟨Z1032,Z5035,Z1032,Z1032⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨(R u52 Z2660 52),(R Z6832 u108 108),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3596,(R (R (R Z7571 u21 21) u85 85) u108 108),(R u91 Z541 91)⟩,⟨Z1236,Z5168,Z1236,Z1236⟩,⟨(R u8 Z2021 8),Z5813,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2847,Z6956,Z2847,Z2847⟩⟩,⟨⟨Z703,Z3859,(R Z7770 u104 104),Z703⟩,⟨(R u27 Z1403 27),Z5338,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2284 37),(R Z6070 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),(R Z7051 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3246,(R Z7171 u71 71),(R u1 Z40 1)⟩,⟨Z909,Z4614,Z909,Z909⟩,⟨(R u27 Z1572 27),Z5499,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,(R Z6724 u108 108),Z2464,Z2464⟩⟩,⟨⟨(R u8 Z364 8),Z3375,(R Z7376 u104 104),(R u8 Z364 8)⟩,⟨Z1114,Z5073,Z1114,Z1114⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R Z6892 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z590,Z3661,(R (R Z7600 u21 21) u85 85),Z590⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5187,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2130,Z5843,Z2130,Z2130⟩,⟨(R u52 Z2866 52),Z6976,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z719,Z3883,(R Z7811 u104 104),Z719⟩,⟨Z1470,Z5377,Z1470,Z1470⟩,⟨Z2341,(R Z6124 u71 71),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7071 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3272,(R (R Z7218 u21 21) u85 85),(R u1 Z103 1)⟩,⟨Z930,Z4710,Z930,Z930⟩,⟨Z1629,Z5562,Z1629,Z1629⟩,⟨(R u52 Z2542 52),(R Z6745 u71 71),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3437,Z7429,(R u65 Z441 65)⟩,⟨(R Z1146 u85 85),Z5095,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1883 37),Z5751,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2779,Z6912,Z2779,Z2779⟩⟩,⟨⟨Z665,Z3743,(R (R Z7621 u21 21) u85 85),Z665⟩,⟨Z1355,Z5221,Z1355,Z1355⟩,⟨Z2209,Z5872,Z2209,Z2209⟩,⟨Z2894,Z7008,Z2894,Z2894⟩⟩,⟨⟨Z760,Z4170,Z760,Z760⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨Z2374,Z6272,Z2374,Z2374⟩,⟨(R u57 Z3118 57),(R Z7093 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z187,Z3293,(R Z7266 u104 104),Z187⟩,⟨(R u91 Z979 91),Z4963,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1651,Z5634,Z1651,Z1651⟩,⟨(R Z2641 u116 116),(R Z6798 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z495,Z3508,(R (R Z7498 u21 21) u85 85),Z495⟩,⟨(R u8 Z1207 8),Z5124,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1958,Z5788,Z1958,Z1958⟩,⟨Z2815,Z6935,Z2815,Z2815⟩⟩,⟨⟨Z683,Z3799,(R Z7664 u104 104),Z683⟩,⟨(R u91 Z1385 91),Z5311,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2234,(R Z6032 u71 71),Z2234,Z2234⟩,⟨(R u121 Z2940 121),Z7028,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4318,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨Z2411,(R (R Z6402 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3180,(R Z7113 u71 71),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3208,(R (R Z7151 u71 71) u104 104),(R u65 Z20 65)⟩,⟨(R Z878 u85 85),Z4506,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z5480,Z1551,Z1551⟩,⟨Z2444,(R Z6620 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u8 Z308 8),Z3315,(R (R Z7329 u21 21) u85 85),(R u8 Z308 8)⟩,⟨(R Z1039 u116 116),Z5052,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1788,Z5677,Z1788,Z1788⟩,⟨(R u52 Z2664 52),(R (R Z6856 u104 104) u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3615,(R (R Z7576 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z1245,Z5173,Z1245,Z1245⟩,⟨(R u8 Z2031 8),Z5817,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2853,(R (R Z6962 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨Z707,Z3863,(R Z7775 u104 104),Z707⟩,⟨(R u91 Z1423 91),Z5354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2299,Z6080,Z2299,Z2299⟩,⟨(R u121 Z2978 121),(R Z7056 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3258,Z7182,(R u65 Z63 65)⟩,⟨Z914,Z4650,Z914,Z914⟩,⟨(R u91 Z1586 91),Z5504,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6731 u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z368 8),Z3382,(R (R Z7398 u21 21) u85 85),(R u8 Z368 8)⟩,⟨Z1134,Z5078,Z1134,Z1134⟩,⟨(R u52 Z1828 52),Z5705,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2740 101),(R Z6896 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z605,Z3668,(R (R (R Z7606 u21 21) u85 85) u104 104),Z605⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨(R u98 Z2152 98),Z5850,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u52 Z2870 52),Z6983,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z724,Z3891,(R Z7820 u108 108),Z724⟩,⟨(R Z1494 u85 85),Z5383,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2348,(R (R Z6138 u71 71) u104 104),Z2348,Z2348⟩,⟨(R u52 Z3072 52),(R Z7076 u71 71),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3276,(R (R Z7224 u21 21) u85 85),(R u65 Z118 65)⟩,⟨Z934,Z4924,Z934,Z934⟩,⟨Z1634,Z5582,Z1634,Z1634⟩,⟨(R u98 Z2577 98),Z6753,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z455,Z3445,(R (R Z7461 u104 104) u108 108),Z455⟩,⟨Z1168,Z5100,Z1168,Z1168⟩,⟨(R u101 Z1896 101),Z5761,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,Z6918,Z2794,Z2794⟩⟩,⟨⟨Z671,Z3749,(R (R Z7630 u21 21) u85 85),Z671⟩,⟨(R u27 Z1363 27),Z5278,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),Z5974,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7013 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z775 u71 71),Z4206,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1511,Z5405,Z1511,Z1511⟩,⟨(R Z2380 u102 102),(R (R Z6298 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z191,Z3299,(R Z7276 u108 108),Z191⟩,⟨Z989,Z5018,Z989,Z989⟩,⟨Z1655,Z5643,Z1655,Z1655⟩,⟨(R u52 Z2648 52),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z501,Z3539,(R Z7514 u104 104),Z501⟩,⟨(R u8 Z1213 8),Z5135,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1962 37),Z5793,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2826,Z6940,Z2826,Z2826⟩⟩,⟨⟨Z687,Z3814,(R Z7670 u108 108),Z687⟩,⟨(R u91 Z1390 91),Z5321,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z6044,Z2238,Z2238⟩,⟨(R u121 Z2944 121),Z7036,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z809,Z4346,Z809,Z809⟩,⟨Z1533,Z5443,Z1533,Z1533⟩,⟨Z2427,(R (R Z6426 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3192,(R (R Z7121 u71 71) u108 108),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3219,(R (R Z7156 u71 71) u108 108),(R u65 Z25 65)⟩,⟨Z888,Z4542,Z888,Z888⟩,⟨(R u27 Z1558 27),Z5487,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,Z6664,Z2449,Z2449⟩⟩,⟨⟨(R u8 Z356 8),Z3326,Z7340,(R u8 Z356 8)⟩,⟨Z1106,Z5057,Z1106,Z1106⟩,⟨Z1800,Z5687,Z1800,Z1800⟩,⟨(R u52 Z2668 52),(R Z6862 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3619,(R (R (R Z7581 u21 21) u85 85) u108 108),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),Z5177,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2096 121),Z5828,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R (R Z6966 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨Z711,Z3873,(R (R Z7798 u104 104) u108 108),Z711⟩,⟨(R u91 Z1427 91),Z5360,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z6092,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R Z7061 u71 71) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,Z7191,(R u65 Z67 65)⟩,⟨Z921,Z4670,Z921,Z921⟩,⟨(R u91 Z1596 91),Z5508,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2511,(R (R (R Z6735 u21 21) u71 71) u85 85),Z2511,Z2511⟩⟩,⟨⟨(R u8 Z372 8),Z3412,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u8 Z372 8)⟩,⟨Z1138,Z5083,Z1138,Z1138⟩,⟨(R u98 Z1848 98),Z5728,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2755,Z6901,Z2755,Z2755⟩⟩,⟨⟨(R Z614 u108 108),Z3692,(R (R (R Z7611 u21 21) u85 85) u104 104),(R Z614 u108 108)⟩,⟨Z1344,Z5201,Z1344,Z1344⟩,⟨(R u98 Z2163 98),Z5860,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2874,Z6990,Z2874,Z2874⟩⟩,⟨⟨Z738,Z4130,Z7836,Z738⟩,⟨(R Z1499 u85 85),Z5387,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2354,(R Z6148 u71 71),Z2354,Z2354⟩,⟨(R Z3101 u108 108),(R Z7083 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z141,Z3281,Z7232,Z141⟩,⟨(R u27 Z945 27),Z4929,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5594,Z1641,Z1641⟩,⟨(R Z2589 u116 116),(R Z6771 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z475,Z3460,(R Z7469 u108 108),Z475⟩,⟨(R (R Z1195 u71 71) u85 85),Z5111,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1903 101),Z5771,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2803 u102 102),(R Z6924 u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z675,Z3754,(R Z7653 u108 108),Z675⟩,⟨(R u27 Z1377 27),Z5292,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2226,(R Z5998 u104 104),Z2226,Z2226⟩,⟨(R u121 Z2931 121),(R Z7017 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4258,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1515,Z5410,Z1515,Z1515⟩,⟨Z2388,Z6340,Z2388,Z2388⟩,⟨(R u121 Z3149 121),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3303,Z7296,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u52 Z1005 52),Z5025,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5650,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2652 52),(R (R Z6815 u21 21) u85 85),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z508,Z3569,(R Z7540 u104 104),Z508⟩,⟨(R u8 Z1218 8),Z5154,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1972 37),Z5800,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2831,(R (R Z6946 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z691,Z3823,Z7676,Z691⟩,⟨(R u27 Z1395 27),Z5325,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2242,(R (R Z6050 u21 21) u85 85),Z2242,Z2242⟩,⟨(R u57 Z2949 57),(R Z7041 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z816,Z4374,Z816,Z816⟩,⟨Z1538,Z5451,Z1538,Z1538⟩,⟨Z2432,(R Z6464 u104 104),Z2432,Z2432⟩,⟨Z3196,(R (R Z7137 u71 71) u104 104),Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3201,(R Z7143 u71 71),(R u1 Z7 1)⟩,⟨(R Z827 u72 72),Z4446,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1543,Z5469,Z1543,Z1543⟩,⟨Z2437,(R Z6570 u104 104),Z2437,Z2437⟩⟩,⟨⟨Z247,Z3308,(R (R Z7320 u21 21) u85 85),Z247⟩,⟨Z1021,Z5032,Z1021,Z1021⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5669,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2657 52),Z6824,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3579,(R (R Z7567 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1231,Z5162,Z1231,Z1231⟩,⟨(R u101 Z1998 101),Z5809,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2838,(R Z6952 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z700,Z3840,(R Z7712 u108 108),Z700⟩,⟨(R u27 Z1400 27),Z5334,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z6066,Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R Z7047 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3239,(R Z7164 u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨Z905,Z4598,Z905,Z905⟩,⟨(R u27 Z1566 27),Z5494,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z6719,Z2454,Z2454⟩⟩,⟨⟨(R u8 Z361 8),Z3352,(R Z7371 u104 104),(R u8 Z361 8)⟩,⟨Z1111,Z5070,Z1111,Z1111⟩,⟨(R Z1814 u97 97),Z5694,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u37 Z2703 37),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z586,Z3647,(R (R (R Z7597 u21 21) u85 85) u104 104),Z586⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5183,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2118,Z5838,Z2118,Z2118⟩,⟨Z2863,Z6973,Z2863,Z2863⟩⟩,⟨⟨Z716,Z3880,(R Z7807 u104 104),Z716⟩,⟨Z1457,Z5369,Z1457,Z1457⟩,⟨(R u101 Z2322 101),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7067 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3269,(R Z7207 u104 104),Z88⟩,⟨Z926,Z4690,Z926,Z926⟩,⟨Z1622,Z5548,Z1622,Z1622⟩,⟨(R u121 Z2529 121),(R (R Z6741 u71 71) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z415 1),Z3420,(R (R Z7421 u21 21) u85 85),(R u1 Z415 1)⟩,⟨(R Z1143 u85 85),Z5089,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1879 37),Z5748,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2776,(R Z6909 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z621,Z3729,(R (R (R Z7617 u21 21) u85 85) u108 108),Z621⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2179,Z5869,Z2179,Z2179⟩,⟨Z2879,Z7004,Z2879,Z2879⟩⟩,⟨⟨Z753,Z4154,Z753,Z753⟩,⟨Z1504,Z5394,Z1504,Z1504⟩,⟨Z2367,Z6252,Z2367,Z2367⟩,⟨(R u57 Z3111 57),(R Z7089 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z177,Z3290,(R Z7257 u104 104),Z177⟩,⟨(R u91 Z971 91),Z4957,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1648,Z5625,Z1648,Z1648⟩,⟨Z2632,(R Z6785 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z484,Z3493,(R (R (R Z7493 u21 21) u85 85) u104 104),Z484⟩,⟨Z1202,Z5121,Z1202,Z1202⟩,⟨(R u37 Z1913 37),Z5780,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2808,Z6932,Z2808,Z2808⟩⟩,⟨⟨Z680,Z3763,(R (R Z7660 u104 104) u108 108),Z680⟩,⟨(R u91 Z1382 91),Z5301,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2231,(R Z6029 u71 71),Z2231,Z2231⟩,⟨(R u121 Z2936 121),Z7024,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4298,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1525,Z5424,Z1525,Z1525⟩,⟨Z2403,(R Z6370 u104 104),Z2403,Z2403⟩,⟨Z3174,(R (R Z7110 u71 71) u104 104),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3205,(R (R Z7147 u71 71) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z859 65),Z4478,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z5477,Z1548,Z1548⟩,⟨Z2441,(R (R Z6604 u104 104) u108 108),Z2441,Z2441⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3312,(R (R (R Z7325 u21 21) u85 85) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1036,Z5038,Z1036,Z1036⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨(R u52 Z2661 52),Z6833,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3602,(R (R Z7572 u21 21) u85 85),(R u91 Z544 91)⟩,⟨Z1238,Z5169,Z1238,Z1238⟩,⟨(R u8 Z2026 8),Z5814,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2849,Z6958,Z2849,Z2849⟩⟩,⟨⟨Z704,Z3860,(R Z7771 u104 104),Z704⟩,⟨(R u27 Z1404 27),Z5339,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R Z6071 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R Z7052 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3247,(R Z7172 u71 71),(R u1 Z41 1)⟩,⟨Z910,Z4626,Z910,Z910⟩,⟨(R u91 Z1580 91),Z5500,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z6725,Z2465,Z2465⟩⟩,⟨⟨(R u8 Z365 8),Z3376,(R Z7377 u108 108),(R u8 Z365 8)⟩,⟨Z1115,Z5074,Z1115,Z1115⟩,⟨Z1823,Z5700,Z1823,Z1823⟩,⟨(R u101 Z2732 101),(R (R Z6893 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z593,Z3663,(R (R Z7602 u21 21) u85 85),Z593⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5188,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨Z2867,Z6977,Z2867,Z2867⟩⟩,⟨⟨Z720,Z3886,(R Z7815 u104 104),Z720⟩,⟨Z1476,Z5378,Z1476,Z1476⟩,⟨Z2342,(R Z6125 u71 71),Z2342,Z2342⟩,⟨Z3052,(R Z7073 u71 71),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3273,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u1 Z104 1)⟩,⟨Z931,Z4726,Z931,Z931⟩,⟨Z1630,Z5568,Z1630,Z1630⟩,⟨(R u52 Z2552 52),(R Z6746 u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3439,Z7431,(R u65 Z443 65)⟩,⟨Z1147,Z5097,Z1147,Z1147⟩,⟨(R u37 Z1885 37),Z5752,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2786,Z6914,Z2786,Z2786⟩⟩,⟨⟨Z666,Z3745,(R (R Z7622 u21 21) u85 85),Z666⟩,⟨Z1356,Z5255,Z1356,Z1356⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨Z2900,(R (R Z7009 u104 104) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R Z771 u71 71),Z4174,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨(R Z2376 u102 102),Z6294,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3132 121),(R (R (R Z7095 u21 21) u71 71) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3294,(R Z7267 u104 104),(R Z188 u72 72)⟩,⟨(R u91 Z980 91),Z5009,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1652,Z5635,Z1652,Z1652⟩,⟨(R Z2642 u116 116),(R (R Z6806 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z497,Z3510,(R (R Z7499 u21 21) u85 85),Z497⟩,⟨Z1208,Z5128,Z1208,Z1208⟩,⟨(R u37 Z1959 37),Z5789,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2817,Z6937,Z2817,Z2817⟩⟩,⟨⟨Z684,Z3810,(R Z7665 u104 104),Z684⟩,⟨(R u91 Z1387 91),Z5315,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨(R u121 Z2941 121),Z7029,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z804,Z4322,Z804,Z804⟩,⟨Z1530,Z5436,Z1530,Z1530⟩,⟨Z2412,(R (R Z6404 u21 21) u85 85),Z2412,Z2412⟩,⟨Z3181,(R Z7115 u71 71),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,(R (R Z7152 u71 71) u108 108),(R u65 Z21 65)⟩,⟨Z883,Z4526,Z883,Z883⟩,⟨Z1552,Z5481,Z1552,Z1552⟩,⟨Z2446,(R Z6626 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z326,Z3316,(R Z7335 u104 104),Z326⟩,⟨(R Z1040 u116 116),Z5054,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1796,Z5678,Z1796,Z1796⟩,⟨(R u52 Z2665 52),(R Z6857 u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3616,(R (R Z7577 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R Z1248 u72 72),Z5174,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2032,Z5819,Z2032,Z2032⟩,⟨Z2854,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z708,Z3864,Z7784,Z708⟩,⟨(R u91 Z1424 91),Z5356,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),Z6081,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),(R Z7057 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3259,Z7186,(R u65 Z64 65)⟩,⟨Z916,Z4658,Z916,Z916⟩,⟨(R u91 Z1590 91),Z5505,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6732 u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z369 8),Z3385,(R (R Z7411 u21 21) u85 85),(R u8 Z369 8)⟩,⟨Z1135,Z5079,Z1135,Z1135⟩,⟨(R u52 Z1835 52),Z5706,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2748 u85 85),(R Z6898 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z608,Z3689,(R (R (R Z7607 u21 21) u85 85) u104 104),Z608⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨(R u98 Z2160 98),Z5853,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u52 Z2871 52),(R Z6985 u108 108),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z726,Z3951,(R Z7822 u108 108),Z726⟩,⟨(R Z1495 u85 85),Z5384,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2350,(R (R Z6139 u71 71) u104 104),Z2350,Z2350⟩,⟨Z3075,(R Z7077 u71 71),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3277,Z7229,(R u65 Z129 65)⟩,⟨Z935,Z4925,Z935,Z935⟩,⟨Z1635,Z5584,Z1635,Z1635⟩,⟨(R u98 Z2584 98),(R Z6756 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z459,Z3449,(R Z7462 u104 104),Z459⟩,⟨(R Z1169 u21 21),Z5101,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1897 101),Z5764,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,(R (R Z6919 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z672,Z3750,(R (R Z7631 u21 21) u85 85),Z672⟩,⟨(R u27 Z1365 27),Z5282,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),(R (R Z5978 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7014 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z776 u71 71),Z4230,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1512,Z5406,Z1512,Z1512⟩,⟨(R Z2381 u102 102),(R Z6318 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3142 121),(R (R (R (R Z7100 u21 21) u71 71) u85 85) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3300,Z7285,(R Z192 u72 72)⟩,⟨(R u52 Z993 52),Z5021,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1656,Z5644,Z1656,Z1656⟩,⟨(R u52 Z2649 52),(R (R (R Z6811 u21 21) u85 85) u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z504,Z3563,Z7516,Z504⟩,⟨Z1214,Z5149,Z1214,Z1214⟩,⟨(R u37 Z1969 37),Z5795,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2827,Z6941,Z2827,Z2827⟩⟩,⟨⟨Z688,Z3816,(R Z7671 u108 108),Z688⟩,⟨(R u91 Z1391 91),Z5322,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u121 Z2945 121),(R Z7037 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z810,Z4354,Z810,Z810⟩,⟨Z1534,Z5445,Z1534,Z1534⟩,⟨Z2429,(R (R Z6432 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3193,(R Z7122 u71 71),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3232,(R (R Z7157 u71 71) u108 108),(R u65 Z26 65)⟩,⟨Z894,Z4546,Z894,Z894⟩,⟨(R u27 Z1559 27),Z5490,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2450,(R Z6713 u71 71),Z2450,Z2450⟩⟩,⟨⟨(R u8 Z357 8),Z3327,Z7347,(R u8 Z357 8)⟩,⟨Z1107,Z5058,Z1107,Z1107⟩,⟨Z1801,Z5688,Z1801,Z1801⟩,⟨(R u52 Z2670 52),(R Z6884 u71 71),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z560,Z3620,(R (R Z7582 u21 21) u85 85),Z560⟩,⟨(R Z1253 u72 72),Z5178,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2100 121),Z5832,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R (R Z6968 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z712,Z3874,(R (R Z7800 u104 104) u108 108),Z712⟩,⟨(R u91 Z1428 91),Z5361,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z6096,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7062 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3264,Z7193,(R u98 (R u65 Z68 65) 98)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5516,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R Z6736 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z373 8),Z3413,(R (R (R Z7416 u21 21) u85 85) u108 108),(R u8 Z373 8)⟩,⟨Z1139,Z5084,Z1139,Z1139⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5729,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2760,(R (R Z6904 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨(R Z615 u108 108),Z3694,(R (R (R Z7612 u21 21) u85 85) u108 108),(R Z615 u108 108)⟩,⟨Z1345,Z5205,Z1345,Z1345⟩,⟨(R Z2166 u108 108),Z5863,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2875,Z6991,Z2875,Z2875⟩⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,⟨Z1500,Z5388,Z1500,Z1500⟩,⟨Z2355,(R Z6152 u71 71),Z2355,Z2355⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7084 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3282,Z7233,(R u8 Z158 8)⟩,⟨(R u27 Z954 27),Z4930,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z5601,Z1642,Z1642⟩,⟨Z2594,Z6773,Z2594,Z2594⟩⟩,⟨⟨Z478,Z3463,Z7474,Z478⟩,⟨(R (R Z1197 u71 71) u85 85),Z5112,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5774,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2804 u102 102),(R Z6925 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z676,Z3756,Z7654,Z676⟩,⟨(R u91 Z1378 91),Z5294,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2227,(R Z6002 u108 108),Z2227,Z2227⟩,⟨(R u121 Z2932 121),(R Z7019 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4278,Z783,Z783⟩,⟨Z1516,Z5412,Z1516,Z1516⟩,⟨Z2389,Z6346,Z2389,Z2389⟩,⟨Z3155,(R (R (R Z7105 u21 21) u71 71) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3304,(R Z7299 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u52 Z1008 52),Z5026,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5656,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2653 52),(R (R Z6816 u21 21) u85 85),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z509,Z3570,(R Z7541 u104 104),Z509⟩,⟨(R u8 Z1220 8),Z5158,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1973 37),Z5803,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2832,Z6947,Z2832,Z2832⟩⟩,⟨⟨Z695,Z3824,Z7679,Z695⟩,⟨(R u27 Z1396 27),Z5328,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2243,(R (R Z6052 u21 21) u85 85),Z2243,Z2243⟩,⟨(R u57 Z2950 57),(R Z7042 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z819,Z4398,Z819,Z819⟩,⟨Z1539,Z5452,Z1539,Z1539⟩,⟨Z2433,(R Z6468 u108 108),Z2433,Z2433⟩,⟨Z3197,(R (R Z7138 u71 71) u108 108),Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29311 ok29311)
