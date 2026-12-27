import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s15653 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 7231862355198526914592) (lf 548871) (lf 548871)) (lf 2023575) (lf 134705812644037) (lf 3293515)) (node (node (lf 5436219425) (lf 8560181070686570725444) (lf 5436219425) (lf 5436219425)) (lf 55531042054213) (lf 110621361578709332567834702) (lf 6641584557038233780252)) (node (lf 52229017165851) (lf 6375989319) (lf 16443416757) (lf 98416626106394)) (node (lf 128104984289445) (lf 68725987057755) (lf 70926621089857) (lf 7231916388498450808846))) (node (node (node (lf 1089541) (lf 990879885126402080) (lf 1089541) (lf 1089541)) (lf 1414197357163462682) (lf 131407143526599) (lf 3342687)) (node (node (lf 7822230220957683957892) (lf 1062970465587003472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8486466157489704943750) (lf 62129856946225) (lf 1026913080728453160)) (node (lf 8191075032088930599054) (lf 14430134419) (lf 16712016057) (lf 107760126132292)) (node (lf 11879702695) (lf 123710025195679) (lf 3326211) (lf 990869989521752078))) (node (node (node (lf 13355835527) (lf 891802891542118436) (lf 13355835527) (lf 13355835527)) (lf 8523341883) (lf 136904835670185) (lf 3359091)) (node (lf 85232590831888008332066826) (lf 876621) (lf 141303419363561) (lf 9150449844055423057960)) (node (lf 1008894837821505688) (lf 14430134471) (lf 17249050875) (lf 5903624714399380570126)) (node (lf 1450033) (lf 53332555735073) (lf 3277083) (lf 738671708118220820))) (node (node (node (lf 1171471) (lf 8191246178216592326704) (lf 1171471) (lf 1171471)) (lf 141300197744801) (lf 1941613) (lf 810740295393411083)) (node (lf 10805813403) (lf 6241787981) (lf 2056439) (lf 8855446071655795523656)) (node (lf 810740302977712260) (lf 1117015867118911640) (lf 141304358756543) (lf 9445426598155821203470)) (node (lf 12416622741) (lf 15504007331) (lf 3408193) (lf 7231916395095520575514)))) (node (node (node (node (lf 548899) (lf 7305703374689027883040) (lf 548899) (lf 548899)) (lf 3825639449) (lf 134705543946405) (lf 3244369)) (node (node (lf 10403094675) (lf 1062957271447371844) (lf 10403094675) (lf 10403094675)) (lf 97926681115943859833552900) (lf 132507192058031) (lf 9371702679952213475356)) (node (lf 88521357615255) (lf 6375989263) (lf 2040055) (lf 98417028759584)) (node (lf 8560118009301034123428) (lf 105180088500219139439820828) (lf 141304224751857) (lf 8191147080333092323342))) (node (node (node (lf 4630683653) (lf 1071944679627030560) (lf 4630683653) (lf 4630683653)) (lf 16845856923) (lf 1908841) (lf 3506535)) (node (node (lf 14429642899) (lf 1062971565098647632) (lf 14429642899) (lf 14429642899)) (lf 4899528773) (lf 70926084202545) (lf 6862999535715749363752)) (node (lf 8191210140077751713934) (lf 14832804051) (lf 8523833403) (lf 135802974240838)) (node (lf 131403519221927) (lf 8265145767599913156766) (lf 3162383) (lf 1071934784022380558))) (node (node (node (lf 598041) (lf 1062939679261327396) (lf 598041) (lf 598041)) (lf 12819325087) (lf 9150666052578913616040) (lf 3424633)) (node (lf 102815008776339) (lf 99740291233317385855844362) (lf 132507057856689) (lf 8855446054063609479208)) (node (lf 1008911880453062808) (lf 122609976533143) (lf 17249050861) (lf 666610815545278478)) (node (lf 131953275027624) (lf 15101321437) (lf 3227941) (lf 8707655917696434176020))) (node (node (node (lf 113261375774854) (lf 1062946276331094064) (lf 113261375774854) (lf 113261375774854)) (lf 17248559265) (lf 68727060930661) (lf 864783491727163403)) (node (lf 1286299) (lf 7315628109) (lf 2056371) (lf 9372026976508780085344)) (node (lf 1026919682161262724) (lf 6376087579) (lf 9445881521099733975230) (lf 7305631307199385174030)) (node (lf 516153) (lf 59930430971973) (lf 3195205) (lf 8707655920994969059354)))) (node (node (node (node (lf 1335429) (lf 8560081971703559094304) (lf 1335429) (lf 1335429)) (lf 12416622761) (lf 9003074083391570215076) (lf 3244381)) (node (node (lf 1220629) (lf 999907975236288582) (lf 1220629) (lf 1220629)) (lf 8412670172895966150788) (lf 8855513644349823500462) (lf 9150593952646429409308)) (node (lf 88521357582479) (lf 13893165199) (lf 2039929) (lf 135800692539428)) (node (lf 1044936280432255140) (lf 8265136760400524181660) (lf 141303419248833) (lf 9445525677347623534606))) (node (node (node (lf 1613957) (lf 8781650066171335786528) (lf 1613957) (lf 1613957)) (lf 138551351525556) (lf 132506789404901) (lf 3244397)) (node (node (lf 10330428900450345598996) (lf 1071984262045827152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 5436416069) (lf 70926084186193) (lf 9297969753449839362088)) (node (lf 53328528793629) (lf 16443482325) (lf 17114816747) (lf 135804584968272)) (node (lf 11745419407) (lf 1843297) (lf 3178773) (lf 8707863079980758712334))) (node (node (node (lf 122891) (lf 882802289357127728) (lf 122891) (lf 122891)) (lf 17114325151) (lf 15906726115) (lf 3219847)) (node (lf 981886983818403986) (lf 1925325) (lf 1085498367919587504) (lf 9372062974519473537064)) (node (lf 11208532131) (lf 16711868569) (lf 16980484317) (lf 5903651735997144842254)) (node (lf 434227) (lf 15101321377) (lf 3391797) (lf 990873288056635412))) (node (node (node (lf 401423) (lf 8707854091473201627184) (lf 401423) (lf 401423)) (lf 565315) (lf 110016824881924623630434348) (lf 1144037459110920203)) (node (lf 1319069) (lf 15906611405) (lf 9224480056518695862450) (lf 1112496869630050318)) (node (lf 15503515811) (lf 14832853147) (lf 70927023841401) (lf 8560009904213916385294)) (node (lf 1515671) (lf 59930162274341) (lf 3342661) (lf 891797393983979546)))) (node (node (node (node (lf 1597575) (lf 882793493264105504) (lf 1597575) (lf 1597575)) (lf 16711622825) (lf 108203214782563847118798886) (lf 3162463)) (node (node (lf 117110136316053) (lf 1153030364848586822) (lf 117110136316053) (lf 117110136316053)) (lf 98531217821735768159698950) (lf 1974385) (lf 810740295393443880)) (node (lf 122608365609119) (lf 101553901350691461298487368) (lf 16712114409) (lf 135801497845808)) (node (lf 15704998050) (lf 1826911) (lf 9482761497348356702400) (lf 8707745986390446866446))) (node (node (node (lf 581639) (lf 8191147092427720228900) (lf 581639) (lf 581639)) (lf 4362592315) (lf 136905372803301) (lf 3211631)) (node (node (lf 10805780629) (lf 9445732885811436437596) (lf 10805780629) (lf 10805780629)) (lf 128106595147973) (lf 70926083956785) (lf 9150422822457658785832)) (node (lf 53330676293663) (lf 9003002017000365523092) (lf 2072701) (lf 130853897093200)) (node (lf 16040452239) (lf 70925010329681) (lf 3490073) (lf 6051252713483388846100))) (node (node (node (lf 13691486340) (lf 8707746005082144538672) (lf 13691486340) (lf 13691486340)) (lf 70922862469153) (lf 16846282987) (lf 3539325)) (node (lf 51129505521691) (lf 1925339) (lf 2056437) (lf 8855446067257749012544)) (node (lf 1859747) (lf 1008923978503880856) (lf 69827243663455) (lf 693632413309550606)) (node (lf 1466531) (lf 141302345474209) (lf 3440955) (lf 1153002877057892372))) (node (node (node (lf 5436219407) (lf 8707908134668730171440) (lf 5436219407) (lf 5436219407)) (lf 1630403) (lf 1135039063399416012) (lf 8412471985918548705304)) (node (lf 14832345237) (lf 5436465223) (lf 16712114405) (lf 1062947927880466446)) (node (lf 57727649128485) (lf 14698569883) (lf 70926889590849) (lf 6493992582353198022670)) (node (lf 1466519) (lf 130307497681093) (lf 3162443) (lf 1062934181703188506))))) (node (node (node (node (node (lf 286731) (lf 738678305187987488) (lf 286731) (lf 286731)) (lf 9076653869361316282518) (lf 134705812644005) (lf 3342667)) (node (node (lf 1812111379) (lf 990899676335702084) (lf 1812111379) (lf 1812111379)) (lf 97926681115943860034904130) (lf 110620845065368920025317422) (lf 6862945485923151052828)) (node (lf 52229017165839) (lf 7449731143) (lf 991351) (lf 135800021450778)) (node (lf 128105521160357) (lf 68725987057749) (lf 141304359002353) (lf 7305703364793423233038))) (node (node (node (lf 172037) (lf 999887084515360800) (lf 172037) (lf 172037)) (lf 1564859) (lf 131407143297191) (lf 3490145)) (node (node (lf 7822230220957885309060) (lf 1071977664975962192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1646665) (lf 62129856913489) (lf 1116985074618040360)) (node (lf 8191210140627843104918) (lf 8043744303020015894674) (lf 9445854497302812360888) (lf 135802840023108)) (node (lf 12819243183) (lf 140202699612375) (lf 3514795) (lf 999877188910710798))) (node (node (node (lf 13355901063) (lf 990882084149657636) (lf 13355901063) (lf 13355901063)) (lf 12953575583) (lf 9150666052579048063176) (lf 3252619)) (node (lf 85232590957989897477251082) (lf 876623) (lf 132507192074417) (lf 9298023796645367906344)) (node (lf 8265006124671624773784) (lf 14967038151) (lf 16980599021) (lf 6051198666989325418510)) (node (lf 91882494649641645491191848) (lf 70925010313249) (lf 3293467) (lf 7231916391796985692180))) (node (node (node (lf 81605370723245044522893318) (lf 990888681219424304) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12953526433) (lf 68726792478821) (lf 810740296400142376)) (node (lf 10805813403) (lf 7315529805) (lf 2023603) (lf 8855464086054305038408)) (node (lf 1026919682362613922) (lf 1794139) (lf 140203773386943) (lf 6051252710184853962766)) (node (lf 101716973625493) (lf 8634112179769926238370) (lf 3440961) (lf 792718202181648410)))) (node (node (node (node (lf 77978150488493595035746308) (lf 792721500716531744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8120639541) (lf 9003074085041039229124) (lf 3260753)) (node (node (lf 14161191059) (lf 1071964470836330564) (lf 14161191059) (lf 14161191059)) (lf 8412670172896167502018) (lf 140203773485287) (lf 8265006121918684200988)) (node (lf 88521357615247) (lf 7449731087) (lf 2089207) (lf 135800424103968)) (node (lf 1044931881915957412) (lf 105181121531399715726917660) (lf 141304224686305) (lf 8560081961807954444302))) (node (node (node (lf 4630814725) (lf 1153009474127659040) (lf 4630814725) (lf 4630814725)) (lf 12550840477) (lf 66527500754985) (lf 3309929)) (node (node (lf 14429708439) (lf 1071978764487606352) (lf 14429708439) (lf 14429708439)) (lf 57729796874311) (lf 70926084186217) (lf 7084360464600666636328)) (node (lf 1318945) (lf 14295916741) (lf 17114833147) (lf 120958292295760)) (node (lf 105015240155279) (lf 9371954918371161194654) (lf 3211535) (lf 1152999578523009038))) (node (node (node (lf 598057) (lf 1071946878650286116) (lf 598057) (lf 598057)) (lf 17114325179) (lf 1925227) (lf 3449251)) (node (lf 837756402579759250) (lf 1695949) (lf 141303419347121) (lf 9150593959243499175976)) (node (lf 1335331) (lf 15101255893) (lf 17249050845) (lf 8191020979543525720078)) (node (lf 131954281685166) (lf 141302345490653) (lf 3309861) (lf 8781442893991406600212))) (node (node (node (lf 113261375897743) (lf 1071953475720052784) (lf 113261375897743) (lf 113261375897743)) (lf 106115288670369) (lf 110016824881924623630630988) (lf 864783491928686632)) (node (lf 14832345243) (lf 14832738501) (lf 1859795) (lf 9298276029010826690656)) (node (lf 1026919682362613892) (lf 14967087323) (lf 9445881518900173848766) (lf 720654011073822734)) (node (lf 1515699) (lf 59930430971941) (lf 3227973) (lf 8781442897289941483546)))) (node (node (node (node (lf 1597573) (lf 8707655924293503942688) (lf 1597573) (lf 1597573)) (lf 12416622745) (lf 9003074085041038983332) (lf 3277149)) (node (node (lf 29139004497941) (lf 1044943972181082182) (lf 29139004497941) (lf 29139004497941)) (lf 1630279) (lf 9372026984762365821102) (lf 9371954881531346681884)) (node (lf 122606352326807) (lf 16040845519) (lf 113643749955258445950943288) (lf 882803945067020336)) (node (lf 12483674274) (lf 9298167940976811344028) (lf 9482770506747171700960) (lf 882783597659455502))) (node (node (node (lf 11074183301) (lf 9445732852826087604256) (lf 11074183301) (lf 11074183301)) (lf 1135012671697354908) (lf 136904835916005) (lf 3260781)) (node (node (lf 10268893333) (lf 1153049056546455632) (lf 10268893333) (lf 10268893333)) (lf 7047028805) (lf 70926084186161) (lf 9371756729744811786280)) (node (lf 35736342749209) (lf 14832803989) (lf 17114816731) (lf 127555362160720)) (node (lf 16040452263) (lf 53332690051153) (lf 3227925) (lf 9445795893325266255886))) (node (node (node (lf 221195) (lf 8117450194722365145136) (lf 221195) (lf 221195)) (lf 1581121) (lf 16846266603) (lf 3375485)) (node (lf 981886983952621714) (lf 1794255) (lf 1153054011731837104) (lf 9372080988917983051816)) (node (lf 1351843) (lf 15101239497) (lf 9445872513900345131228) (lf 6051225688587089690638)) (node (lf 483379) (lf 141302345490593) (lf 3424565) (lf 999880487445594132))) (node (node (node (lf 663567) (lf 8781641067768174051376) (lf 663567) (lf 663567)) (lf 581699) (lf 110016824881924623227781164) (lf 1117024657037197379)) (node (lf 14832378013) (lf 1810637) (lf 8389599349) (lf 98415820800014)) (node (lf 11745419399) (lf 14967070931) (lf 70927023808625) (lf 8707583856803861233678)) (node (lf 2023609) (lf 130307766132963) (lf 3162439) (lf 990876586591518746)))) (node (node (node (node (lf 1335443) (lf 8191237162221244547104) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 131407277777123) (lf 3211615)) (node (node (lf 6641530511650192507012) (lf 8781650087062056714310) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8486466157489772093634) (lf 62129856946281) (lf 837761893560320040)) (node (lf 122606218076303) (lf 14430150867) (lf 17249018089) (lf 1071955129416925232)) (node (lf 128655344124066) (lf 53332690001951) (lf 3162371) (lf 8781532962685419290638))) (node (node (node (lf 4764852231) (lf 8560081973902582349860) (lf 4764852231) (lf 4764852231)) (lf 8523358271) (lf 132506789388489) (lf 3260783)) (node (lf 12416393365) (lf 15638012103) (lf 132507192107241) (lf 9297996775047603634216)) (node (lf 53330676293661) (lf 1761367) (lf 68727732019293) (lf 135805658841168)) (node (lf 131403384938639) (lf 53332689952801) (lf 3162395) (lf 6493974571253223391252))) (node (node (node (lf 1671300) (lf 8781532981377116962864) (lf 1671300) (lf 1671300)) (lf 11806492703664705568800) (lf 1958123) (lf 3359103)) (node (lf 51129237069845) (lf 1053962173398220994) (lf 2007267) (lf 9150593972437638709312)) (node (lf 1351717) (lf 1117015867253227672) (lf 115457138711704186634616894) (lf 8191048001141289992206)) (node (lf 1466515) (lf 17248821409) (lf 3522875) (lf 6493974574551758274586))) (node (node (node (lf 401441) (lf 8781695110963702595632) (lf 401441) (lf 401441)) (lf 1728707) (lf 1135037413930598604) (lf 8265006119719660945432)) (node (lf 1810589) (lf 6376005711) (lf 16980549861) (lf 1071955127135223822)) (node (lf 7046766629) (lf 16846119067) (lf 70926889525345) (lf 738668409583337486)) (node (lf 1564839) (lf 125909316706469) (lf 3195211) (lf 1071941381092147226))))) (node (node (node (node (node (lf 286739) (lf 8560027928508030550048) (lf 286739) (lf 286739)) (lf 1515577) (lf 128108474179749) (lf 3178833)) (node (node (lf 1812127763) (lf 999906875724660804) (lf 1812127763) (lf 1812127763)) (lf 97926090784102505085681668) (lf 110621361578709332567638062) (lf 8264898035527627112476)) (node (lf 52228882915343) (lf 5302181903) (lf 1040503) (lf 806241101060374560)) (node (lf 128105521225897) (lf 68725987057693) (lf 141304358904033) (lf 792711605111881742))) (node (node (node (lf 303109) (lf 1044923081460154400) (lf 303109) (lf 303109)) (lf 1532059) (lf 9076870068535266394278) (lf 3514795)) (node (node (lf 2080579607) (lf 1153042459476590672) (lf 2080579607) (lf 2080579607)) (lf 44535120453701) (lf 62129856913457) (lf 1134999473395957800)) (node (lf 8191210140627843104910) (lf 1744981) (lf 8523849851) (lf 1062957276212330564)) (node (lf 11879702671) (lf 122610245099679) (lf 3383707) (lf 1044913185855504398))) (node (node (node (lf 13356032135) (lf 999889283538616356) (lf 13356032135) (lf 13356032135)) (lf 17114341567) (lf 9150634525732254580904) (lf 3375481)) (node (lf 85232590957988797898440714) (lf 876611) (lf 141303419363505) (lf 9371810772940340330536)) (node (lf 1008911880453079196) (lf 14967038103) (lf 16980599005) (lf 6493920524759159963662)) (node (lf 132503030849705) (lf 70925010214945) (lf 3326235) (lf 792714903646765076))) (node (node (node (lf 95668115988614) (lf 999895880608383024) (lf 95668115988614) (lf 95668115988614)) (lf 12953460897) (lf 59930565189677) (lf 837761893560287243)) (node (lf 10537361557) (lf 6241755205) (lf 2056419) (lf 9150666047623862812768)) (node (lf 1026913085091496068) (lf 6376104027) (lf 9445881521099734106334) (lf 6493974567954688507918)) (node (lf 12148056213) (lf 1876069) (lf 3547567) (lf 8117360110635189665818)))) (node (node (node (node (lf 1106053) (lf 8117360113933724549152) (lf 1106053) (lf 1106053)) (lf 8120705081) (lf 8707908163813707907236) (lf 3178845)) (node (node (lf 10403111059) (lf 1153029265336959044) (lf 10403111059) (lf 10403111059)) (lf 7822338331541218279556) (lf 9372026984762366017742) (lf 8265096193911231774748)) (node (lf 105014166282395) (lf 14966972615) (lf 2023655) (lf 882803944261713956)) (node (lf 1044936279962468516) (lf 105181121517887267174711324) (lf 141304224686273) (lf 8707655914397899292686))) (node (node (node (lf 1220741) (lf 8191345248612301635616) (lf 1220741) (lf 1220741)) (lf 16980074653) (lf 108807456308923179341512744) (lf 3178861)) (node (node (lf 1253401) (lf 1153043558988234832) (lf 1253401) (lf 1253401)) (lf 5436416071) (lf 62129722695761) (lf 8264952085320225423400)) (node (lf 18144022470681) (lf 14295916693) (lf 16980599019) (lf 135804450734160)) (node (lf 131404458762415) (lf 9371954918371161129118) (lf 3260687) (lf 8707854072781503954958))) (node (node (node (lf 4899282969) (lf 1153011673150914596) (lf 4899282969) (lf 4899282969)) (lf 12819226783) (lf 7449976939) (lf 3506553)) (node (lf 981871590655615122) (lf 1679555) (lf 141303419314353) (lf 8855464068462118993960)) (node (lf 2617548835) (lf 16711868629) (lf 16980549869) (lf 8707529813608332689422)) (node (lf 1080969475564880040) (lf 123710025212065) (lf 3326245) (lf 882786896194338836))) (node (node (node (lf 927837191354310790) (lf 1153018270220681264) (lf 927837191354310790) (lf 927837191354310790)) (lf 141300197695649) (lf 110016824881924623630630956) (lf 1116985074618007563)) (node (lf 10805813397) (lf 15906480325) (lf 1859763) (lf 806232303759261710)) (node (lf 11745435815) (lf 14832853203) (lf 9408965512754617893054) (lf 8117288046444081840142)) (node (lf 1564857) (lf 57731139018789) (lf 3260741) (lf 882790194729222170)))) (node (node (node (node (lf 1204359) (lf 8781442900588476366880) (lf 1204359) (lf 1204359)) (lf 16711622837) (lf 1892455) (lf 3293533)) (node (node (lf 83418980732527781374738436) (lf 1062958370958999622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 98530627489893313900199942) (lf 9372026984762097385646) (lf 9372062967922403770396)) (node (lf 105014166282383) (lf 14966972559) (lf 13872496543863466164280) (lf 1112496871911751728)) (node (lf 15704899746) (lf 9298167940976811278492) (lf 9482770506747171700928) (lf 8117450176030667472910))) (node (node (node (lf 13221798021) (lf 792723699739787300) (lf 13221798021) (lf 13221798021)) (lf 138551351525532) (lf 128108608659625) (lf 3309933)) (node (node (lf 10805780631) (lf 1071986461069115472) (lf 10805780631) (lf 10805780631)) (lf 7047094345) (lf 62129722499121) (lf 7084387486198430908456)) (node (lf 53328528793625) (lf 16443416773) (lf 17114816699) (lf 129754385449040)) (node (lf 12819226767) (lf 70925010329693) (lf 3277077) (lf 6493947549655459119124))) (node (node (node (lf 13758603397) (lf 8191237171017337569328) (lf 13758603397) (lf 13758603397)) (lf 35738356162593) (lf 1941739) (lf 3391869)) (node (lf 1286173) (lf 1925327) (lf 1153054011597586608) (lf 1035953265466703916)) (node (lf 15235063971) (lf 16711852233) (lf 2089087) (lf 6493947546356924235790)) (node (lf 1482931) (lf 17248821469) (lf 3359035) (lf 1062930883168305172))) (node (node (node (lf 3288604687) (lf 8707863098672456384560) (lf 3288604687) (lf 3288604687)) (lf 680003) (lf 1135039063399416036) (lf 7084252369413516525592)) (node (lf 14832378013) (lf 1941709) (lf 8121131061) (lf 135799216144398)) (node (lf 15503581351) (lf 16846151899) (lf 70927023743073) (lf 8781370833098833657870)) (node (lf 1564851) (lf 128108474425541) (lf 3211591) (lf 999883785980477466)))) (node (node (node (node (lf 1597603) (lf 8781532972581023940640) (lf 1597603) (lf 1597603)) (lf 1414197357364863026) (lf 128108608643271) (lf 3277151)) (node (node (lf 7822122132367603810436) (lf 999920069864292432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7896134315035445444742) (lf 70926084202605) (lf 864783491727196200)) (node (lf 122606218043535) (lf 14698586323) (lf 141303956185273) (lf 107757508788275)) (node (lf 59926672416805) (lf 105784551419033653416149022) (lf 3227907) (lf 9445615749340171108366))) (node (node (node (lf 10134610055) (lf 8781442902787499622436) (lf 10134610055) (lf 10134610055)) (lf 4228341807) (lf 132506789388457) (lf 3285391)) (node (lf 12416458905) (lf 15638012101) (lf 141303419363565) (lf 9371783751342576058408)) (node (lf 6510092321) (lf 52232641372183) (lf 70926889492573) (lf 140749501890640)) (node (lf 131404458745999) (lf 70925010329633) (lf 3195163) (lf 720657309608706068))) (node (node (node (lf 1671324) (lf 9445615768031868780592) (lf 1671324) (lf 1671324)) (lf 106115691323553) (lf 1925347) (lf 3383707)) (node (lf 51129505521685) (lf 1679437) (lf 2007251) (lf 9298167925027583557696)) (node (lf 88255274378863047984037892) (lf 1117010369560772760) (lf 141304358887647) (lf 8707556835206096961550)) (node (lf 1482805) (lf 1153045214564941984) (lf 3350935) (lf 720660608143589402))) (node (node (node (lf 663585) (lf 8781713125362212110384) (lf 663585) (lf 663585)) (lf 1859779) (lf 1135039063399366860) (lf 8855446045267516456984)) (node (lf 1302559) (lf 7449747535) (lf 16443547861) (lf 98416223453204)) (node (lf 7046832169) (lf 9224371956933029675162) (lf 70926889525313) (lf 8117306060842591354894)) (node (lf 1564823) (lf 134706081112293) (lf 3244363) (lf 1153006175592775706))))) (node (node (node (node (node (lf 548883) (lf 7231916398394055458848) (lf 548883) (lf 548883)) (lf 4362543157) (lf 134706081079493) (lf 3211601)) (node (node (lf 10134659219) (lf 1044942872669454404) (lf 10134659219) (lf 10134659219)) (lf 97926681079912863791333380) (lf 140203907735787) (lf 9150341751067296202780)) (node (lf 86441664369572614550765582) (lf 7449862223) (lf 974951) (lf 1112485875721568288)) (node (lf 828759099802173604) (lf 105181121531399715726983244) (lf 141304358904001) (lf 8117360104038119899150))) (node (node (node (lf 565253) (lf 1062937480238071840) (lf 565253) (lf 565253)) (lf 16845856923) (lf 9076843046387410583718) (lf 3539297)) (node (node (lf 10671562903) (lf 1044957166320730192) (lf 10671562903) (lf 10671562903)) (lf 57729259987013) (lf 70926084202577) (lf 1144006672784916520)) (node (lf 8191210140627843072142) (lf 51132995510293) (lf 8389615675) (lf 108863664291910)) (node (lf 16040468655) (lf 9371954918371161194702) (lf 3326217) (lf 1062927584633421838))) (node (node (node (lf 891803995751956615) (lf 1044925280483409956) (lf 891803995751956615) (lf 891803995751956615)) (lf 12819325103) (lf 9150666052579047833768) (lf 3408249)) (node (lf 85232590957989897410068490) (lf 876635) (lf 141303419347177) (lf 8412616109902717845544)) (node (lf 1008911880453079192) (lf 14430036119) (lf 141304224719069) (lf 7231790287708884205582)) (node (lf 132504104607919) (lf 12987084341976450596896) (lf 3522847) (lf 8191147083631627206676))) (node (node (node (lf 113260302033030) (lf 1044931877553176624) (lf 113260302033030) (lf 113260302033030)) (lf 17248559281) (lf 68726792478765) (lf 837761894164414504)) (node (lf 10537361557) (lf 7315497029) (lf 2056403) (lf 9298240000213807661152)) (node (lf 8412526037914533249156) (lf 6241869851) (lf 9445881521099734106302) (lf 7231844330904412749838)) (node (lf 9002839869819446395028) (lf 59930162520101) (lf 3178821) (lf 8191147086930162090010)))) (node (node (node (node (lf 1204357) (lf 8191147090228696973344) (lf 1204357) (lf 1204357)) (lf 8120639529) (lf 9003056068993060733092) (lf 3195229)) (node (node (lf 7748434236364146507923) (lf 990900775847329862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412634141899923931268) (lf 9372026984762366017710) (lf 8855446047466539712540)) (node (lf 122606352326811) (lf 16040714439) (lf 2023639) (lf 98417297195044)) (node (lf 1044936280432255142) (lf 105181121531399715324264476) (lf 141303956250817) (lf 8781442890692871716878))) (node (node (node (lf 1351813) (lf 9445723845626832846880) (lf 1351813) (lf 1351813)) (lf 105565599989916) (lf 108807751488355205353373736) (lf 3195245)) (node (node (lf 2214797333) (lf 1062977062656868432) (lf 2214797333) (lf 2214797333)) (lf 7047028807) (lf 62129722695729) (lf 9150395800859894513704)) (node (lf 35736342749213) (lf 14832804037) (lf 16980599003) (lf 122057803939920)) (node (lf 131403519221903) (lf 9371954918370892693662) (lf 3293455) (lf 8781641049076476379150))) (node (node (node (lf 9740205152083657146372) (lf 7305793455477668479024) (lf 9740205152083657146372) (lf 9740205152083657146372)) (lf 17114325167) (lf 16040960235) (lf 3187075)) (node (lf 981886983952629915) (lf 1794253) (lf 1153054011731837160) (lf 9298275998224501112872)) (node (lf 6644080675) (lf 14430150809) (lf 16980549853) (lf 8781316789903305113614)) (node (lf 131954281685160) (lf 17248821471) (lf 3211569) (lf 891794095449096212))) (node (node (node (lf 270351) (lf 8191345257408394657840) (lf 270351) (lf 270351)) (lf 141300197630113) (lf 110016382146554406048989228) (lf 1116985074618228776)) (node (lf 10805813397) (lf 1679557) (lf 1728691) (lf 806241099852414990)) (node (lf 15503532199) (lf 16846135515) (lf 2105473) (lf 8191075022739054264334)) (node (lf 1515687) (lf 64328745918501) (lf 3293509) (lf 8191237158922709663770)))) (node (node (node (node (lf 1335431) (lf 9445525687243228184608) (lf 1335431) (lf 1335431)) (lf 12416524441) (lf 61029942616135) (lf 3342685)) (node (node (lf 83418980840616371454885892) (lf 1071965570347958342) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 8855446048566051340318)) (node (lf 122606352326799) (lf 16040714383) (lf 13872528070710259417144) (lf 98418102501424)) (node (lf 15704998062) (lf 9298167940976408625308) (lf 9482770504547611443392) (lf 8191237152325639897102))) (node (node (node (lf 122887) (lf 8117360116132747804708) (lf 122887) (lf 122887)) (lf 138551351476380) (lf 132506789404873) (lf 3342701)) (node (node (lf 101715631349909) (lf 1153052355081388112) (lf 101715631349909) (lf 101715631349909)) (lf 13490512069) (lf 70926084153425) (lf 8264979106917989695528)) (node (lf 4362346527) (lf 16443416725) (lf 16846119099) (lf 135805524607056)) (node (lf 16040583343) (lf 53332690051105) (lf 3326229) (lf 693635711844433940))) (node (node (node (lf 1278084) (lf 8560172052492199690288) (lf 1278084) (lf 1278084)) (lf 35737953509409) (lf 16040943843) (lf 3416479)) (node (lf 18143888236565) (lf 1925315) (lf 111830139851395718072385586) (lf 1117018059967332396)) (node (lf 1368227) (lf 16711852185) (lf 70927023726687) (lf 7231817309306648477710)) (node (lf 1532083) (lf 15101304993) (lf 3391803) (lf 1071938082557263892))) (node (node (node (lf 5436088335) (lf 8781650074967428808752) (lf 5436088335) (lf 5436088335)) (lf 1614019) (lf 1080994218402152652) (lf 8264843990133075312664)) (node (lf 1286293) (lf 1695823) (lf 8389566517) (lf 1112510063769780238)) (node (lf 3288670245) (lf 14967070875) (lf 70926889590897) (lf 9445453619753585475598)) (node (lf 1466535) (lf 128108474425509) (lf 3293511) (lf 1044919782925271066)))) (node (node (node (node (lf 873787397950718084) (lf 891800692518862880) (lf 873787397950718084) (lf 873787397950718084)) (lf 11585104751532957909018) (lf 131407277777095) (lf 3318163)) (node (node (lf 7822230220957885309074) (lf 1044956066809086032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8486430125394151096454) (lf 62129856946257) (lf 1008898681950535720)) (node (lf 7010483411371519295630) (lf 14698602707) (lf 17249018041) (lf 107764152664132)) (node (lf 1433647) (lf 105785658228184424664121374) (lf 3318163) (lf 891790796914212878))) (node (node (node (lf 11208351879) (lf 882795692287361060) (lf 11208351879) (lf 11208351879)) (lf 4228341791) (lf 132506789159081) (lf 3309935)) (node (lf 828750302635278484) (lf 127556839325892) (lf 132507192107185) (lf 8265006128515753967656)) (node (lf 106113677910173) (lf 14967038163) (lf 14020102025499227619420) (lf 5682263785514463297550)) (node (lf 8781505959783715618958) (lf 70925010313297) (lf 3244315) (lf 8191075026037589147668))) (node (node (node (lf 13691486340) (lf 891809488611885104) (lf 13691486340) (lf 13691486340)) (lf 141300197744817) (lf 2056427) (lf 954848888546885643)) (node (lf 88521223397525) (lf 5436448837) (lf 2007219) (lf 8412724213885960978504)) (node (lf 88255274414894044227608580) (lf 1117015867253129368) (lf 141304358887615) (lf 8781343811501069385742)) (node (lf 11363716797751741530132) (lf 15504023779) (lf 3375425) (lf 738675006653104154))) (node (node (node (lf 663601) (lf 891820483728162884) (lf 663601) (lf 663601)) (lf 1613893) (lf 1957999) (lf 8264852999531353325596)) (node (lf 18144022454287) (lf 5436465167) (lf 16443547829) (lf 135799618797588)) (node (lf 128104984289447) (lf 1810525) (lf 70926621089889) (lf 8560027918612425900046)) (node (lf 1368215) (lf 130307766132933) (lf 3260747) (lf 6493992592248802672672))))))
set_option maxRecDepth 524288 in
private def p15653 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1662295c5990b2e14ac2b3497b849614d42b3412587fa04924bcc3df07c525de033803d040525d622784bf08ed25ce264840e92e31704164496f87ca11da4b6c27100720aa400585f1050925ae22784bb08ed18ae1b486030b8a03022e1c62b0b8525a6229845112cf0cac19a84f092cb0d941c44963852a2584142495d87da0a9c4ae49618be6179a4afc3ed05660a1a4aec287082e179c2f9829692a325444ac495b8aba0e9a4acc08301b603024abc0830181255627e833892a70ba429e84b308e5119e0b5801100ad118e193802905d216fc31285eb0c1a2324231838c88cb0c9c01482e908ce11941c686131191254649488c8929f107c14d494d8bce0d9c2d048c1862623024a5c3430535252610d8198818b06540cb814b043616742df80c4928b0aa4142492f805e015a48fc60d0711238617788e092330aec14f43f785b212320aac15507ed23f61ed835e91b7037c47148d986ca180a0a8c151003d235e1b380c2919b0c9404e464b81be192a204c01103290fee1fd840909e123261938288816f00cc05b48bd8c3e120a45dc62506ce031400385a091370d9c32bc0830189195620b8296883710542aa848087ef0fdc20d827c8ca30b540ca464f86220104036464b81120272321c41f053d18fe188804100cd186613589188ab70acc46b45178566236228ac0530c95141e18688da8833141c20c428584e20a12144c27105110a0e1388282850f09c414345038a06145a289c5030a2514162818514853314142ad422184e60a620e9c1d30441031e02980c6818b014c06240c380a6030a14bc273052d030602980c080c70144031429584e60a522eec5dd123d179618a892e8bbb0be444d45db8bca176a2e3c5e50b8d002e2ee800a8b9b17742e645c58bba17122dbc5dd0b6d17ee32885fa8c03195c32a45d78cae175a2cec6430b39168632785a08b37193c2cd45ff8c9e1862164c5ff059117f62fe82c88bf717ec16445f98c020b222d0c5f90591002e2d0800a8b3b1674005459b8b36002a213c27105660fa401382e712890f862868426841f083c1f0463d8a1a23322b6c2b311910a8613c82a0853709e414d45658a1615922b3c50b0ad90c8e285856684f709ec19145238a12148a146c277051915ae285856a811f076c04744258a1a22ea1f1c50d08490a7613c829c84fb09f41f1428b84ee0a2a148c27705210a3e13b828e803b0c3c00e41bb862e06ea271c4e311f918ee13b88bc890b12141cf863b0c3b18f430e40b7840602dc0f1809a86df0c3c16d436d86de0db230fc61f0c7d23ee18b88fa839b09740d681cc928f11342424945850e250e468846e92470bcc079805c8b4f17742d3416b88b6069c0ca416382d600440b141bb807e06ec034436d86da13c248fc92306020c0c45545bd8ca216f222ec45d123d24be1bb811b125d184e309863d0bd924be49780cc8ad314cc2b44941836a080a49fc3c3071524f60dc893b88b606522ddc5bb012a193c2d8493988be13c249bc0ed0172050249ac15303310c6e18d84f086670f241994927879e249a499c07b104d124e22d84929263005c0b2492f802a019a496c07b104524ae03d8828920f046c48345b38c8616ca494c5bb0c9e179a493c4c10a36164a492c45908ae13c2491c89b112e0c1c448489b85fa0bec44d4921821e2412067c377019d247e0ac819a923b00bc02f491b88b60b6a489c0e11226016248cc0bd028d245e0ee815e922b01ec40f4913859e0332488c15302c1243e0dc806886670ccc1c8460f8ca2183a486c1b91217116c474440584ee0bbc0188405051d242622d819a920f0224482c3770199240e17980f300b1240616782cb11ff143c28583a691fb07dc276842491af009c1f6817b11ae0a1a47dc1af00d1170631e85c091f3131424948f782a6059230ac3af0c290986130826d040523d60ed81d9003d23ce00788f185ea017a31ac111022a080a1d7c61f0c690eae1d782d3075516e6285824b0b7115a628585688c07180c164465b8bd2181a320c6410cb518be328862e843f074c10f48ef8bbe197632e865a8c970da408280c08bd319442f445d38c96174a2eac65d0ba90846108818e824b0fcc27840b1824a0742049c093016123b619484f083bf093c24841d183a2077a324c50b0a561592320c65d0c8917462f185a58c961922092c5d10c8d048609081fd0249135e2d2864109ad109e1ef84268ba3195c2e845b98a6a15a22d1c5a30b71079e0ea81e691d7149c10e48e982a60652473c0950b6b17b426dc63d0b69104e1b880cc87c3083410586aa82e314340b883e10849103620684db08252396472876b00fe1d92472c07b00fa1e12471c08901992386018805891bf13f420548dd81da00b402c48db86860a7246cc8c907d2235e2f7862b885a167e2cf862a91ab0bd4469c02f00b5234631885eb8c8617aa467c2f3005a03e402c48bd806222f214fc279053d064601882ef00b5062e0c581ef032123360ba83df0849232e0d38490919309c417383e9004e0a1a463c63d0c25231613882e707e200ac14345cb8bde187c2e548c386e613c2460c37705b517ce32785f2917f1284237401d803a005c20f829e8b53193c2d446258c9e16ea2d5c5bd0ca216aa2e4c6430b91188e3128622843b074c10e48bd85de0a3a45dc16f084905fe0c2817f0405) (q (ReplayFast.packedGroup 6 0xa4617782908133084c04c415588ae05522a8c45508f50bc617885508cab0a9c32a4a6786ca0e72532c3db06c1141e13c8506886b069c32841df83be1232212c3df086a10921e6c36b079a0e42531c2f9055a28ea4d2c19d1349196e32d8318936703744d942238446068c0c941978446065a530c19f00c5297e15288c485a703341698066917b0c1c45e494f86860aec4a74a5d8082268a52dc3650715278602085348647035c191490781ca241a4a5c45b032d0cfe06b833e88370c341a1894b08360eaa108c0410421269e22d84c31195238e1bb88e285d70bac4d349c985e627824b3c9c9050d0a561548294892b0d0c1ac448f86ca259a155c2ab0ca90abe157865485ab125416a848e94b30224065415184f201140a84345868a0ea252bc1a712152956293853e83a313dc0e8424f849e15aa14cc5250531294e29f86010c8d2946294829893e312fc4f84a4f8996152423c45518aa211e2526c5eb0bf9244e08580e11226016400a82cb00cd06fe0ba81be8b57041428a85ab1439292e07d891c94930d0c1d340a58a9e13c2042c085014a030223ec0e708f927de07489f700b9282e13c8a0a948329044448858948f0c44020863f053a03f419d839c911301fc4444a45861a252a402c2e110090b5e16b801e948706bc4c24a41911210243cc46378c6e0c623ccc0730f3124c6006893082e3005c0b8829e828f02b41d88146811b023408480cc947f03c402b49e98082190a242c06700d203f40cf848493870bf416f897f0cb627a2328c225032d10260d2840900b60034008865100d110260d282cb05a210244e14a3d86ce03640604a3b80720a5a51cc2850c260e1a51bc5ef075e11aa51ac1170c7d084613c82b70a0d05be0b2816902de084247ec51b11f9268602189a094670bbc1464a3184a2034a4f0c0eb13c128be1b5830d074d0a460188290944f0104188829c929f0c3c4a740bb801a02ea239c305052911b60eb81d5144d079e0538128813302640f342c188da0b042394a2d94561bcc0388716945701fc03986ee9453009c012870c94370ad450d41b3836606dc1014a2781ea09a42a5823282f305e436644bd897a27c22e5c6450baa08720afc2870b96057a512c4210541156e16f850184e2156a0f3c50103cd288e42880710f251e06039807f0f012886038807f0f49287e198836c943b00ec182806294370acc157887e943322140828792935f13d44d746538baa194a50bc2ff0f05285616c82d314271434285848c94230b64167805f00220662507c043053d283622682fd0b4123e62ae88f89417010428349f98bd225fa402c36505f617ea1cbc03b052d0e4e1c982cf072d1dfe3bf89f910090e3e463838e941303ec02e4a07801e0162502c26503950a5601d829494070ddc08783a8907703c44ca477f908e01cc3bf80f1107525661b38958940311540cc49ff8c260e324fec3db04d2052230bc5c50c2d27ee1428613071127e603e884693cb0c1c4f249f785a20b3c11280d1003606624fac039052920ee41d81a513e920ee03f883a93eb27d4034800d00ad27d6165805c88fb022411280d088eb11d4168847c8a5f05d41f1452d8a5a14bc16d41bd837a0454035450589ea141210fc529043d26160208984847708ec12d49f38a360f6c1ad49f1889e11e24f7c36b06260b6a4f6c3b3063127ae216859f0bed27a61df84a70631279e225853908f10e0618c838108d527961c8839706c614e44f1c5a10c5a11c24f0c37107210f2e1e5895a93bf02f405a820292b70c4c4ad49dd918e0e1a471c0df021e238a228c47d08ee14b422849db862a045c03349d9821e05124ebc26f0291275613781ce8c6f168430245cd8b9a18da4e9c55d0755028e22784bf035e0c5c0dd80a308ed27461b385fa8c57020c315409b813613c2093c377024d230622d88c0931b116c4c648bd917a17e24aec95d0739273e1f2853908f5272e0ce89ca939b00b402d49cb889a26fc4d249c98b9605724e3c02d138b0bd402d411d823a019a4e1c1a500b601a41688017032927061ba837307f126fe1d785f8937b0c5403349bb80560fc414449b9868e0a724dbc02d01ca0162199c36b01f20cca4dac2f301d601624d9c2e5064e25fc30983f4936314f41e1838e935f082c28949ad868614d41f182a093570b9c14249a38576190a29ac2790576141a191c0831345092e29a824b064525fe014897e93530dec1bc83f987f2101c27845af8c3e16ba4d3c32f056e0a324d2c3f1117f113445f491f86ce268c1db8625123d259e18385a092cb16dc30b4941836225021fac3b712c90a3e146828f07ea259a4d1c10106d2030201fc03d007e080a32ac3030ca9059e4c882da8177005c0b340b3817602cc101436f84f20dba4d0c04504050cfe041809484f70cfc13d499f832a06640b6899d848e06fa321c30f0c85266e1da838693330ffc31d4997832a004402f436f889e0dba4cac2f500b9264e0d081948137026c280809c9323114c228c45109e1263e23c82db0a720d8c1c6491782b2103a140c3250502245c04f498d8372066a4aec5fb0c35124613b82ed05b50f86181895c81470f84248409f8146003c04f498b88aa06524c4c0bd0291261e1bc84f092ff0b944bf4985862201a24c1c3270129243e18b890e93030fb4143497f864e0a124bec51b07b6) (ReplayFast.packedGroup 6 0x209c1738271149620844bf85e7121a20a4226830703c6041a002c07b12660b9c18a85c70f7a0ccc48388210fba0d9c3e38a99100623141f8819d02ee179c4b38625000a052c22d81b9033623d403547c780f624cc2e38627953a1ef22e3c399004e01843e38821010a041e4fb87dc810b25fc2f688c709b6179c312832705ce036c041836704d6226c04a8389071a021411f853d020e0f1c2e386268f8f292c4238a988b6b113418185a0865b113418185fa848b25fc2da816e823b09142b5408b865a022a00cc0c900fe006408e82fd0f6b01f440a411d80fe2a8400c82df04e204743da807d101e20543ff844d118a179c0f189f70fb51ed616f827100fa20543ff849f118a179c2f5860906320ec44da89bb1019047603f8aa100320b7c138802f023a01f44078815093e1134525880d07660c6430386050bd2078c4bf87db0f76039402b470790de078c3f241838f8e078c3da411d805e009c16f8271062a292c03e87070e0a2054406849f10c20c641d8811d136a179c2b6828710220f9402d82d111d223dc0c18940936b0c542f98a970fb6046c1bb863f0752202419d89f490c309c430386050bd22a5c4bf8a8a80332a8403f801904920c5c16f886100fa2024407890d0ffe23142f385eb0be617fc30481b9147610544da880d06ca0ecc18c806b093203f453782d4936b1ffc46281b90bce0c5c16f827100d2003400b89b51546078c3ed4019954201fc4868249062e0b7c138807d10121ffc17c88c50bce06e4034806b002e046c3ed8053154616841b3801910192a8e225819495171eec48387da923700b45454019862e0bcc1b581b912360064034438f92fe0c9c06e838f0bd92a8603f8a9f80fa204a13dc4230541022e045827a952f014c54b4a9d805e2a2a27fc53909fd2a6e0208343054123de01788f689af135c3224a999052200c547c44d09422a3a54bc36714192a563ed87bb01fa09aa30ec61d06312a4e2f783af058118ae029862a95230fc44b34a8f80560fc40ce894290c30be417d8860951b0f044374a898aba2a224c0c02b13012a2e07b805695130f3c2cb4a7f83f6048a4f4c0e701a1265e0538202930715544a3487b895a127c43d48f581fa086c06340c9819203e415882a90e5103e61888a7e81930a8c07c85ef075e0ac406487350e2e0acc15487330e4e27a413c80410e7223d44d2802f0e1d032615880c91511211e0dc845b132d0b261548897134a21020b7c0d9004e02bc041898281930ac407c85e70bde0ebc0b780c905920a8c02089e904e20b9c423886b089a14d4432830703c624ae4fb87e2908f0a8c4f4892b134a01ec40140c986220a8c020829f083a0a7429a8347068203220b7c2b101f217bc1d789cb151605bc12482b3108e26944584a8b856622ba4e5c2b310cd05be18882a300820a7c13f816e92af035c4ab467986ce272a07cc27f01f207e40f581f709be13b415887350e2e1c24154872704f2010447a802f005a1c3c20881870dfa02fc0bb83f1015e19e207cc0f905622a2649682a91229278e22684a113c52a161548894932f0bcc07d8996939703641c4492d8552217a493c27113951876506860487230f24179836b01f60e4227fc55d124d100e0c18930873b00ac1f889a50b9a057207cc4ff00820ac429a80f905910e56057832301ae020c2dd42c9926621a207cc3110546010414f841d053a0cec4f4827105ce24b4405886510d6113418383470682032441a8505064a27dc3f1805302020da430182c90806171430e886306460e7417987c507620ef407c8391072a21b2496c92d06220a8c020829f083a0a744f483470682032449589f700f60c1c22682e704e21f745428802950f014c1b4897106452a164d28a8383c618b253ac5c9000605721fac0dd07e9257604480e501390fd619383f488070d941db895c83c7014c53a40c9808209e401781530192007c4a0818302ca058420181e309e2023c22f8a828193010413c802f02a6032400f4a83805e054c49a81830452059420184f0943f0fc40ce846e8a8f18bc4d244ff85620acc2a3416f805e054c486816f07be109420584ff02c109260dc89848193193c0c982490192048a449c2b105660aa4449454f81d2015a2a3c82500f6219a1b6c2430722153c1b643958486151c1b64243872a287c1c941ab835601ac12181ca874b0e94150411d807a047211bc265046d2a0616782d908f129fe286850f00820a82135c97f125225620c2c26b030a073a53ec45508ed20ce1d983bf106529ee28682a094f30c0c4fa4a7785f629d61b485a08cab00e432a4a7386ce0d943fa40c386d204040614a7183b6075c06848b987760f1445c4a6f8aaa0e7a0f2c3150236019a050c08901ce00cc0f280a0930f0dec4c34a6d868213c2535c315022e01aa528c4d909ca103a4bbc63512ed245e22a819914d2245a4b3c02b12cd0a3e15e828e92db009c4b649518052254245dc053117528361718a0c87c300ac1f0491f81b2247a4d6c30d1359118e163846288cb0b1c2324295860a0a524afc02512bd269617389a4919300a44644397860a0e5a512c24114a128261878a2493770bcc504450585ce26ea105c20b0a09087e120821e837b0c5c0de427b86e609ea199c2f30665226e06d889a92870b9c4a1828694970bcc5254a6988aa24d2519c0311465))) (q (q (ReplayFast.packedGroup 6 0x1c6c37c890d88120012392c2ef11b91c6e1ff87248e0b0aec20f84468ddf1c6c09886ee8d170bd446e467b83b2075401781608ceb075c0ea8265045d04c60ec81d7131904b60988135025a1a2a098c67b026219d2376c07f0e0a01cc376470588121c12376c07d0dd921de017890c83b707640eb8876824f07d40fc81d703b6032c0938a70857b0af44cc490d830223d21ffc1d903ae28021b8c2ed05720ffa075c0eb06e11c1603e870489ef13dc52a437186e229c233fc1010cfd089e044822713d1193e0d2864e8b7716ec4ac4909914a0edc45645458a8a17da45cc36912e2030a402c2e1100a181c13146d581d22652157c039055d0c8e080832306d21b521ffc3ff05151956080839e8b9b0aa41f6841702f627ac32a42d385a615b224ec53d093911be2e6846e8c43171431046d787d610aa36ac5bd0c360e7a215c6d50d4210ac36b45458c3e1202052c54501491f1e1e088b8892b0f0c44e40d1824e03420a3c97f0bda231c26d832704d6020c3e380fd028e0252053c2bb014d114623a854d08a1029e1e8849481370564053809a920f03fc51e48ed877e1dda178c45505e106a60d488ec91eb07540ec81609197116c46548ed835a080a45ec17f039121de0d3890890eb0f3c4ad4493834e124a439c47d05b21942438c415134d1f2e26687ca90df133413381ca908f029c05f40df85620aa444c40b781be02da41ec10f0a8d20e60a5816a906f04641d447eb929a25fa1a4c9a106920a8224ec44d093a11aa3f3c3f107d21dfa0f0c1e104050e1e0ea81d7045d0b1e1638386816f022405b45998986069c502459787e22a4c46245098a12142c2cb43938292152c1c945618b3205221c9c56107251f7e4d085068b33029c0a24427889a126c213456186ae16622afc4cd061e107c2b08a0f0abe05fa2b0c4cd0ac1034e4c380d28a8f0d0c18683a889f7151c27d84488f97146c2244561861e107c3218447141e011428e82030abf06b42af82d48a8f112422383df0821120e187841f134d0cc619888ec88bf14f449f445d8ac2165a1c8c19b08ba24e21a9c3b714b50b4e2f385f30ca90b2628d83db0b2d09e61e789d283c7130428d8a888307117c0ca410b93be050a032c52106bd0016002810700ca0a8c0c1827102160b24434892d0e2e1c643f1886b13960b9c13c8041062228d414e829f0c7e26142268865068e0d0420a8175022a18d40cf830703c60b4c4ef85210722179c41a849d0a0a21b41928a648593042c00280650546041c0c182c90ff21fec154844d09421fc413c8041062228d414e829f130a1fd41a38341082a067c18382d309061f7c2a386388593042c00280650546060c138835305ce248c1548a3f001a00bc01689db05920c4414f863f130a105407e819f0fce11342508391113a21143e587d28fcf0b9c42588a30fae1f2e1f887c986ce25421c8c05306d222f2164c2e704e2225c2ee889107220b22209c02f147d0d4e002806503062a1431f802701fa248c4508a3f005a1f54041832712b2036c2df85b300920252169c02f02a624bc00f80ed011d042e20987ca820f0b4c4894085889a0c1c0f140658306001403282e7020e02143e5800d005e0b4c03387df0fc60c5c46283f1033a1fec2f783af117d021600281070c7e01941738183025609c403080530f960034010802f005a276c03382f7062e0d4c491810b06ce1f24042826b10c225fc1cd85e70be6078c22689f5112d042e42188a3151e218a083c065000a060c08581070fc628fc006802f0fbe23142f783af134a243c3fd4107800a045c07e80650306014c3e5800d005e00b4083826b06ce1f1448787c8820f1f2c0178053000a045c03282e70306104c1a98923113a210c4518369020d0d4e173827110ca20d4435830706a51f2617387d30f821f5c083c307124d019600281830e6a1cdc3e5800d05a61fe43f380fd00ca019c18b88b50f9222841eb80f3020e05023f3c183000a1f2c16987f9005a1f54135892311411f2631f889505ca276c03388a9059623743ea886104d625fc1cd87c88f9728fc00247c992c229e2383c1b9121e005c49d41838562060a30bc7c70c2e25620c1c18300090d4e0298369089a0d4a0c1c2df04e2189c3e4807f147e0034017802d05a6276c3f382fb0e0e0ecc3e5849f089a0c6430386050bd225fc0c147cb8fd620f43e5884711891c1e383844d124621ca383c7e705f60b7c13889230e0e20dc2f388c48fcf09c441c88770fce23142f38a97124621ba3f4c0ed125d1f2616f807f0fca21d451f802d05a61f243f4892310e20ecc430c97f108f184c3e347e58bca276a169c00d001e042c07082d28f8f0d9c19380db0711189e48785e5801a28fa2e3c02d147d104e006890e872311345414353949a2312199c3111231098e17d89ec820f02f405a8940819303bc13181e102920d4c04f40198a120d7a002c0c9003200144058333020e218c495824512361f12083c869106a0e44432892b118a179c3128323020d0e4617983910fc6046c0758a0708250e464348835118a17b426d8107004e02bc06b8083012a0c941c84333800a202c19988651496218c4d985c6866700144058a4b10c60ccc2e3ca9d0f890cce12287e301d21792083c8cf0f890016002807b104e0b9c0838a99100606740bb8a91029624f2083c8230c4e) (ReplayFast.packedGroup 6 0x11341f889430326071402586a082631c7c09884e3015213b426f81f703d6070c29181d102b610440c6873307da10aa0e8c1c30262133c46a870e838704f405484cb0e66109c24241898152061e33a86ec827b04c4054813d08121bea09ec13100e61ce209dc0f100b902a609e8717027602a409881f703d6062409880a903a204f40fb81eb087a070c0c341d183ee07ac21f818989a2244c0c441c391aa18ec002871e827b1be4230813d0386001451541c380fe1c4a09ec1f7015207ac09886f908c2134421f8405030d02a6054807f016102a605880a902ee19ec387413b80e21bca058c1310e2e1be423084d30e2e1bb413480f1070d02a60eb81d503b602a438b86ed04d202c411740a983b604c409d86f908c2134405480b181e21bb2054c1d903ae02a42258198815310a42b781d703aa04f405486b50d521a0c2c3858f0b1a164435e86b90d761adc29284f5135e0e1452940a9827a10a437c82e30ade12640e881f5040e146c05481e9047a08fc12081c30b9e18bc2de847101621b042c386d08163149c4d780b10c8e18040e9895909ed081e171856f093214e42c685830b1211c433586690d8a1b04316821f135e29dc32040a9827a07440fa80a911d61b0a054c587015223ac36941f5885215bc2ec85db0b4a19644d7851b0d8216342b786c10d0e1b3c2c884f7070a1b2a0e8c56f03aa1aac34085870b1e16342c886b30d5e1ac43568529048213cc1c2821d0ca614fa09ec4290dda04ac2b781d703aa094c09e86a9047207443588527043a175c2f0825b041e146c35741d1847215bc2c486af041a096c2f185a50a0504f612984290dda04ac37c82e30ade1264103813d0472096c2f185df0b4a175432e89af03a214e42c1858908e219b433786d10c5a087c53b8a2483a3075c0ea8232827b094c21486ed0256075c0ea8233040e15bc2c18589047504ee0ed856f026212640eb81d50e720ffc24284d1089a10a40fa825303a204ec09580f108da08cc39585830b120ba4238862d027a081c105823b8d7a1ae42e8823a8417081c11c825b0bc6177c2d2865d135e19b433786d1091e289209ec1d703aa198433186a90d5e1acc247820d047623bc512413b83a207d409883ff09a210a439c81db093216d412b851b027604f407d872a827b0354242844d05d211c431988c706a61cbc1e7813d0d3d04ee129856f03ae0754119854b0b16160c395820b02760edc34386810d061a2432089ae84171ab4365868501ba02c20e8c1f502620ffc268848503b60a6421481d70a3607442da83db0d6e08e410541d184a6075c0ea85390466035439c844d0ade095412b820b07aa0f3c395872f05d214ec18381d10bb208743338665117203a438041d1860e07542e985a50a0619bc35781d1150e27dc380420b83ae075435b86ad0d96149c2e5820a853307d412981d703aa14e411980f1027a16d20fac13107fe13440ed851b08521354098856f09d207d40eb81d505321aac35a86c1135e1914326862310ba1b142c285670d7e0e6403d83c6853315bc0ea82690b0e16442da869903ae1a8c4d786450c8e1974300869b09ee1a9c34f83b704820a6226ac69d0b1a1a920edc13107fe134a098c1db098a237c38b81311455076e37781db038201ec26a883b0b69076e47c81db0e2d23e637786f908c2076c26a46ef88fe130c46f871700e61bba46fc07f00e204c437940a7880e029a464c80f11be2032208c97308210b5e4e387ba81a3286c068417380e61e1a040c08102ae05cc0c9408182ae0b5c0cc4079820a185a03ac8c9010201d403c882481031e94040877091bf0edc1d9880a919320443c5807710cd19063208a24917b01c403f87a091030b2c16783ac84f70114187827a889305fc22440d191262204156888681970344065486d896a216c24f8850896b12d4250888a90bb1754054461d85c61872246c2e913610e8e1d1848c907b0c9c4fd4637802205aa2fcc26f03c50e0e2fc86370b420ebc2f3846b07060a0a41bc1a71295205e49a82d100b50fee29885648307054c31d818307f5051e06d814689d713ac272837c84ef07ec0f6818682cf03dc47040a784ee27040b3408b86860c3405c83d101160aec29a80a7148a0d7c19b841d0a4213c44d08375106d1e461e88377107918864ac862114cd02563c8886c80930254024897e8f23205c0398790902f217403e881690bb0e4442e887b907600121c8c0f111c10ce627e833909d6237a114c229072102c627a80b1135d17462e889ae90c305dc0be877e8c2f0b9430b426d87b609b224ec2e9093920ce17288608f9312d443d426385c2098a1cac02307290f061e088328e6b0b943e4467581e219d2054c24101510d5617a835486670104199443588b610d2384c2e5119116d63768708890b1be439a43f7860e1212062c05301890a060158280837b105419d855d12b60c4c1fb41bb862e06ec0de897684db09b44c4455f84e616d20d7c31311f106ae15d855e807b23ec01e81af098606ac45e40a391f60104051492b889a26fc45f4569891a077c2b441478052051a1fac24703310dee17283f4844f0dec113492786820df248cc083123d12f610d889a86ab152425e434d869a0d5414e432180d2093403340a98a520872047c3210152023a489c1d714d11c6e0208311053d1be603983ff0322)) (q (ReplayFast.packedGroup 6 0x20ec1ce899501d22714006819110760d5417a844f061e0dbc14984c9081e11dc23d84990a860df418f82a1082a12244c287810ab601d2264c30f089e12ec20f856885270c3c1aa8292897304642b183aa874b010418789850c7e12241d240e5805a039447844b780e61e0a251c9a3008626840bf85210e09048e091806688bf0b9422f449381fe185a22fc7090c2605aa107c327041d0a4e25f88370b72124a0dcc1b910760a4c22f847588ba2392149c293073911c60d6825d039509061938029048111be082895888db0efc25b8318873b01f409942a580f61daa0aec2df054a051c1ce815c88bf18dc4e2445d80e201bc405443f917a218a21ec071106910b61c4812512d508c6081823088571bfc37e84f0884f01bc3de440f94a213ac1be84dd081d108e4d48282882f2184433817b10691046193818e87970f2c43c43f9828a05b40a4432b90ae00143c5428d86560a321bac45306e908f606c836704790a2e1fc828a88170f6c4eb425f84be117201fc0bd016a00fa1f0c53907c110162a583e184d225f20f1c26903c5029622b80a487ab116c15543cb895a128c43e422d845a15420d7c45b034e06ba1e3c265028d0e761df826901290e66070892087130c4c1c4437586ea0a0a1c7c37710e90e261ba845905050e1e074892e85c70c5414142db81d22382162c313142a23fa051c313055a0b1201ec2f5007a028a169c2f514f90b161898a1311860a0a15ec05313a1004e00988c0855b004c29642ab802627ba148c013131d0a0e00982da803f004c00f422b878220ba0c7c9ff05050576152883280130024162846f02b9062619382710c1e17a42fd838d0e12112c4e7416b864e0e22099c18f02660a440c889bb00e61d9c03f876505f20ab43b6822b05561d8c52f85e70be6298c20a82e302d6004402d82cb134e232c3b884c511da0622155c07300fe295c3b2422b80e61dd403982d30ee201fc3b2827304561d8c52f83870bcd08ae497802f0302244411581308523102403f818f08c200141c7418f857a01cc03f81330072063c3b287730ee223544e281910ec600443b382df07c20e620c7c409031e01fc40981b9837209344c5418f831e102415e807f026600e41568815062e20440bd84170556128c2fb85cd0b3e201c21683e50521063e099840900fe204c18b818f071f064440342bd80e601fc09982bd0eca1dcc4e28011071e0e660b58774871f26ec156807300fe1d940c88767138a00b43a0876d13861ddc17a8455149d0af61c78133081201fc40982bd00fe201c07d818f85ea01fc01282ad06520e64464880f06ca016c02e802d01aa063c3dd4399938a003401689bd03ca2a521c7c073071e1d8c46a8772871f01fc2048317902623543ff403d91f6003418b84c3007a016c1688a12870f1db454b8360865f0dac1e54291865e0a421b0c9f703190c6e135818c826704cc03984090ed104e61b0831b06bd04ce03f8808825f0604498412d825a04e4099812f0ced0c6e27e831a8513009c144438390aa00143c44255855209521c0c1fb0386159a1b6c2b1055222421a9c2a90562225211dc50511a208ea1a4c005053d0cb6039878a865301f440642cd90b221a400280730f190abe002878e853f01fc03887a6853301ec40c425b90be0aa44284257800a21b442c42558562217a11fc0730f3507e60fc823e843f12e410f41d785d2075a129c02d12b9070e18781c2849b00444e2424385ca1faa120c2e513f508fe0f88348847b0ba422f423b85ce287a11cc273065908ce0ce839c819302e40644231820a0632089c113068908be156884e814f0bb4053403f928200fa10fc4b1094e21f2067c10f019d08761728365076a28e210cc2e51471085e172838e841f0b944ff8708841b0c4415f416d842e05b2105c2fd0c39061e4d082a0807f00fc03641758a1a05d410140198a1e00620b6c16d030d081e37286e70af21b620fbc4170a8a0aba052c24306da0ca405241f58a1e143414d41eb84d215244be41e98a92131c23a41db842e08641af4013859a004c02d41d989ae144a0ebc3650a7a266a0c9c44d0325075619382710712183430885a10bd6112c4b7870883a7183c2fd89e70715074613882e10705071e44d89290e11048e190812283870114211829e831b06340e187da838b0d9417489530a7a0ed44ee8632838701fc3ee403d862e00f20c9c2fd093e0e04506418d831a1f720c7c2e51079063620480730ea10626256865b0ad9061e126899682d30fec324847881f703ec4ca4163855228ea0b0c44d0616180a09ec18102c5012e0b0813d0b6a012c204806f0de50586376813d8cea012a058c3cf149102a62ab832280970ffc0c8813d0e2500d601a80a9016100d61ff80350152012c242819d145a0014387870d07221bb201ac3ff006a07640ea867b087a00bc0b4413d800a28b201ac0a903ee07ac0c78034826300bc40b403589da137c0ec81d502c2058c01a840a81530ffc05484850262061c399870f07d610244fb86750de61c042da81911376246c07f871f0e561cd437e4131899a13a426f81d903ae07540c981c7046226ec2a940a990ee0ffc27684df03b2075c0ea8131081602a40b1413183b2075c01a88f5015307140c9404b8322062409e80a9093213b426f81d903ae04c426488770e3e121438784111452) (ReplayFast.packedGroup 6 0x17c42d3804f082e0b2412889f70251034e0788851000a012c06940ef817203bc0a4400983220474444807f0322047414c807f001203cc179811d0322223448e84050215047603f8005053e001408e8474829b113411d411d800a04740048405000a00240c88903005e05e208ec0710f5500260c88009111200241a440938546098a004c07f0322024c00484130531002608e81910126220c034883f02160a6408387ed00a610a40ce82e906ca223438f87230e3a1c84313888b096a11340a68307001221fc1f383ef0622261431f8041064206c4088897704c2081428e852b07620fdc2aa85590b2a14e44f1827503b219ca0a6c2e906ca09cc18083e113c504760c880931445042e0c5840d0239024e002843f000a11d4209806906ca0b9c002819100e21eac3bd8177033a0fc4085814d0126001437980f101a727dc069414d8ef605dc0c5840d0f4a12bc3664093800a1dec1f8802702560d94173879f06020aa401c88c512ce057c2f385f1029a053c2f985a713ea28ec027833b067a02b410481b708520f844f98419064a18a40c785a3012506de0c5840d057e1b1a069c26907b60aec05a851b12fa0b24284854109f60e0413b80d282f3105c0c5840d0fce1b342578a2082d7242c0db81c2823b221c41f84af023905a647080f1026501361a786c9009a19f209bc3d901ea09a41c940e586220104513871b069a0d2c1a783df01ca04e208ec3eb02f1042e1838009894205dc0128009117e24ac53a863080d301a408e810b026e01cc3c4413780c20e441c140b5857602d41a388fc823b01a4085807d101d042e03f806881cb0ab41a585930a62081c1414069832201a2069c129021501a6442800506dd006e178801b107615bc01e806707ba0bd40b480d300fa221444e811d01ca1f4c06e8327015e03a434780690d1a0d5c33b411d94e61fd408089c70fa5040606c816b12ca05ba069c83b003600f44188823105a206c15889c3138e1efa00dc2f1107615bc1ee80d3077a006c01e8101023a04dc2ab830705ea271c0b486e90ce212a4431832d0f8904de1de803d11460d9401e89c70fae0374169845e823b0ef42b78851111612a412c855706a9040641d856f07ba034c1de801b007a040417a89c702d204742ab83070ce2265406a80e9074604dc3e883230fe504de13882e503aa074c3db861b0ca904760e0804b007a228c39d87d706ca03744d9845f05460aa41f2889708a201bc1a08a270f51040641d856f07ba034c1de801b007a222c4418557060e0bd44e381690f9a0374191869301d21fb2069c83b00362064178882106ca15bc1ee8067007a20a4183855705ea05a433882f5138a017401680d503aa1ef205bc0d5132901de1fd85650a660a0a00dc07f01f620ec2b7803d07ba0efc00d840900fa0ee42b7803d102a0bd42ab81690dd1006e1dc856f00360eec2ab86e906aa15ac08e864904a202dc34b831f026e04cc15d82b10dc1006e1dc86ed0ade01dc2ab86e90a1615ac4bd8565049e094426c84e50d2e0404069801b04510efe41d803d094e0efc20487b4877f129c1ddc07d07750cb606e832c877701cc3ba40778f3601dc40e43a394e60da43f9436f8f4601c443242d387ca0b4a1aac6e9023a1b62196c36503a90a6e1a0829a80d301a42bf85750d29028e0518a6d05410c7e2b5856503da1364291431d8f920f2a0b5c2e502d50a4e170846c83ef0c0c0fb422989ce08a2121c053048502c618680b083d7131c0f541f9861a07e20eac2e503a9057e015815e8417127c105422989c208a2121c271048505860288160848f16e412382d4845704cc40f42078a1614cc278831f063a0d72033c067040e08ac24a8822820304043cb881b01fe1fba080c2310ece04043ab41518dca054437341c3861e070c0c3c1f5030d019e0338909105508ae1de83b51041081e1e283c1077220b20f8c8c907762a320dcc9cb10a1061e4d089b9040500f646a803c82a315c4374413f811e007a05bc207016e1bac2c086dc816f15f42bd85770db502ae019808902a202da051c50f14f501d609f81ce80d31a442b9869280cf1f1c115403d80ea06e4033803d0f3e01d40dc8067107601a201ec1b900ce01d4393803d1076245442f406980de207a033c0fb05ea0dbc0338355129e1322033c0750146019c41d847480cf064441d80f900821b5417a836f061e113c1ff8293081e11dc190806900ce048c24481f10156061a149c0f905ea0dbc187838906e60e8a051c1c100960a4c051800d13890c5e03f84b680eb03ec03a40a780fe0cb203ac3a506aa118437c82f506de01d421684c880eb108403a877f056a029c230883b062d029e17a836f06c6271c23086f9107625d44f88293014e028c1f28539001a23c406a83be884320ec23086f9007a01d418bc07f00fa0c5a208c07f00e61de21dfc3bf00e61df21dfc2e100fa200420887b880eb01d41d2c07d107604ca1d1ca9b074a1084540839d8a9a13c2051c2f5089e0c4c14184bf13e2153405184210746282203ac4610df201d40c882f5089e0c4c141836306aa271c03f807d00e620ec4e28995001a03541ce84bb007a02544068807077e1eea25dc76d0eee1d9c3a083bf877e0902216c2f5089e0c4c14183730976284c21640a785ea113c189828306e612fc4ba8a13014d0e76151850680eb)))) (q (q (q (ReplayFast.packedGroup 6 0xb341e8808b062e063c00782af0626171c3a2897f0bce17cc4fa833b140605743aa400f856211342e3874512fe090c2f387550be60384087890513ea003c19d80590596280a045c3d1000a01cc15882df0f220d0c3aa808b129e029c2b683e90bde17ac1d786090162025413c895b01fa0b3c1358228811701cc00287910eaa0d9c02982b100960abc0bc844d093e090c0a78745014e015e18681d3011501364dd84090062013401e807300ae1eb4039807d08fe076401e82b105be070c0f385c7078e1d3202bc07300fa0ac416f8093013206f43b884ad07d215b42f785eb075e1824131876f00ae02c6256853d05260b0c235409980fa06f42418132812701cc03e81bd0ed9015e0d78776809b00c415882df009a01f403980570eea171c3a78265028e27dc3af405780e601f415880571236024c3a0876f076620cc1b0409380e6015c48d883b08260ac44fb82fd01261ec43ad815f0e95024e1d980930e9a20cc3ae409385fa113424f82630126181c4fc873e80af01cc03e82b105be246c02b82f500ba035441d87410266270c193897f061a1ddc2f684cb118e1154148405780fa01cc48d82fd0562015c3b987410266113424f89c312fe090c18687770bde063430f8377068602c42aa8481082a0a84006854e80af0ac404c841300ad026616f874d13861ecc1e3826f07a601dc3ae4057813203840878377019a003c02b409985620bf4226849f01260b7c138873f0ea6270c193897f07e20f443b085ef0bce17ac0b9826f075e182429c80f102920c640c9823701320e1432f409380a60d9c12181d107e21d0a03bc0e113b101360188077009a012c03987af012620ec3d6409380e6024c209877c8127127c22686f705620b7c1f888c50bde17ac1d7860908d60c6451f80f104ca14e41d8801100ba052411b856104460b4410989930405013617f82fd0f5d00c6049804d0062214c03e8923100d00c601880d3120601f4175813281a7024c02683910651032607a83cc817b0bcc15583890792115c19889c88127102402681910126248c0dc409380e61e5203bc07d00e61db2034c1ff14fd013e0cc862509790136026804f00d201f4313813280d3013c02681a105c201a4069884f10b609cc17c807d0266041c3f0805306ce0e9412b8859089a08e410588050bea18e41d8885514f229ac08b833b033e260c1d54069809a01f40b4404f834208bc3c0404d8342013403b804f00d2024c42a406994ba215c15a803d10b2047413186050bfe04a41b283b305f600f442c811d0e2a012c08381bb148e1f8403480c90f85013e03b804d0342013c049ca350251013e094885506ca0ecc42d83110082012c08389850c7e0c843f081111076095c42c8069089a1f0c1fb80ed0aae0254027826d09a205d41994077809a06843c0404d834208bc124804c80d30bec049404d862203e41bf804b009a0ae438d8a2704220e440f880bd05de00c431d8a33051e1004219843106960394156800900ee01a205ec2b9144e0d0438d841d062203e41b8823f066a12444c3812280d3087c0a8404d80d206b402081e500d20dfc0f880bd063a1344004856f07ba0adc38d8a270c7628cc3708425009902f601882ef062203e402582b7040e02f431d4069862201040188725020e0adc034423f85da114c4b4828a847712642588008845f06841c880ee845323743a2417985fe05e20d6c2b7035902f61768407017908264c388da840f0adc14640bd9322108a032c0bd00c906860c881a0840b19e44b2833e83cf1d7c01e875c83b31dcc01e877483ab253c0ea41ad8246289a0d0c1d9009606b420481a081270ecc31f80fd12b218842e0833b0c16024c51341a193ee20ec51f80f11236004402e82d10f32099417e82e1089a01cc378875703ce0d9c1118199032a086c0d088bb13be183420581490f3a0ec429e838a83cf1d5c06d874682470c4402083470686048a0ecc409047e06f40d641d5861e00540e9c2bb03e9070e0708466837b03c423341ad881206e200ac4c3083e0c3c4d184a3035600540d6824703be0b5416c8a30837301f40398766836f0d0c1c74135810600a41b380d908be1c2439a813511cd04de2b784c1026d06c617289ff0a09063e17c8a1682f30bf43c7417385ce28dc384417187d2083a0afc44d0485053e1f4844d03a104fe1cb81bd08e501a614e8171027d00260348009021504de00480690599042e4348a9f07220b32034c191009f013c004806902160014094c07d100d047603084ad04ae2974195410b8012013c03480ef80fa01cc3b2406990a2001423a404f872201a40048095009e012c077811d02161c5442980f30f0226140d881288217042c027411d80d2002404a80ef07b6013c02580f104d2142408e878104da15844a08984825318fc1368634823b09a4078804f07660d941ed82fb000a0ac42098145082203f446285e70bd617fc304839f04c6155425682c9014d03be02780ef021604dc429410b800a04dc0b940ef87b609a428480f1009e012c1d9810b0f0209b4077810703761f0c3f0825701b61a3a085c413000a013c1d9826901e2034c1ed810b059227f40a2825113ee079a085c2bf081a1f9c36f40d384aa08ba027c39110a200141ed80f104d2104c4fe8561028a02b402781b901a6096a027c83504d21e1401b8027118a) (ReplayFast.packedGroup 6 0xdac47f834303f202f408f403b811a024c1e8831301d60ac4038856d0592179c2f982950676280c52b803a81d70f44189836b11fe01c402580a4811b023408180eb0471040e037822281d717cc14a833b057e0344189836b07920cbc1d3806f037208a452581f907d212ac20684870dc502362f3806f0ada06e203ac075003a0d24189894f07a20234060807102f10306154897f0bce18942f982950676280c03881d104d6226c07e821b075203c4508408d80e20232049c173063202940c7408d80960b2416180a480eb023400e80c10382012c0e1832709860c4c4a785f907a20b1403a809303a605b40c9836701b614f40d840c1929e08e41898093860a0aa44bf85e70be621c40b1408d8382012c00e802704e200dc028808d063e253c0c782a900de088c0e181e7010601d40a38227118901d61e884c306260604469892f030a072403a82cf068a06a2046c0930039013603881bd0491007600e804d00e20922026c06f037a093a00ec9bb02060074156804d06e206ec15981c3018101361568371009a0db404680c186c207c2026c4c3064e0c7417d81d506ae06ac0f88347039a0a7c06d81810a7a06c40af401d80e2040c4dd804b003a013416481cb0566066c4fb81d0809b009c01b80c10ada0acc2f688c701d60c9c0cd81d7086a076407884c507b60132075c1c30271030618482e704e20ac41b281c3045e020c06d81050c56118c060401d820626ec02580270b320b0c164807f064e025429e81d7043a184415182550bd60c3c20f89a3003a1c242828a0f01d60f940ae84030365066e082826a827309c40f3808306d2116c0d3846701aa0312081c9bb00e204e408182a68273066c06582c68207012c0cd80cb058e0a8c15482390272040c11b4139861e107c507829b03ea130c1ab81ab03da077c1ee80bf08b2115c49285190272110a163c06f0636088a155c06f046d066e0378435046d03ae22d819b01d6125a153c2b300de06e211cc06f045508c6491824e80fb020c03e40a587a20bcc07980a503f1040e11c82c9076e040a01dc02905ce09c40288147031e0ac40f3803b054e2604041822780fa179a065c0cb04610896309848c83f30bcc15541cf893212cc004407f8ade01fa046c0e10382012c261826508e2073c02e82cb059e0b440468a1302fd05a63f3828d07d605a20dfc2c7024d03ae07585b8824f14f4255846a823f0dac18988ff145e0ea42b1848b03f2047a081c24909260742073c3f5037d032e07f81028137089423e80e705b2049c0cc8011011211f4439822701ce089416c83790346032c52c81990402026a1c1c06f05ad0e061f8849c86e301c411c436f80e2042a1a5c13706950d3603882d2802b253c00a413785ce0d32075c03d026d02f607580bc82030d9c080415782ae264a0fec2f50aa107e60fe81f883130b940c44139803204e21b0c2e5078d0d5e26184a286ab0ba40b0434d84e20c2c028844d06990d3e30a849c869b2934282423184620a72081c10303e10536250814c801f003c23a434b801e10f21a4c00f08b90d1e0078a72867f003c215433d801e109a152c00f05490cd60078a188663003c45a432d801e22c2195c00f0e650ca600787028647003c39b431f801e1cb218ec00f0e5d0c660078726862f003c4144301801e1cf217fc00f0e710bf6007873a85f7003c39842f9801e1c2a178c00f0de90bb600788ae85d7003c42442e1801e225216fc00f11510b5e007882685ab003c3ea42d3801e2142166c00f10d50b2600788628587003c38c42b9801e228215ac00f0e550ac6007889e855f003c45242ad801e227214fc00f11590a7600788228533003c43f4293801e220a148c00f11090a3e007888c851b003c443428b801e206213bc00f0f2509d600787cc84c7003c38f4261801e1c8a12dc00f0fad096600787d084af003c3ec4251801e1bfa127c00f0f79092600787c4848f003c4454241801e22aa11fc00f114508ee00788b68473003c4324237801e202a117c00f0fed08a6007882a8447003c410421f801e1fb2109c00f0f6d084600787588417003c3fc41ff801e1fea0f8c00f0fe9079e00787f283b3003c3fe41d3801e1fc20e8c00f0fc5072e00788668377003c45341b9801e20920d7c00f116506b600788968343003c3e74193801e21020c7c00f111d05e6007885e82e7003c394416d801e22620b4c00f107d057e007884482bb003c41a4151801e21320a7c00f1005051e0078842827f003c3e04135801e212a099c00f0e2104a600787488247003c3d4411d801e1daa08dc00f0f45045e00787a48223003c3bd40f5801e1e82077c00f0de50396007879e81a7003c3d340cd801e1eaa05bc00f0f090136137804c8163041431540a7864e04d204cc4c5027d024e17983d480ff1304004404588aa005c0228199133a262a007c07f001d022e218833280fb20e42cd40738b5e251a026c9d5081614240e5816d028900c604480b900662332007c031009a003c03980ef01f60012039c923001f013401882b1001e01f407783290266001431f82f501fa01cc0c6811b136e07c440787bb06ca02dc120407384d60b5a007c04d0062003c039887b0f0d003e0268031056209fc00780731076001416683830476098c30385e912fe23143a287e90821003e0268031056209fc039883b000a)) (q (ReplayFast.packedGroup 6 0x3c451f805d04ea004416889f7043e036c19a85150b8216b45308194808f01bc02381910515011e00a804700de013c22682e9009227dc0c6808301b60d9c00e830b00a209c4014832702c2168409b85b70bce053c04b870903ba0f941f4813d037101561e780728093246c19e404792360cf44fb80cb00de063406d808312b216fc2d985eb0046064414583270091011604e809f010e078200ec91b00e20054124801d02ba00bc02280e901e2074411b83670106241c2e289c502160d54138819105a50116497815c803b092400e899501e20aaa00ec15b002a042c4fb819103a20b4c1b383270695005603a801513ee07fa00ac075008a096c04180db008e090428a85c10b5a04141848015033e00dc031401580ea02640d6804504b6020c06d8047048214542e2830900aa00bc17e82ff00a2020400e801505de0adc1038182813301d40238241020a0c24022825b0106036c02a82730b56067c46a833105d218ac040c44b11d1011603a80450fd2015602a85c70101015603a813504b6036c04180550482041428a85bf0c4a17ac3068191048e1c2430b808f06f60fb41da8331062e0cb40f5823a80ab01d412d836700aa013c18b80ff12ae16fc2f5808f03220052047c3f10e11020603a804480e7146c266825e809f013c00f838280af0b941548286809f115417a801f138e27dc126819100ba066419e821b045a0f94037818d038e0a2a023c075003e01160378316803f007c138807500a201c402a830b008e00dc01380570d16092405281d1009e0c341a180db01060d9c17a806108aa011402d80c505420044073404f81060c9c172817904aa25b44bf82430296179c225804e80af01c4023801f07a201cc02b81d111c61e44070824902f20304165891c80af0154038804702161134185801f05ca09c41e8805106ce0af41aa85fd0b4218e42e285eb0c1a015c124832701b61c241218959071a0a8c12a80fd08d2106a02bc071008e042c00f805100aa1134172827106160d9c2fe85eb0ada072c15e85f500e6009c02583d10172015c0bc8255052a0a14143833b064a0f941ac835b088223da039c05500e2011c085844d003e0c2c02582e504e201440ae89f703a20d9c09b85fd064e17ac124856d01322312023c07300e2012c03a83d1008e0ca403bc0f104ca01740a28077029101ce038804b07a201cc0788265123601740a2814904a201de168811902ae277a039c01f07a20c9c014806581b6020c0788265028a052407e80ad0b75015600f807107a201d41668055035a171c12d82a9008e0d840ff4047821e038402380cf0142092c440405580ea01c4166801f00aa171c12d40558f2207fc02a832d05660d8202ac5e50a69007e1c8801502760bd4520844d05a20b3c16583d100ea00dc00f828d0936015407e810f043e02a414c8343074e155403882d300ca067c0ca8157002e05644d64065861601cc0314055875a151c2aa81f70531007e09d83d105960b3c089890100ea01941d483ad0a8e007c07080cf04960d34023c26f00ed007e14c8273067600dc00a82f51482113418582dd00a2018410f8367057a157c1aa85fd0bea18b42e2834d044229e420a82a3126e09d404780230106226c2ce814b0c3202040fd825d008e051402a801e8103023c17a8a4104c605fc101808106a2111c22284cd07ca127414740818436050402a808080cb04ec17a8a4104c60f4448080fd0232043c10f80a905320d0c15d80650fbd02a61b3801504e60d542e289590b8e09d2052c0e111e60e62050c0e1140e0e6204cc25500ae072a04ac3bd0151024e2688008811b068c0cb4015802a091a03ec0dd01b2084a03ac1910029013619b80a0802b246c00a401d84e20b9446c4015807a005400e8071037a0b4a00ec06f0515005600e82d5002a01d417682b3090a0c8c03782d7014a0ae4038810b0386013203ac2d506de253c1a98485064601bc16b80a503860ae4026c3610415005600e82d505be0e0c00a82ed06de0acc491804d0571005600e82d507060b7c1b78309090a0c8c13884c312460ae4172807505c20c3c20f8357002a077c105844b01b602c203ac92305720aa4026c19b0386082a00ec01d009a007419e403b85ce0894142401d80ea0074189803b00fa0d0c13d808d07a21e4425c8099017601c404981d106ce036c135817101fa14f413c80948127012c049836107a212e419481d913be03c420540bb92fe17b4463832705ce08bc1b380db04d60e3407e853d04f206ba04cc79107a20d0c1bf82a3056607d4283832b045e277c4d0836701b60d641af81db0672147c10a81af017614f43f3820e811b0d0c153806f037201c411b8435031a0d9c06d826b02e203f429e8279045101f600e80750076034403e83d1011a01c40bc81c306c2074a046c97f0bce17cc1898295067601c4501808d018225fc2f385f301260d8404c81d881270fa44bf85ef075e0b9c29e84ab024e0b0423280d508cd02361178361039501f64bf85e70be601bc0138271006e014411581b9052a01c419d8237011a01f40c6408d85ce0c9c4bf85ef075e17b446383e9011a179c2d4831306ee0e3c1d4822901fa049c50e844b033e1942046c3b1079e08a429e81be8077009c138803700a200ec046879101d60ac40f380710ada020c11382c8811b040c03083130792) (ReplayFast.packedGroup 6 0x11e400d85490601000e00a8007138e20ec01e82f50daa008400283e507fa0fcc00583150506000c1b9853912aa11e401a843909e2143c10081f3017e0d72005c5dd00160214013801305ca0d1c0c6824f04560a7406d8735064e00e4154845f0736258a002c03d000a021401381e908f614e42a6802f0bba00ac009834704560aa4016402f88ee00d401e8005010a0c54141836306e6002c009803b031a093c115841500a6036c181803905520a5c0c485f4804300f40028085004e0a8c01081e908ee11ec01a84370a721534017828306c600b41b9803b0017002c111403b810a004c172818d05f2093c1158053010613c4193827d029625b2016c005010a1774033802b002600b2017c08505ee0c54033802b00260d1c016c219064e093a015c22304b2079c1568095055d0086151843b08f214e42a4802105c6000e1f983fd07ca0d8c1b9833f00060ad418f81248007021400980028043021400d806703b2095c41982ae802b20ec4e380150daa001c17a80210622289c50589270505008617a803d000e235400280850016053c20481b9046e012c115400b801601ec20482c8800b08fc0028316802b1b5400382bf01f2010417a820d0506271c41d803d002a0dcc54d8343082a138c01089550c7a25e41ef806d03de13c41d0884709f20d6a010c2f5000e08341418363057e0a8c41d8085138e11dc24c88d30c7e03f401081470446096415881e707da255c0bd85c28043021400982e5029e14040dc401580820df427584dd09de028c29783e300d201b2003c001007a01ca001c05503190006000804f1076000402782f5139a064401540018006018c54e8007008e00540788000802b01d400a800300c6001c0c88079070e01dc017847f123a0b440a9899f126a059410d83e5038d00560c8800300c600bc03089030055001e0018063070e001c030800300c600bc51f819100e201dc03a846100f200440538021048a00641f283e900a20a8c00a8064800f000c52580628007009400180470322001c4fb8077003a0184491802a803b01d403c83f100220d9c05380db00e2007422f402b807601c2003c19100f2000c023802d119e018451f80f700be0b4403883f105ce09c402e807d013602340ab8077016603641b38045064a141400381b10bce012429c86250056099c11a806f04360f3c09688d68007000c03d807102ee0674078808700f2053454789a5012f004431880b90b920a02043c07b072201c2001c07b00e205dc03082f301e60f5c001805b91c201e2001c19d0942113413882e7029a08cc1928003019227940374059832201e202ac0db041d012e25285cc8077004c014c9bb00c1007e1548050802b04bc283401393ee002a002c085003e002c0428029002a001402882a91366004c0374005807a001447d800d01d2016200ac1ad05520054006805a8053002c007807300f626140d282cc802b01cc4d981e50481003e042803d002a00f40278085064e00a406e800f00ca0acc4d9803b00de06dc024400f80ba07540074043864e0b94041891f06ce05bc12281010b660aa4449836d078618440d680df09fe0e3200aca430009002e0058077081201ec0e8400b86ce0dfc005808505ca009c0108087012e02bc053839502de081412283e50b62136c2d983b107860a8c15986250bda184400a89590cae0e3407e821b0a72027c04c81fd01420704025864f00de0124283851b099a01540218448814300140278131011e018a04fc051081207f4002409980ca282c0dd4097810a007e00f8074810f0214193801f00210086154824500ea10240104085851601e403d840905a5020623081ce80030004152407d80020bc203cc00104ed01de000821080eb000409440738002048a038c001023901be000811a80cb000408b406380020442030c00101e9017600080ee80a30004072404f8002034a024c0010199011e00080b6806f157c14c402b80021894061821b106e0214091402180f6092200fc409000a007c4e3824e803f1024002807b138e092200ec3b100c90066000811b01a604a410882e9123100460008129064e09da005c07d03ce035c12c400180e226ec037804b0016000416482ad063e088c1e8807680170044000800b00de171c1114011919e002e4dd800100160644149400b8032008c01b89f70002079c0418369020a004403a823f089a0c24028827105ce18ac0b080d50b8a002c02e80c702960b444a44019800200641188258803304ac19e4015840207cc05f80188023000400880fb1076040a008c0010572248c1c14007869e1232000c0011076011a000c91b000e00440158001008e007416a804f064e0b7c4fb820b00ca0ec403c4011808e20ec00081911481001e02380011076104c1754001803a011c0e0804b002a0144174844d0002001c008827f123603c451f82650042007c024815f027e04cc24783270bce18344d5870903ae0a8c1f2816902a21f2c1ed83f910dd012600f804913ee0d1a024c011003a011c48d80f100ba0b441658001002a113417481c100960c2c02885a1026e18b42f383270702231412b82a3055202340ab826d030e068200fc01f008d004602385c700020ba40238015072209d400f829106ca05844fb85c508de087a003c413008d000613880150616011c0c8801f0522001c00080611236))) (q (q (ReplayFast.packedGroup 5 0x8c174853d0522004410f83b500a6036c020860d0c4a256444d80fd043600340028025002e000200cc01d0032006a020c2e9071500fe0148084804301ec0104031807a00c201dc91b04e9008601c8191004100e60018028806f00a4520403383220212007c00f012500c6007807e800326340004009801e0022017c03f000100b6383800080570c840004029921a0002013c3330001009648780008047041c0004021801e0b4a00fc00f09a500760da8000803701ac0004019822a000200ac3110001004e020800080230d1c156836903cd003e2048000801b18fc000400b930a00060148001001a03c4233800d000e002c0248001007a013c023807f010201940be839100f215b415983e90a2e17bc20a859f085e14442098065008e013c031818b081a067436b400d801a246c03a400d832201e40388001007a024419389f700ee006406e800108fe004c021894f00c9002e0058071001a009c012802300f2018c03a82ef01da2472006c00b00e200342098062801b002c03880f1000200f4027800d008e06740bb84b3001601c4003806f0a7a238403c83f10b2e254c04b81c4801b003403b800b00e2000401e804f14ae119c0c8806301da0072006c00b00e2038c02d800b00e2001c0378001007a013c13f800d0bda231c0eb8325002202e4129400d804e09fc0058071000200f402782e900ba15b4032800d00c6003c1f2801500ea00444bf894505460144321840302d50056000803d009e15b40328155004e002c03882e900ba01f405c8033009a192c1048325021204344a280ab00a1003e0068063000200f402782e90e120a240188074801b000401e804f0ada019401383f1011e1414462805700ea0c941518051011202e4321800d0139002e4fb8001007a013c095800b02ce01e4007806307e2009c07b83c30ade0ba41bf807701b208f430885eb12be015c0328051129e01bc1ee81210cfd003e54e800b878604ac000803d009e14f403a800b00ee0b6c03c800f003e085a005c3c302020162000c00100e5001e3f2800100e6001c02783d1002a27dc1c8807700f20d9c48d807501b6006c03282b302e209ac29e80fd0092002c09d401b8fca27dc03b8015123601d406d8391002201e40138367000e013c174800100e6078c4a7804900a214f44ff8944802b1f94014401385660912005c55d1101001601b82468007064400180fb05ea150c229847b07ca11e401e8007001613640028311050614dc045891680170c541ba400381f611540014005800e20ec4e386d50015000e00382f5002a000c07c89e10576289c38d8341083a001423b847b006a0e72002c431024a) (ReplayFast.packedGroup 2 0x4c00a80b5004e002c015817501e209b200bc9bb000200a41238307052600ec011821f01b600dc22682e904c2001c0048035053204ec13982cb0c56006407e80f1005e050a008c001000e000c00f8008801b0004003803d006200a41c8828e800b00e40194001800626ec0148191007e00dc01d8293000e)) (q (ReplayFast.packedGroup 1 0x4400f8191007e09a40054011804200a41488391053900360008009001a13040108228801f00b4007400b801a00440008007001200d41ed8391002e) (ReplayFast.packedGroup 0 0x1000e0012000c0030002003c0008009001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15653 : (runProg 6 (evenMask 217) (s15653,get4 s15653 0) p15653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h86 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s15653 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z7401,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1392 91),Z2581,Z3668⟩,⟨⟨(R u8 Z373 8),Z7737,(R u8 Z373 8),(R u8 Z373 8)⟩,Z1726,Z2827,Z5075⟩,⟨Z728,(R u37 Z1969 37),(R u121 Z2982 121),(R Z6262 u104 104)⟩,⟨Z1028,Z2332,Z3282,Z7108⟩⟩,⟨⟨⟨Z35,(R Z7462 u104 104),Z35,Z35⟩,(R (R Z1472 u21 21) u30 30),Z2632,Z3757⟩,⟨⟨Z510,(R Z7805 u104 104),Z510,Z510⟩,Z1817,Z2863,(R Z5321 u86 86)⟩,⟨Z772,(R u121 Z2106 121),(R u108 Z3098 108),(R Z6539 u104 104)⟩,⟨(R u85 Z1175 85),Z2412,Z3327,(R Z7146 u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7531 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1566 27),Z2693,Z3833⟩,⟨Z640,(R u37 Z1876 37),Z2890,Z5370⟩,⟨(R Z825 u72 72),(R u108 Z2198 108),(R u94 Z3188 94),Z7038⟩,⟨Z1201,Z2450,Z3446,(R Z7207 u104 104)⟩⟩,⟨⟨⟨Z300,Z7655,Z300,Z300⟩,Z1642,Z2753,Z4261⟩,⟨(R u70 Z699 70),(R u37 Z1907 37),(R u121 Z2935 121),Z5770⟩,⟨(R Z930 u86 86),(R u108 Z2275 108),Z3247,Z7067⟩,⟨(R u94 Z1345 94),(R u121 Z2529 121),Z3615,Z7333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7425,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z1397 27),Z2587,Z3691⟩,⟨⟨(R u65 Z437 65),(R Z7745 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1737,Z2839,Z5087⟩,⟨Z751,(R u37 Z1973 37),(R u121 (R u91 Z3029 91) 121),(R Z6318 u104 104)⟩,⟨Z1037,Z2351,Z3301,Z7113⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7466 u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1493 85),Z2647,Z3791⟩,⟨⟨(R u91 Z554 91),(R Z7809 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u4 Z1822 4),Z2868,Z5340⟩,⟨Z776,(R u108 Z2144 108),(R u57 Z3118 57),(R Z6572 u104 104)⟩,⟨Z1181,Z2430,Z3382,(R Z7150 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z7543 u104 104),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,(R u91 Z1591 91),Z2699,Z3860⟩,⟨Z656,(R u37 Z1888 37),Z2898,Z5399⟩,⟨(R Z829 u72 72),Z2214,(R u94 Z3199 94),(R Z7045 u104 104)⟩,⟨(R (R Z1250 u72 72) u86 86),(R u108 Z2462 108),Z3491,Z7235⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z7664 u104 104),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u94 Z1648 94),Z2764,Z4269⟩,⟨(R u94 (R u70 Z705 70) 94),(R u37 Z1913 37),(R u121 Z2941 121),Z5849⟩,⟨(R Z934 u86 86),(R u37 Z2291 37),Z3260,Z7073⟩,⟨(R u27 Z1363 27),Z2553,Z3633,Z7340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7430,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1422 91),Z2592,Z3745⟩,⟨⟨Z459,(R Z7771 u104 104),Z459,Z459⟩,Z1763,Z2855,Z5175⟩,⟨Z755,(R u101 Z1997 101),Z3052,(R Z6372 u104 104)⟩,⟨(R Z1041 u68 68),Z2377,Z3310,Z7117⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z7481,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u94 (R Z1548 u86 86) 94),Z2674,Z3813⟩,⟨⟨(R Z588 u44 44),(R Z7813 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u4 Z1831 4),Z2873,Z5350⟩,⟨Z781,(R u108 Z2155 108),(R u121 Z3142 121),(R Z6612 u104 104)⟩,⟨(R u85 Z1186 85),Z2435,Z3412,Z7164⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7644 u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1598 91),(R u101 Z2732 101),Z3868⟩,⟨(R Z669 u69 69),(R u101 Z1892 101),(R Z2908 u104 104),Z5416⟩,⟨(R u65 Z859 65),(R u108 Z2259 108),(R u94 Z3204 94),Z7053⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u108 Z2468 108),Z3564,(R Z7266 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z7675,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,(R u37 (R u1 Z1666 1) 37),Z2777,Z4669⟩,⟨(R u94 (R u70 Z711 70) 94),(R u101 Z1939 101),(R u121 Z2945 121),Z6132⟩,⟨(R u91 Z977 91),(R u101 Z2311 101),Z3265,Z7078⟩,⟨(R u91 Z1381 91),Z2560,Z3641,(R Z7362 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7445 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1429 91),Z2616,Z3750⟩,⟨⟨Z501,(R Z7775 u104 104),Z501,Z501⟩,Z1791,Z2859,(R Z5314 u86 86)⟩,⟨Z760,Z2032,(R u108 Z3092 108),(R Z6464 u104 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z2382,Z3316,Z7134⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7507,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u27 Z1554 27),Z2684,Z3820⟩,⟨⟨(R u108 Z604 108),Z7836,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1847,Z2879,Z5360⟩,⟨Z787,Z2168,Z3158,(R Z6622 u104 104)⟩,⟨(R u85 Z1190 85),Z2443,Z3437,Z7188⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),Z7649,(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,Z1626,(R u101 Z2740 101),Z3879⟩,⟨Z675,(R u101 Z1901 101),(R u121 Z2931 121),Z5734⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2271 108),Z3225,(R Z7060 u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2477,Z3593,(R Z7271 u104 104)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z7682,(R u8 Z363 8),(R u8 Z363 8)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2803 u86 86),Z4946⟩,⟨(R u70 Z715 70),(R u37 Z1959 37),(R u121 Z2974 121),Z6158⟩,⟨Z1002,(R u101 Z2320 101),Z3277,Z7083⟩,⟨(R u91 Z1385 91),Z2573,Z3661,(R Z7374 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7403 u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u91 Z1393 91),Z2582,Z3670⟩,⟨⟨(R u1 Z411 1),(R Z7742 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1733,Z2829,Z5076⟩,⟨Z733,(R u37 Z1970 37),(R u57 (R u27 Z3003 27) 57),(R Z6264 u104 104)⟩,⟨Z1030,Z2341,Z3292,Z7109⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7463 u104 104),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u94 (R u85 Z1475 85) 94),Z2639,Z3762⟩,⟨⟨Z511,(R Z7806 u104 104),Z511,Z511⟩,Z1818,Z2865,(R Z5324 u86 86)⟩,⟨Z773,Z2112,Z3100,(R Z6540 u104 104)⟩,⟨(R u85 Z1176 85),Z2420,Z3337,(R Z7147 u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7540 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1585 91),Z2694,Z3854⟩,⟨Z642,(R u37 Z1880 37),Z2892,Z5371⟩,⟨Z826,(R u108 Z2201 108),(R u94 Z3193 94),Z7039⟩,⟨Z1223,Z2451,Z3447,Z7228⟩⟩,⟨⟨⟨Z326,(R Z7661 u104 104),Z326,Z326⟩,(R u94 Z1644 94),Z2758,Z4263⟩,⟨(R u94 Z700 94),(R u37 Z1908 37),(R u121 Z2938 121),Z5775⟩,⟨(R Z931 u86 86),Z2276,Z3257,Z7068⟩,⟨Z1347,Z2537,Z3616,(R Z7335 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7426 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1398 27),Z2588,Z3692⟩,⟨⟨(R u65 Z441 65),(R Z7746 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1759,Z2843,Z5141⟩,⟨Z752,(R u37 Z1974 37),(R u121 (R u91 Z3038 91) 121),(R Z6320 u104 104)⟩,⟨(R Z1038 u68 68),Z2353,Z3304,Z7114⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7467 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1532 94),Z2656,Z3799⟩,⟨⟨(R u91 Z557 91),(R Z7810 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1824,Z2870,Z5341⟩,⟨Z777,(R u108 Z2145 108),(R u121 Z3132 121),(R Z6606 u104 104)⟩,⟨Z1182,Z2431,Z3384,(R Z7151 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R Z7544 u104 104),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,(R u91 Z1592 91),Z2700,Z3861⟩,⟨(R Z665 u69 69),(R u101 Z1889 101),Z2900,Z5400⟩,⟨Z830,(R u108 Z2250 108),(R u94 Z3200 94),Z7048⟩,⟨(R (R Z1251 u72 72) u86 86),Z2464,Z3495,Z7236⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z7665 u104 104),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1649,Z2774,Z4271⟩,⟨(R u70 Z706 70),(R u101 Z1936 101),(R u121 Z2942 121),Z5850⟩,⟨(R Z935 u86 86),(R u101 Z2304 101),Z3262,(R Z7074 u104 104)⟩,⟨(R u91 Z1378 91),Z2554,Z3635,Z7341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7431,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1423 91),Z2593,Z3746⟩,⟨⟨Z471,(R Z7772 u104 104),Z471,Z471⟩,Z1765,Z2856,Z5177⟩,⟨Z757,(R u101 Z1998 101),Z3074,Z6454⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2378,Z3311,(R Z7129 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7482,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 Z1549 94),Z2675,Z3814⟩,⟨⟨(R u108 Z595 108),(R Z7814 u104 104),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u4 Z1834 4),Z2874,Z5351⟩,⟨Z783,(R u108 Z2156 108),(R u121 Z3143 121),(R Z6614 u104 104)⟩,⟨(R u85 Z1187 85),Z2437,Z3415,Z7171⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7646,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1606,(R u101 Z2734 101),Z3873⟩,⟨(R Z670 u69 69),(R u101 Z1895 101),(R Z2909 u104 104),Z5417⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2260 108),Z3205,Z7054⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2471,Z3566,(R Z7267 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z7676,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,(R u37 (R u1 Z1672 1) 37),Z2779,Z4711⟩,⟨(R u70 Z712 70),(R u101 (R u70 Z1940 70) 101),(R u57 Z2947 57),(R Z6138 u104 104)⟩,⟨(R u91 Z979 91),(R u101 Z2313 101),Z3269,Z7079⟩,⟨(R u91 Z1382 91),Z2568,Z3642,(R Z7371 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7448,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,Z2621,Z3752⟩,⟨⟨Z506,Z7789,Z506,Z506⟩,Z1812,Z2860,(R Z5315 u86 86)⟩,⟨Z765,(R u121 Z2093 121),(R u108 Z3095 108),Z6486⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2389,Z3317,Z7135⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7508,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1560 27),Z2685,Z3822⟩,⟨(R u108 Z607 108),(R u108 Z1852 108),Z2886,Z5361⟩,⟨Z793,Z2170,Z3166,(R Z6624 u104 104)⟩,⟨Z1193,Z2444,Z3441,Z7190⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86),Z7650,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86)⟩,(R Z1629 u30 30),(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z678,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z5735⟩,⟨Z883,(R u108 Z2272 108),Z3234,Z7063⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u108 Z2480 108),Z3596,Z7295⟩⟩,⟨⟨⟨(R u8 (R u4 Z370 4) 8),Z7683,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2804 u86 86),Z5005⟩,⟨(R u94 (R u70 Z717 70) 94),(R u37 Z1960 37),(R u121 Z2977 121),Z6162⟩,⟨(R u4 Z1005 4),(R u101 Z2322 101),Z3278,(R Z7087 u104 104)⟩,⟨(R u91 Z1387 91),Z2577,Z3663,(R Z7375 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7407,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1394,Z2583,Z3689⟩,⟨⟨(R u1 Z417 1),(R Z7743 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1734,Z2830,Z5081⟩,⟨Z739,(R u37 Z1971 37),(R u57 (R u27 Z3012 27) 57),Z6302⟩,⟨Z1033,Z2345,Z3298,(R Z7110 u104 104)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7464 u104 104),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u94 (R u85 Z1481 85) 94),Z2642,Z3763⟩,⟨⟨(R u27 Z518 27),(R Z7807 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1819,Z2866,(R Z5325 u86 86)⟩,⟨Z774,Z2117,(R u57 Z3106 57),Z6558⟩,⟨(R u85 Z1177 85),Z2421,Z3341,(R Z7148 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7541 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1586 91),Z2697,Z3858⟩,⟨Z643,(R u37 Z1883 37),Z2894,Z5372⟩,⟨(R Z827 u72 72),(R u108 Z2203 108),(R u94 Z3194 94),Z7041⟩,⟨Z1234,Z2455,Z3449,(R Z7230 u104 104)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z7662 u104 104),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u94 Z1646 94),Z2760,Z4265⟩,⟨(R u70 Z702 70),(R u37 Z1910 37),(R u121 Z2939 121),Z5847⟩,⟨(R Z932 u86 86),(R u37 Z2278 37),Z3258,Z7070⟩,⟨(R u94 Z1350 94),Z2541,Z3620,Z7337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7428,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1401 27),Z2590,Z3742⟩,⟨⟨(R u65 Z443 65),(R Z7747 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1760,Z2853,Z5158⟩,⟨Z753,(R u101 Z1995 101),(R u121 (R u91 Z3040 91) 121),Z6362⟩,⟨(R Z1039 u68 68),Z2354,Z3305,Z7115⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z7474,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u94 Z1536 94),Z2670,Z3810⟩,⟨⟨Z565,(R Z7811 u104 104),Z565,Z565⟩,(R u4 Z1825 4),Z2871,Z5345⟩,⟨Z778,(R u108 Z2147 108),(R u121 Z3136 121),(R Z6608 u104 104)⟩,⟨Z1183,Z2432,Z3386,Z7160⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z7545 u104 104),(R u4 Z161 4),(R u4 Z161 4)⟩,(R u91 Z1596 91),(R u37 Z2703 37),Z3863⟩,⟨(R Z666 u69 69),(R u101 Z1890 101),Z2903,Z5404⟩,⟨(R u1 Z833 1),(R u108 Z2252 108),(R u94 Z3202 94),Z7050⟩,⟨(R Z1252 u72 72),Z2465,Z3496,(R Z7249 u104 104)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z7666 u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1651,Z2775,Z4301⟩,⟨(R u70 Z708 70),(R u101 Z1937 101),(R u121 Z2943 121),Z6110⟩,⟨(R u91 Z967 91),(R u101 Z2307 101),Z3263,Z7076⟩,⟨(R u91 Z1379 91),Z2557,Z3637,(R Z7354 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7432,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1424 91),Z2594,Z3747⟩,⟨⟨Z481,(R Z7773 u104 104),Z481,Z481⟩,Z1787,Z2857,Z5191⟩,⟨Z758,(R u101 Z1999 101),(R Z3076 u44 44),Z6456⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2379,Z3312,Z7131⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7504 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 (R Z1550 u86 86) 94),Z2677,Z3816⟩,⟨⟨(R u108 Z598 108),(R Z7815 u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u4 Z1837 4),Z2875,Z5352⟩,⟨Z784,(R u108 Z2157 108),(R u121 Z3144 121),(R Z6618 u104 104)⟩,⟨(R u85 Z1188 85),Z2438,Z3417,Z7176⟩⟩,⟨⟨⟨(R u70 Z291 70),Z7647,(R u70 Z291 70),(R u70 Z291 70)⟩,Z1614,(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨Z671,(R u101 Z1896 101),(R Z2911 u104 104),(R Z5494 u86 86)⟩,⟨(R u65 Z866 65),(R u108 Z2263 108),Z3211,Z7056⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u108 Z2473 108),Z3589,(R Z7269 u104 104)⟩⟩,⟨⟨⟨(R u8 Z361 8),Z7679,(R u8 Z361 8),(R u8 Z361 8)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2801 u86 86),Z4910⟩,⟨(R u94 Z713 94),(R u101 (R u70 Z1941 70) 101),(R u57 Z2950 57),(R Z6140 u104 104)⟩,⟨(R u91 Z980 91),(R u101 Z2316 101),Z3272,Z7080⟩,⟨(R u91 Z1383 91),Z2570,Z3644,(R Z7372 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7451,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1469 u21 21) u30 30),Z2623,Z3754⟩,⟨⟨Z507,(R Z7803 u104 104),Z507,Z507⟩,Z1813,Z2861,(R Z5316 u86 86)⟩,⟨Z768,(R u121 Z2096 121),Z3096,(R Z6537 u104 104)⟩,⟨Z1108,Z2404,Z3321,Z7136⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7510,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1564 27),Z2686,Z3823⟩,⟨(R u108 Z610 108),(R u108 Z1858 108),Z2887,Z5362⟩,⟨(R u8 Z797 8),Z2188,Z3172,(R Z6626 u104 104)⟩,⟨Z1194,Z2445,Z3443,(R Z7194 u104 104)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86),Z7651,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86)⟩,Z1640,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z684,Z1905,(R u121 Z2933 121),Z5736⟩,⟨Z906,(R u108 Z2273 108),Z3245,Z7065⟩,⟨Z1307,(R Z2485 u104 104),Z3613,(R Z7299 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z371 4) 8),Z7685,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2805 u86 86),Z5038⟩,⟨Z724,(R u37 Z1961 37),(R u121 Z2980 121),(R Z6202 u104 104)⟩,⟨(R u4 Z1008 4),Z2325,Z3279,Z7089⟩,⟨(R u91 Z1388 91),Z2578,Z3665,(R Z7376 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7424,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1395 27),Z2584,Z3690⟩,⟨⟨(R u65 Z434 65),(R Z7744 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1735,Z2834,Z5085⟩,⟨Z749,(R u37 Z1972 37),(R u57 (R u27 Z3014 27) 57),Z6304⟩,⟨(R Z1036 u68 68),Z2350,Z3299,Z7112⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7465 u104 104),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u94 Z1483 94),Z2644,Z3764⟩,⟨⟨(R u91 Z544 91),(R Z7808 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1821,Z2867,(R Z5326 u86 86)⟩,⟨Z775,Z2135,(R u57 Z3112 57),(R Z6570 u104 104)⟩,⟨(R u85 Z1178 85),Z2429,Z3359,(R Z7149 u104 104)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z7542 u104 104),(R Z139 u68 68),(R Z139 u68 68)⟩,(R u91 Z1590 91),Z2698,Z3859⟩,⟨Z644,(R u37 Z1885 37),Z2896,Z5376⟩,⟨(R Z828 u72 72),(R u108 Z2205 108),Z3196,Z7043⟩,⟨Z1236,(R Z2460 u44 44),Z3467,Z7233⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z7663 u104 104),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u94 Z1647 94),Z2762,Z4267⟩,⟨(R u94 Z703 94),(R u37 Z1911 37),(R u121 Z2940 121),Z5848⟩,⟨Z933,(R u37 Z2285 37),Z3259,Z7072⟩,⟨Z1357,Z2548,Z3632,Z7338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7429,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1403 27),Z2591,Z3743⟩,⟨⟨Z455,(R Z7770 u104 104),Z455,Z455⟩,Z1761,Z2854,Z5174⟩,⟨Z754,(R u101 Z1996 101),(R u121 (R u91 Z3041 91) 121),(R Z6370 u104 104)⟩,⟨(R Z1040 u68 68),Z2355,Z3308,Z7116⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7478,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u94 (R Z1547 u86 86) 94),Z2673,Z3811⟩,⟨⟨(R u4 Z576 4),(R Z7812 u104 104),(R u4 Z576 4),(R u4 Z576 4)⟩,(R u4 Z1828 4),Z2872,Z5349⟩,⟨Z780,(R u108 Z2154 108),(R u121 Z3137 121),(R Z6610 u104 104)⟩,⟨Z1184,Z2433,Z3388,Z7161⟩⟩,⟨⟨⟨(R u4 Z165 4),Z7643,(R u4 Z165 4),(R u4 Z165 4)⟩,(R u91 Z1597 91),(R u101 Z2729 101),Z3866⟩,⟨(R Z668 u69 69),(R u101 Z1891 101),(R Z2906 u104 104),Z5415⟩,⟨(R u1 Z840 1),(R u108 Z2253 108),(R u94 Z3203 94),Z7051⟩,⟨(R (R Z1253 u72 72) u86 86),(R u108 Z2467 108),Z3546,(R Z7257 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z7673,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,Z1652,Z2776,Z4303⟩,⟨(R u94 Z709 94),(R u101 (R u70 Z1938 70) 101),(R u121 Z2944 121),Z6122⟩,⟨(R u91 Z971 91),(R u101 Z2310 101),Z3264,Z7077⟩,⟨(R u91 Z1380 91),Z2559,Z3639,Z7357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7433,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1428 91),Z2600,Z3749⟩,⟨⟨Z484,(R Z7774 u104 104),Z484,Z484⟩,Z1788,Z2858,Z5294⟩,⟨Z759,(R u101 Z2000 101),(R Z3077 u44 44),(R Z6462 u104 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2381,Z3315,Z7132⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7506,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u94 (R Z1552 u86 86) 94),Z2679,Z3817⟩,⟨⟨Z603,(R Z7817 u104 104),Z603,Z603⟩,(R u108 Z1846 108),Z2876,Z5356⟩,⟨(R u8 Z785 8),(R u108 Z2159 108),(R u121 Z3150 121),(R Z6620 u104 104)⟩,⟨(R u85 Z1189 85),Z2439,Z3420,(R Z7180 u104 104)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z294 u69 69) 70) u72 72) u86 86),Z7648,(R (R (R u70 (R Z294 u69 69) 70) u72 72) u86 86),(R (R (R u70 (R Z294 u69 69) 70) u72 72) u86 86)⟩,Z1623,(R u101 Z2738 101),Z3875⟩,⟨Z672,(R u101 Z1899 101),(R u57 Z2929 57),(R Z5496 u86 86)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2265 108),Z3219,Z7058⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u108 Z2474 108),Z3591,(R Z7270 u104 104)⟩⟩,⟨⟨⟨(R u8 Z362 8),Z7680,(R u8 Z362 8),(R u8 Z362 8)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2802 u86 86),Z4914⟩,⟨(R u94 (R u70 Z714 70) 94),Z1958,(R u57 Z2953 57),Z6148⟩,⟨(R u4 Z1001 4),(R u101 Z2317 101),Z3275,Z7081⟩,⟨(R u91 Z1384 91),Z2571,Z3649,(R Z7373 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z7453 u104 104),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1470 u30 30),Z2626,Z3756⟩,⟨⟨Z508,(R Z7804 u104 104),Z508,Z508⟩,Z1814,Z2862,(R Z5320 u86 86)⟩,⟨Z771,(R u121 Z2102 121),(R u108 Z3097 108),(R Z6538 u104 104)⟩,⟨Z1148,Z2406,Z3326,(R Z7137 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7523 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1565 27),Z2692,Z3824⟩,⟨(R Z612 u68 68),(R (R Z1867 u68 68) u104 104),Z2889,Z5366⟩,⟨Z806,(R u108 Z2197 108),(R Z3181 u30 30),Z7037⟩,⟨Z1199,Z2449,Z3445,Z7197⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),(R Z7652 u104 104),(R (R u70 (R Z298 u69 69) 70) u86 86),(R (R u70 (R Z298 u69 69) 70) u86 86)⟩,Z1641,(R u101 (R u85 Z2746 85) 101),Z4153⟩,⟨Z698,(R u37 Z1906 37),(R u121 Z2934 121),Z5768⟩,⟨Z909,(R u108 Z2274 108),Z3246,Z7066⟩,⟨(R Z1330 u30 30),(R u121 Z2516 121),Z3614,(R Z7312 u104 104)⟩⟩,⟨⟨⟨(R u8 (R u4 Z372 4) 8),(R Z7733 u104 104),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,Z1712,Z2806,Z5066⟩,⟨Z726,(R u37 Z1962 37),(R u121 Z2981 121),(R Z6204 u104 104)⟩,⟨Z1022,Z2329,Z3281,Z7091⟩,⟨(R u91 Z1390 91),Z2579,Z3666,Z7399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15653 ok15653)
