import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s24411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117197971152999383048) (lf 57349) (lf 57349)) (node (lf 93696104730989123072213014) (lf 1062971565098647632) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504023779) (lf 3227973)) (node (node (lf 5838725143) (lf 990868890009681932) (lf 5838725143) (lf 5838725143)) (lf 12953575611) (lf 13503584176538181550126) (lf 16107307019)) (node (node (lf 10625756950164884652056) (lf 1153018270220419098) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1646729) (lf 16980599019) (lf 9297996777246626889772)) (node (node (lf 15906349229) (lf 8707709976285125509168) (lf 15906349229) (lf 15906349229)) (lf 6241869851) (lf 141304224751857) (lf 792721498770374688))) (node (node (node (lf 9740205152083657170948) (lf 6936696422425988169736) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12953526441) (lf 1108016365720846502) (lf 3539287)) (node (node (lf 10805780617) (lf 8191147079233580695564) (lf 10805780617) (lf 10805780617)) (lf 70922862567473) (lf 132507124990128) (lf 900812294115098664)) (node (node (lf 123708011454609) (lf 129749620490266) (lf 123708011454609) (lf 123708011454609)) (lf 15906480269) (lf 114852675792889672658288700) (lf 1080973874617188416)) (node (node (lf 1450159) (lf 8781641067768174051376) (lf 1450159) (lf 1450159)) (lf 12839492374438441811996) (lf 3424519) (lf 135801497845808))) (node (node (node (lf 112710479126669) (lf 846751502105542664) (lf 112710479126669) (lf 112710479126669)) (lf 68723839311931) (lf 15906726115) (lf 3178861)) (node (node (lf 51129505521677) (lf 9445615748240659480588) (lf 51129505521677) (lf 51129505521677)) (lf 141300197630113) (lf 8389566565) (lf 8264916047727113371672)) (node (node (lf 15503581351) (lf 9445525687243228184608) (lf 15503581351) (lf 15503581351)) (lf 14832804037) (lf 9445872513899808129212) (lf 1144046261780856928)) (node (node (lf 1369129474381430824) (lf 1062952873400860732) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 105785658228184424395685918) (lf 3277083) (lf 1112518862949941308))) (node (node (node (lf 10805715081) (lf 1152996279988125704) (lf 10805715081) (lf 10805715081)) (lf 106115557187741) (lf 139104127639781) (lf 3252619)) (node (node (lf 52229017165851) (lf 792721498568917018) (lf 52229017165851) (lf 52229017165851)) (lf 125358017413317) (lf 2040055) (lf 1080980469271134236)) (node (node (lf 128655344124076) (lf 1062937480238071840) (lf 128655344124076) (lf 128655344124076)) (lf 14430150809) (lf 9445881521099733975230) (lf 76971183071244)) (node (node (lf 483379) (lf 1071964470836330564) (lf 483379) (lf 483379)) (lf 70925010313249) (lf 3424567) (lf 135805658841168)))) (node (node (node (node (lf 548871) (lf 9445363544462503018504) (lf 548871) (lf 548871)) (node (lf 1564839) (lf 1153051255569743952) (lf 1564839) (lf 1564839)) (lf 1876069) (lf 3162443)) (node (node (lf 1261025489527685128) (lf 6493974566855176880140) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819325103) (lf 140203773485287) (lf 131951999082526)) (node (node (lf 88521357631633) (lf 999902477677985818) (lf 88521357631633) (lf 88521357631633)) (lf 647179) (lf 17114816731) (lf 1080987067414741036)) (node (node (lf 15906250925) (lf 8117450194722365145136) (lf 15906250925) (lf 15906250925)) (lf 16846135515) (lf 9482770506747171700960) (lf 87966299349024))) (node (node (node (lf 109961364504713) (lf 8191075019440519381000) (lf 109961364504713) (lf 109961364504713)) (lf 16711622825) (lf 6778593321) (lf 3277149)) (node (node (lf 10404368998033204142090) (lf 7231970430594467725324) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 96718788228421268288241696) (lf 958515) (lf 1008916277358231624)) (node (node (lf 8265006124671624741008) (lf 1062970465587003418) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7449862223) (lf 139105067049149) (lf 1144046259633373248)) (node (node (lf 16040468655) (lf 9445732861622180626480) (lf 16040468655) (lf 16040468655)) (lf 9298167940976811344076) (lf 3178765) (lf 1112518862144634928))) (node (node (node (lf 112161729937549) (lf 8781496930589865377800) (lf 112161729937549) (lf 112161729937549)) (lf 35738221977645) (lf 16846282987) (lf 3309933)) (node (node (lf 12684894365) (lf 1071933684510752780) (lf 12684894365) (lf 12684894365)) (lf 9445602264933327044768) (lf 16980582645) (lf 1135039057694261272)) (node (node (lf 3288670217) (lf 8191201133424225517600) (lf 3288670217) (lf 3288670217)) (lf 1745093) (lf 70927023726687) (lf 16576307226)) (node (node (lf 132503030849705) (lf 8707854098070271393852) (lf 132503030849705) (lf 132503030849705)) (lf 1144037465621479582) (lf 3178785) (lf 107760126132292))) (node (node (node (lf 97316510998665) (lf 9445723832432693313544) (lf 97316510998665) (lf 97316510998665)) (lf 106115557138589) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 10551960982613777399830) (lf 990879885126008858) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15436792008) (lf 2039929) (lf 1144046257217454108)) (node (node (lf 33538393350157) (lf 8707854082677108604960) (lf 33538393350157) (lf 33538393350157)) (lf 16711868569) (lf 70927023841401) (lf 1062926485860220940)) (node (node (lf 1387172460663054386) (lf 8781641078763290329156) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 15101321437) (lf 3440955) (lf 1071977664975962163)))) (node (node (node (node (lf 4630618117) (lf 882780298318921736) (lf 4630618117) (lf 4630618117)) (node (lf 3825639449) (lf 8781713149551467921500) (lf 3825639449) (lf 3825639449)) (lf 15369789637) (lf 3342667)) (node (node (lf 1261038684137005064) (lf 8117288045344570212364) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 17114325167) (lf 1144046262788374702) (lf 131954280783936)) (node (node (lf 123705863954585) (lf 107757508788250) (lf 123705863954585) (lf 123705863954585)) (lf 1925325) (lf 2072701) (lf 1080973873409228846)) (node (node (lf 12684992653) (lf 9445615768031868780592) (lf 12684992653) (lf 12684992653)) (lf 68725718605853) (lf 9482770504547611443392) (lf 1112511164489383968))) (node (node (node (lf 106507) (lf 7231916385199915925512) (lf 106507) (lf 106507)) (lf 94905178124558541550665754) (lf 1621351947657871400) (lf 3211615)) (node (node (lf 1286173) (lf 8707709956493916209164) (lf 1286173) (lf 1286173)) (lf 106115557171377) (lf 2056437) (lf 1117002668415320136)) (node (node (lf 15369412777) (lf 1071986461069115418) (lf 15369412777) (lf 15369412777)) (lf 184723389923400) (lf 141304224653501) (lf 1135039060915486792)) (node (node (lf 1958063) (lf 882808886426894396) (lf 1958063) (lf 1958063)) (lf 9298154428528259072156) (lf 3293453) (lf 1153057306105086000))) (node (node (node (lf 11678236816) (lf 8191237149027105013768) (lf 11678236816) (lf 11678236816)) (lf 68723839311901) (lf 1941613) (lf 3260783)) (node (node (lf 121508719763613) (lf 8781641047976964751372) (lf 121508719763613) (lf 121508719763613)) (lf 811075) (lf 16980549845) (lf 8264916049926136627228)) (node (node (lf 12416589993) (lf 882793493264105504) (lf 12416589993) (lf 12416589993)) (lf 16443482325) (lf 141304358985967) (lf 882780301741817864)) (node (node (lf 106114751766673) (lf 8781650081564498575420) (lf 106114751766673) (lf 106114751766673)) (lf 53332690051153) (lf 3359023) (lf 1112511166905303108))) (node (node (node (lf 1482909) (lf 8781713103371979554824) (lf 1482909) (lf 1482909)) (lf 7084401006900703232156) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 122058542678175) (lf 1153009474127265818) (lf 122058542678175) (lf 122058542678175)) (lf 1884374) (lf 17249018041) (lf 1135039058096914462)) (node (node (lf 1450157) (lf 8781650066171335786528) (lf 1450157) (lf 1450157)) (lf 16711950537) (lf 70926889394241) (lf 135800423710746)) (node (node (lf 1548469) (lf 9445732872617296904260) (lf 1548469) (lf 1548469)) (lf 15101321377) (lf 3326269) (lf 1071978764487606323)))) (node (node (node (node (lf 1122313) (lf 1062924286098096136) (lf 1122313) (lf 1122313)) (lf 8120639513) (lf 1099008066820260036) (lf 3293521)) (node (node (lf 12416393353) (lf 6936768482219049484300) (lf 12416393353) (lf 12416393353)) (lf 35738356162593) (lf 141303419363505) (lf 131956428505155)) (node (node (lf 88521223381137) (lf 1071964470836232218) (lf 88521223381137) (lf 88521223381137)) (lf 15906480325) (lf 70926889361469) (lf 1080987067951611956)) (node (node (lf 1433647) (lf 1071953475720052784) (lf 1433647) (lf 1433647)) (lf 12839492374438441861204) (lf 3318163) (lf 846773494955343920))) (node (node (node (lf 1206988890263601156) (lf 8707655911099364409352) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 137451705696443) (lf 7449976939) (lf 3514795)) (node (node (lf 33537051025421) (lf 8117450174931155845132) (lf 33537051025421) (lf 33537051025421)) (lf 141300197728433) (lf 137455464251618) (lf 138554572406908)) (node (node (lf 15302295720) (lf 8117360113933724549152) (lf 15302295720) (lf 15302295720)) (lf 1744981) (lf 139104127525053) (lf 1080987070233313366)) (node (node (lf 26941189365801) (lf 8781532987974186729532) (lf 26941189365801) (lf 26941189365801)) (lf 69825364418591) (lf 3490073) (lf 990895278289027123))) (node (node (node (lf 1425566) (lf 990866690986868744) (lf 1425566) (lf 1425566)) (lf 95509714830349899919687724) (lf 1639370194860933164) (lf 3359091)) (node (node (lf 121508719730829) (lf 9445732841830971326476) (lf 121508719730829) (lf 121508719730829)) (lf 11953868501719538221060) (lf 16443416757) (lf 1080966175619760156)) (node (node (lf 828759099802173576) (lf 8781532972581023940640) (lf 828759099802173576) (lf 828759099802173576)) (lf 1827031) (lf 140204578824415) (lf 135798813491208)) (node (node (lf 8855301943827497320616) (lf 9445804925813288452156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 53332689952801) (lf 3326257) (lf 135804450734160))) (node (node (node (lf 116560313417880) (lf 792710503452590092) (lf 116560313417880) (lf 116560313417880)) (lf 9298023808193998979228) (lf 69826438324271) (lf 3539327)) (node (node (lf 53328528793625) (lf 990888681219162138) (lf 53328528793625) (lf 53328528793625)) (lf 4899512329) (lf 8389615675) (lf 6862999537914772619308)) (node (node (lf 1548461) (lf 7231970450385677025328) (lf 1548461) (lf 1548461)) (lf 1117010369560772760) (lf 141304359002353) (lf 16576544794)) (node (node (lf 466967) (lf 999920069864292432) (lf 466967) (lf 466967)) (lf 141302345474209) (lf 3522881) (lf 6493884492663606050824))))) (node (node (node (node (node (lf 90117) (lf 8190984947447971807240) (lf 90117) (lf 90117)) (node (lf 1564857) (lf 1071978764487606352) (lf 1564857) (lf 1564857)) (lf 15772459235) (lf 3260741)) (node (node (lf 1253401) (lf 999876089398640652) (lf 1253401) (lf 1253401)) (lf 12953575599) (lf 140203907735783) (lf 16107307075)) (node (node (lf 10625756967207516225564) (lf 882808885621522458) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 13490495625) (lf 16980599003) (lf 1080969475228434476)) (node (node (lf 15906218125) (lf 8781496952580097933360) (lf 15906218125) (lf 15906218125)) (lf 8255168603) (lf 141304224686273) (lf 846764694902824992))) (node (node (node (lf 92919001391241) (lf 7231844327605877866504) (lf 92919001391241) (lf 92919001391241)) (lf 12953526425) (lf 6913040425) (lf 3178845)) (node (node (lf 12416458905) (lf 8707655913298387664908) (lf 12416458905) (lf 12416458905)) (lf 70922862567457) (lf 1153054011731837104) (lf 131952670801960)) (node (node (lf 7084274890716363292816) (lf 130849266335770) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1062970472097415308) (lf 141304224768221) (lf 1080987068756918336)) (node (node (lf 16040468655) (lf 9445723854422925869104) (lf 16040468655) (lf 16040468655)) (lf 139103322218709) (lf 3211529) (lf 990888681219186736))) (node (node (node (lf 112711552868493) (lf 8117414143935113560072) (lf 112711552868493) (lf 112711552868493)) (lf 33539064504365) (lf 16846266603) (lf 3195245)) (node (node (lf 51131384602653) (lf 990868890010124300) (lf 51131384602653) (lf 51131384602653)) (lf 7121298999747529801888) (lf 8389566517) (lf 9297933715856727310360)) (node (node (lf 126455515512999) (lf 7231970441589584003104) (lf 126455515512999) (lf 126455515512999)) (lf 16443482325) (lf 9335178535360133824700) (lf 1135043461646352504)) (node (node (lf 1369129474381414440) (lf 1071960072789819452) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 105785658223678075989245982) (lf 3326235) (lf 1071960072789655603))) (node (node (node (lf 11879456905) (lf 8191345235418162102280) (lf 11879456905) (lf 11879456905)) (lf 103916399665325) (lf 139104396091621) (lf 3375481)) (node (node (lf 52229017165847) (lf 846764694902669338) (lf 52229017165847) (lf 52229017165847)) (lf 125358554284229) (lf 2089207) (lf 1080987066340999196)) (node (node (lf 15704998060) (lf 1071944679627030560) (lf 15704998060) (lf 15704998060)) (lf 15101255881) (lf 9445881518900173848766) (lf 135799081926668)) (node (node (lf 417827) (lf 1153029265336959044) (lf 417827) (lf 417827)) (lf 70925010214945) (lf 3506487) (lf 999920071542030428)))) (node (node (node (node (lf 9518817198301903896580) (lf 720650709317664776) (lf 9518817198301903896580) (lf 9518817198301903896580)) (node (lf 2023615) (lf 8707863122861712195676) (lf 2023615) (lf 2023615)) (lf 7852630117) (lf 3195211)) (node (node (lf 1261038684137005078) (lf 6936696424625011425292) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12819325087) (lf 131407411994799) (lf 131952670171176)) (node (node (lf 106113677910173) (lf 1062952873400696858) (lf 106113677910173) (lf 106113677910173)) (lf 876635) (lf 17114816699) (lf 1080989266438029356)) (node (node (lf 103915728511117) (lf 8191237171017337569328) (lf 103915728511117) (lf 103915728511117)) (lf 16846151899) (lf 9482770506747171700928) (lf 135800424103968))) (node (node (node (lf 109962438246537) (lf 8707583853505326350344) (lf 109962438246537) (lf 109962438246537)) (lf 9150449853405299277976) (lf 8120770601) (lf 3293533)) (node (node (lf 85232590957989897477251082) (lf 846753701128798220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 106115691421857) (lf 1007667) (lf 1026930675867746376)) (node (node (lf 8265006124671490523280) (lf 1071977664975962138) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 53331750412361) (lf 141304224719069) (lf 1080987069293789256)) (node (node (lf 1433767) (lf 8781713125362212110384) (lf 1433767) (lf 1433767)) (lf 8265136760400524181660) (lf 3195149) (lf 1071953475719815216))) (node (node (node (lf 918828892453732493) (lf 9445579717244617195528) (lf 918828892453732493) (lf 918828892453732493)) (lf 68723839311925) (lf 1958123) (lf 3342701)) (node (node (lf 14832378013) (lf 1152998479011381260) (lf 14832378013) (lf 14832378013)) (lf 9445602263833815416992) (lf 16712114405) (lf 1144046256949018648)) (node (node (lf 11879653543) (lf 8707709967489032486944) (lf 11879653543) (lf 11879653543)) (lf 2007253) (lf 70927023726655) (lf 16576544819)) (node (node (lf 106114751783057) (lf 8781641074365243818044) (lf 106114751783057) (lf 106114751783057)) (lf 1144037465621446814) (lf 3211553) (lf 135802840023108))) (node (node (node (lf 792721505079361672) (lf 8707863076682223829000) (lf 792721505079361672) (lf 792721505079361672)) (lf 106115557073053) (lf 9298240007368016167084) (lf 3187075)) (node (node (lf 12819112095) (lf 999887084514967578) (lf 12819112095) (lf 12819112095)) (lf 1753288) (lf 13872528070710259515448) (lf 1080958479172468766)) (node (node (lf 59927477755949) (lf 8781641058972081029152) (lf 59927477755949) (lf 59927477755949)) (lf 15101239497) (lf 70927023841345) (lf 1112518859728715788)) (node (node (lf 12685090997) (lf 9445723865418042146884) (lf 12685090997) (lf 12685090997)) (lf 141302345490653) (lf 3522875) (lf 1062971565098647603)))) (node (node (node (node (lf 1543577607) (lf 74772159610888) (lf 1543577607) (lf 1543577607)) (node (lf 4362543145) (lf 8781713150650979549278) (lf 4362543145) (lf 4362543145)) (lf 16443613413) (lf 3178833)) (node (node (lf 10805780617) (lf 8191075021639542636556) (lf 10805780617) (lf 10805780617)) (lf 17114325151) (lf 1144045712696983726) (lf 131954817695755)) (node (node (lf 106113677910161) (lf 990899676335603738) (lf 106113677910161) (lf 106113677910161)) (lf 1925339) (lf 68727732019293) (lf 7084387492795500675124)) (node (node (lf 15906349229) (lf 990888681219424304) (lf 15906349229) (lf 15906349229)) (lf 68725987057749) (lf 9482761497348356702400) (lf 1112518861070893088))) (node (node (node (lf 221195) (lf 792708306576998408) (lf 221195) (lf 221195)) (lf 12819341499) (lf 1621361843396739112) (lf 3277151)) (node (node (lf 18143888236557) (lf 8781496932788888633356) (lf 18143888236557) (lf 18143888236557)) (lf 106115557171361) (lf 2007267) (lf 131956428898400)) (node (node (lf 15369412781) (lf 6936768493214165762080) (lf 15369412781) (lf 15369412781)) (lf 184724396580942) (lf 141304224522429) (lf 1144046260170244168)) (node (node (lf 16040452263) (lf 8117450201319434911804) (lf 16040452263) (lf 16040452263)) (lf 9298167940976408625308) (lf 3326221) (lf 103359462211635))) (node (node (node (lf 1294480) (lf 8707745983091911983112) (lf 1294480) (lf 1294480)) (lf 68723570810925) (lf 68726792478821) (lf 3285391)) (node (node (lf 12684861581) (lf 9445723834631716569100) (lf 12684861581) (lf 12684861581)) (lf 1613893) (lf 16980549813) (lf 1080958479038251036)) (node (node (lf 11879653513) (lf 8117450185926272122912) (lf 11879653513) (lf 11879653513)) (lf 16443416773) (lf 141304358887647) (lf 1112496869227397128)) (node (node (lf 132503030833297) (lf 9445732868219250393148) (lf 132503030833297) (lf 132503030833297)) (lf 70925010329693) (lf 3178801) (lf 1112518863486812228))) (node (node (node (lf 1745053) (lf 9445795890026731372552) (lf 1745053) (lf 1745053)) (lf 9298023808194401697964) (lf 9298240007367613317292) (lf 3539325)) (node (node (lf 1318945) (lf 846773490995822618) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 1153058410315284664) (lf 1080969474959999016)) (node (node (lf 12685025453) (lf 9445732852826087604256) (lf 12685025453) (lf 12685025453)) (lf 15101141145) (lf 14167680482238421467232) (lf 96760446189594)) (node (node (lf 16443220149) (lf 8781713136357328388164) (lf 16443220149) (lf 16443220149)) (lf 141302345490593) (lf 3350935) (lf 1071978765091717214)))) (node (node (node (node (lf 40134926082057) (lf 1071931485487054856) (lf 40134926082057) (lf 40134926082057)) (lf 12953526453) (lf 1892455) (lf 3342673)) (node (node (lf 1253513) (lf 7231916387398939181068) (lf 1253513) (lf 1253513)) (lf 70922862583841) (lf 141303419347121) (lf 131951597060120)) (node (node (lf 106113677893777) (lf 1153029265336860698) (lf 106113677893777) (lf 106113677893777)) (lf 13758931085) (lf 68727329366109) (lf 1144046258828066868)) (node (node (lf 61026184060967) (lf 1153018270220681264) (lf 61026184060967) (lf 61026184060967)) (lf 12839366271999406669852) (lf 3514795) (lf 1112492473865175088))) (node (node (node (lf 1206988891270258698) (lf 8781442887394336833544) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1548349) (lf 7449960547) (lf 3539297)) (node (node (lf 51129237069837) (lf 8191237151226128269324) (lf 51129237069837) (lf 51129237069837)) (lf 141300197728417) (lf 2007157) (lf 139654084034686)) (node (node (lf 15302295724) (lf 8191147090228696973344) (lf 15302295724) (lf 15302295724)) (lf 51132995625029) (lf 9445872513900345131228) (lf 1080990369439334496)) (node (node (lf 35737416622125) (lf 9445615774628938547260) (lf 35737416622125) (lf 35737416622125)) (lf 105785658228184424664186958) (lf 3522841) (lf 999902477677985843))) (node (node (node (lf 9731940489) (lf 999873890375827464) (lf 9731940489) (lf 9731940489)) (lf 95509714830349899919622172) (lf 1639378441399517228) (lf 3391859)) (node (node (lf 990895282853224588) (lf 8781713105571002810380) (lf 990895282853224588) (lf 990895282853224588)) (lf 11953940559313576148996) (lf 991351) (lf 8265006121918684200988)) (node (node (lf 12550791341) (lf 9445615759235775758368) (lf 12550791341) (lf 12550791341)) (lf 15101255893) (lf 140204578824383) (lf 1112519958971924488)) (node (node (lf 8855301943827497320592) (lf 990899676335702084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 70925010329633) (lf 3375413) (lf 122052099571763))) (node (node (node (lf 2080579607) (lf 846753699786342412) (lf 2080579607) (lf 2080579607)) (lf 4362592303) (lf 13503584176538450182222) (lf 3211649)) (node (node (lf 35736342732825) (lf 999895880608120858) (lf 35736342732825) (lf 35736342732825)) (lf 5436416009) (lf 8523833451) (lf 7084360466799689891884)) (node (node (lf 1417357) (lf 846773492338098224) (lf 1417357) (lf 1417357)) (lf 1117015867118911640) (lf 141304359002305) (lf 120952453488666)) (node (node (lf 516147) (lf 1062970465587003472) (lf 516147) (lf 516147)) (lf 17248821409) (lf 3547567) (lf 6936606350433440595976))))) (node (node (node (node (node (lf 548869) (lf 8707493781512778776584) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 1153043558988234832) (lf 1515687) (lf 1515687)) (lf 15772475619) (lf 3293509)) (node (node (lf 18143619768329) (lf 1062926485121351692) (lf 18143619768329) (lf 18143619768329)) (lf 12953575583) (lf 132507192058031) (lf 131951596429336)) (node (node (lf 10625756967207516209176) (lf 103359462211610) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 745551) (lf 16980598971) (lf 9298023798844391161900)) (node (node (lf 12685025453) (lf 9445579739234849751088) (lf 12685025453) (lf 12685025453)) (lf 6376087579) (lf 141303956250849) (lf 1112492472791433248))) (node (node (node (lf 110512261177481) (lf 720650712538939400) (lf 110512261177481) (lf 110512261177481)) (lf 16711688377) (lf 8121016361) (lf 3195229)) (node (node (lf 12416393353) (lf 8781442889593360089100) (lf 12416393353) (lf 12416393353)) (lf 70922862469153) (lf 140753663541424) (lf 131952939237420)) (node (node (lf 8264866511433774596240) (lf 140746078945306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 6376005711) (lf 141304224768189) (lf 1117024661869101120)) (node (node (lf 11879702695) (lf 8707863098672456384560) (lf 11879702695) (lf 11879702695)) (lf 139103322218653) (lf 3227913) (lf 1112510066051481648))) (node (node (node (lf 94568470151309) (lf 8191201120230085984264) (lf 94568470151309) (lf 94568470151309)) (lf 68723570860085) (lf 1941739) (lf 3244397)) (node (node (lf 51131384569869) (lf 999876089399083020) (lf 51131384569869) (lf 51131384569869)) (lf 9445602264933595545776) (lf 7852564565) (lf 1080973871932833816)) (node (node (lf 1384489) (lf 846764696245076000) (lf 1384489) (lf 1384489)) (lf 1810645) (lf 9445872510601273245884) (lf 1144050660901109880)) (node (node (lf 97318524526737) (lf 1153024867290447932) (lf 97318524526737) (lf 97318524526737)) (lf 1144037465621479638) (lf 3408159) (lf 1153057306910392380))) (node (node (node (lf 11879587985) (lf 8707854069482969071624) (lf 11879587985) (lf 11879587985)) (lf 139100906021045) (lf 139104127590605) (lf 3424633)) (node (node (lf 52231030431771) (lf 882793492458504218) (lf 52231030431771) (lf 52231030431771)) (lf 125358554316997) (lf 2023655) (lf 1117024659453181980)) (node (node (lf 15704998062) (lf 1153009474127659040) (lf 15704998062) (lf 15704998062)) (lf 16711950551) (lf 9408965512754617893054) (lf 1112511163147206668)) (node (node (lf 1482805) (lf 8191345268403510935620) (lf 1482805) (lf 1482805)) (lf 12987084341976450695200) (lf 3522871) (lf 1112511168515915868)))) (node (node (node (node (lf 872488965) (lf 792708304429334536) (lf 872488965) (lf 872488965)) (node (lf 135252682408102) (lf 8781650099156684619868) (lf 135252682408102) (lf 135252682408102)) (lf 7315693637) (lf 3260747)) (node (node (lf 1261038683667218440) (lf 7231844329804901122060) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 17114325179) (lf 140203773452463) (lf 131952938418187)) (node (node (lf 123705863954589) (lf 1071960072789655578) (lf 123705863954589) (lf 123705863954589)) (lf 12175328519692063621130) (lf 16846119099) (lf 1135039059036438572)) (node (node (lf 130304812916909) (lf 8707746005082144538672) (lf 130304812916909) (lf 130304812916909)) (lf 137453853442267) (lf 9482770506747171569856) (lf 990879885126164512))) (node (node (node (lf 109962438312073) (lf 8781370829800298774536) (lf 109962438312073) (lf 109962438312073)) (lf 1531963) (lf 1621361843396968520) (lf 3342685)) (node (node (lf 10404369013426366930954) (lf 8117414146134136815628) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 106115691323553) (lf 111830139851395718072385586) (lf 1035937875122503752)) (node (node (lf 12148121769) (lf 1062971565098647578) (lf 12148121769) (lf 12148121769)) (lf 1513262256791076936) (lf 141304224719037) (lf 1080989268317077576)) (node (node (lf 1564847) (lf 9445795912016963928112) (lf 1564847) (lf 1564847)) (lf 9298167940976811344028) (lf 3244301) (lf 1112519961656279088))) (node (node (node (lf 112161730035853) (lf 882780299124572168) (lf 112161730035853) (lf 112161730035853)) (lf 35738221912093) (lf 1925347) (lf 3162479)) (node (node (lf 103914654638221) (lf 8191345237617185357836) (lf 103914654638221) (lf 103914654638221)) (lf 565315) (lf 16712114357) (lf 8264852999531353325596)) (node (node (lf 11342766217) (lf 8781496943784004911136) (lf 11342766217) (lf 11342766217)) (lf 134705007206597) (lf 115457138711704186634747966) (lf 135798813048840)) (node (node (lf 132503030849681) (lf 9445723861019995635772) (lf 132503030849681) (lf 132503030849681)) (lf 1144036915530088606) (lf 3277089) (lf 999906875724562483))) (node (node (node (lf 1286297) (lf 8781650052977196253192) (lf 1286297) (lf 1286297)) (lf 139101174472861) (lf 8855504637150434525356) (lf 3219847)) (node (node (lf 14966595743) (lf 1062937480237678618) (lf 14966595743) (lf 14966595743)) (lf 1884360) (lf 17249018101) (lf 1080973872335487006)) (node (node (lf 59926672416781) (lf 9445723845626832846880) (lf 59926672416781) (lf 59926672416781)) (lf 16711852233) (lf 70927023808577) (lf 87964353036314)) (node (node (lf 12685090997) (lf 8707863109667572662340) (lf 12685090997) (lf 12685090997)) (lf 123710025212065) (lf 3277117) (lf 1062971565836959838)))) (node (node (node (node (lf 2617319431) (lf 990866690986426376) (lf 2617319431) (lf 2617319431)) (node (lf 4362543129) (lf 9445795937305731367006) (lf 4362543129) (lf 4362543129)) (lf 15906676933) (lf 3211601)) (node (node (lf 12416458905) (lf 8707583855704349605900) (lf 12416458905) (lf 12416458905)) (lf 1581121) (lf 141303419363565) (lf 131954817695811)) (node (node (lf 123705863954577) (lf 999906875724562458) (lf 123705863954577) (lf 123705863954577)) (lf 15705260236) (lf 70926889492573) (lf 9297996781644673400884)) (node (node (lf 15906218125) (lf 999895880608383024) (lf 15906218125) (lf 15906218125)) (lf 68725987057693) (lf 3227907) (lf 1112519960582537248))) (node (node (node (lf 1155085) (lf 8117360100739585015816) (lf 1155085) (lf 1155085)) (lf 16845873339) (lf 1621361843262521384) (lf 3318163)) (node (node (lf 33537319477275) (lf 9445579719443640451084) (lf 33537319477275) (lf 33537319477275)) (lf 141300197728441) (lf 2056439) (lf 131956697333860)) (node (node (lf 12081004712) (lf 7231916398394055458848) (lf 12081004712) (lf 12081004712)) (lf 184724396580936) (lf 139104664527069) (lf 1080987070099095636)) (node (node (lf 16040583343) (lf 8191237177614407335996) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3375385) (lf 103362079621180))) (node (node (node (lf 1425552) (lf 8781532959386884407304) (lf 1425552) (lf 1425552)) (lf 68723570745373) (lf 68726792478765) (lf 3309935)) (node (node (lf 14832345229) (lf 8707863078881247084556) (lf 14832345229) (lf 14832345229)) (lf 55531042054213) (lf 16443547861) (lf 8264925057125391384604)) (node (node (lf 12416524425) (lf 8191237162221244547104) (lf 12416524425) (lf 12416524425)) (lf 1761367) (lf 141304358887615) (lf 74772159815688)) (node (node (lf 132503030800529) (lf 8781713131959281877052) (lf 132503030800529) (lf 132503030800529)) (lf 53332690051105) (lf 3211569) (lf 1112519962998456388))) (node (node (node (lf 1745077) (lf 9445804897225986129928) (lf 1745077) (lf 1745077)) (lf 9298023808194401697948) (lf 1957999) (lf 3383707)) (node (node (lf 18144022470681) (lf 882802288551657498) (lf 18144022470681) (lf 18144022470681)) (lf 5436416069) (lf 2056315) (lf 1080973873006575656)) (node (node (lf 11879686285) (lf 8781713116566119088160) (lf 11879686285) (lf 11879686285)) (lf 1008923978503880856) (lf 14167680482238421270592) (lf 103358119960602)) (node (node (lf 2007221) (lf 9445795923012080205892) (lf 2007221) (lf 2007221)) (lf 17248821469) (lf 3375425) (lf 630578716367486984)))) (node (node (node (node (lf 9740205152082650513412) (lf 1152996279987683336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12416622761) (lf 16040911075) (lf 3490133)) (node (node (lf 1515673) (lf 792710505600253964) (lf 1515673) (lf 1515673)) (lf 35738222010417) (lf 140753663541484) (lf 954848892573876252)) (node (node (lf 123705863938193) (lf 120952453726234) (lf 123705863938193) (lf 123705863938193)) (lf 15906611405) (lf 68726792364093) (lf 9298023806540972556346)) (node (node (lf 11142328850567662002214) (lf 8191345257408394657840) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 12839492374438441861148) (lf 3358983) (lf 1112496871911751728))) (node (node (node (lf 9887652997285959254020) (lf 9445525674049088651272) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 35738222026805) (lf 8255299691) (lf 3211625)) (node (node (lf 51131384569883) (lf 8707745985290935238668) (lf 51131384569883) (lf 51131384569883)) (lf 106115288670369) (lf 8121131109) (lf 1144052853481914492)) (node (node (lf 11745435815) (lf 8707655924293503942688) (lf 11745435815) (lf 11745435815)) (lf 64327672045637) (lf 9445872513900345131196) (lf 1117024664016584800)) (node (node (lf 1369121227842879528) (lf 990895278289190972) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 105784551419033653416149022) (lf 3162395) (lf 999902479355985980))) (node (node (node (lf 10805715085) (lf 1062924286098538504) (lf 10805715085) (lf 10805715085)) (lf 95509714816837451367415836) (lf 1639378441399468076) (lf 3506547)) (node (node (lf 1302559) (lf 9445795892225754628108) (lf 1302559) (lf 1302559)) (lf 11953940565910645915652) (lf 1040503) (lf 1080969474154692636)) (node (node (lf 12483674284) (lf 990879885126402080) (lf 12483674284) (lf 12483674284)) (lf 14430150857) (lf 9445881521099734106334) (lf 1112485874379390988)) (node (node (lf 8855301943827363070096) (lf 999906875724660804) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 70925010313297) (lf 3391797) (lf 135804584968272))) (node (node (node (lf 1677910023) (lf 882782497342177292) (lf 1677910023) (lf 1677910023)) (lf 8523358271) (lf 13503516619794991923246) (lf 3309953)) (node (node (lf 53330676293657) (lf 1062946276330831898) (lf 53330676293657) (lf 53330676293657)) (lf 1646789) (lf 8523833403) (lf 9297969755648862617644)) (node (node (lf 1941677) (lf 8117414165925346115632) (lf 1941677) (lf 1941677)) (lf 1794139) (lf 141304358969585) (lf 130849266098202)) (node (node (lf 417831) (lf 1071977664975962192) (lf 417831) (lf 417831)) (lf 1153045214564941984) (lf 3178821) (lf 7231754255613330292744))))) (node (node (node (node (node (lf 90119) (lf 8781280757807751200776) (lf 90119) (lf 90119)) (node (lf 2023609) (lf 1071986461069115472) (lf 2023609) (lf 2023609)) (lf 128658297356515) (lf 3342661)) (node (node (lf 31338296188937) (lf 1071933684510310412) (lf 31338296188937) (lf 31338296188937)) (lf 17114341567) (lf 140203907735727) (lf 131951864864796)) (node (node (lf 88521357631641) (lf 990895278289027098) (lf 88521357631641) (lf 88521357631641)) (lf 876623) (lf 17114816747) (lf 1080973873275011116)) (node (node (lf 11879686285) (lf 882802289357127728) (lf 11879686285) (lf 11879686285)) (lf 14967087323) (lf 141303419248833) (lf 1112496870838009888))) (node (node (node (lf 92369178460297) (lf 8117288043145546956808) (lf 92369178460297) (lf 92369178460297)) (lf 12416524441) (lf 8120999977) (lf 3244381)) (node (node (lf 10404224882845128286218) (lf 9445525676248111906828) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 96718788228421268288241712) (lf 140753663525040) (lf 131954281414720)) (node (node (lf 8265006124671624773784) (lf 999920069864292378) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449747535) (lf 139105067180253) (lf 1135039060378615872)) (node (node (lf 12819243183) (lf 8781650074967428808752) (lf 12819243183) (lf 12819243183)) (lf 139103053717709) (lf 3326217) (lf 999895880608145456))) (node (node (node (lf 112160656195725) (lf 8707709954294892953608) (lf 112160656195725) (lf 112160656195725)) (lf 68723570860077) (lf 16040943843) (lf 3260781)) (node (node (lf 10805813389) (lf 1062926485121794060) (lf 10805813389) (lf 10805813389)) (lf 9445602264933595480224) (lf 7852433461) (lf 1080987066072563736)) (node (node (lf 2751782921) (lf 8117414157129253093408) (lf 2751782921) (lf 2751782921)) (lf 16443416773) (lf 2089087) (lf 1144052859924365436)) (node (node (lf 97318524493969) (lf 8191345264005464424508) (lf 97318524493969) (lf 97318524493969)) (lf 1008928926708973726) (lf 3440927) (lf 107757508788275))) (node (node (node (lf 88520417976457) (lf 8781641045777941495816) (lf 88520417976457) (lf 88520417976457)) (lf 139100906021021) (lf 139104127590573) (lf 3449251)) (node (node (lf 10551960982613844549654) (lf 87966299193370) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 15503909065) (lf 2023639) (lf 1135039057962696732)) (node (node (lf 1417261) (lf 8191345248612301635616) (lf 1417261) (lf 1417261)) (lf 14430052505) (lf 2105473) (lf 1062926485121556492)) (node (node (lf 11363716799950966136882) (lf 8707854102468317904964) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 12987084341976450596896) (lf 3359035) (lf 1112518865097424988)))) (node (node (node (node (lf 4630585349) (lf 846751500763086856) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 9445732885811436437596) (lf 1515577) (lf 1515577)) (lf 15906676963) (lf 3293515)) (node (node (lf 10330428900450345598984) (lf 720652911562194956) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819226783) (lf 1080995317913796782) (lf 131952938606636)) (node (node (lf 88521357598865) (lf 1153024867290284058) (lf 88521357598865) (lf 88521357598865)) (lf 1794253) (lf 9372081034554964132026) (lf 1144046258291195948)) (node (node (lf 130304007577741) (lf 8781532981377116962864) (lf 130304007577741) (lf 130304007577741)) (lf 1810525) (lf 9482770506746634698944) (lf 999887084515123232))) (node (node (node (lf 900812294652559497) (lf 6936768480020026228744) (lf 900812294652559497) (lf 900812294652559497)) (lf 11585104751533025091634) (lf 1621361843396968488) (lf 3162463)) (node (node (lf 10404369013426501148682) (lf 8191201122429109239820) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 141300197744801) (lf 2023669) (lf 131954818285640)) (node (node (lf 15369347241) (lf 1071978764487606298) (lf 15369347241) (lf 15369347241)) (lf 1513262256791076936) (lf 141304224653533) (lf 1117024662405972040)) (node (node (lf 16040583343) (lf 9445804919216218685488) (lf 16040583343) (lf 16040583343)) (lf 9298167940976811278492) (lf 3260685) (lf 1153018270220443696))) (node (node (node (lf 11745353873) (lf 8117450172732132589576) (lf 11745353873) (lf 11745353873)) (lf 68723839311917) (lf 2056427) (lf 3211631)) (node (node (lf 121506840682637) (lf 8707854071681992327180) (lf 121506840682637) (lf 121506840682637)) (lf 680003) (lf 16980549861) (lf 1080956280014962716)) (node (node (lf 97318121824393) (lf 9445579730438756728864) (lf 97318121824393) (lf 97318121824393)) (lf 14832804037) (lf 115457138711704186634616894) (lf 1112485874110955528)) (node (node (lf 97318390276241) (lf 8707863105269526151228) (lf 97318390276241) (lf 97318390276241)) (lf 1843297) (lf 3326241) (lf 999906877402497092))) (node (node (node (lf 1482905) (lf 9445732839631948070920) (lf 1482905) (lf 1482905)) (lf 139100905971869) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 14966841503) (lf 1071944679626637338) (lf 14966841503) (lf 14966841503)) (lf 15436792008) (lf 16712114361) (lf 1080987066475216926)) (node (node (lf 59927477723149) (lf 8707863089876363362336) (lf 59927477723149) (lf 59927477723149)) (lf 16711852185) (lf 70926889590849) (lf 87968916439066)) (node (node (lf 1515701) (lf 8781650085962545086532) (lf 1515701) (lf 1515701)) (lf 17248821471) (lf 3309885) (lf 1112518865231642718)))) (node (node (node (node (lf 1179963994568458247) (lf 999873890375385096) (lf 1179963994568458247) (lf 1179963994568458247)) (node (lf 3825541145) (lf 9445804944504986124382) (lf 3825541145) (lf 3825541145)) (lf 16443547845) (lf 3244369)) (node (node (lf 1319065) (lf 8781370831999322030092) (lf 1319065) (lf 1319065)) (lf 35738356260913) (lf 132507192107185) (lf 131956428505099)) (node (node (lf 123708011454623) (lf 1062957271447273498) (lf 123708011454623) (lf 123708011454623)) (lf 14832738501) (lf 70926889492541) (lf 9298023803242437673012)) (node (node (lf 130304812884109) (lf 1062946276331094064) (lf 130304812884109) (lf 130304812884109)) (lf 68725718556701) (lf 3252619) (lf 846773490995847216))) (node (node (node (lf 1206980094170578948) (lf 8191147077034557440008) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 16845889723) (lf 1925227) (lf 3440993)) (node (node (lf 51129505521691) (lf 882782498147827724) (lf 51129505521691) (lf 51129505521691)) (lf 106115557105825) (lf 2056419) (lf 136355549151352)) (node (node (lf 15302230184) (lf 792721500716531744) (lf 15302230184) (lf 15302230184)) (lf 5839167571) (lf 139104664395965) (lf 1144046260975550548)) (node (node (lf 1450033) (lf 8707746011679214305340) (lf 1450033) (lf 1450033)) (lf 69825498701855) (lf 3408153) (lf 135802303152188))) (node (node (node (lf 11678236816) (lf 9445615746041636225032) (lf 11678236816) (lf 11678236816)) (lf 95507501207548606221221916) (lf 1639378441399517284) (lf 3342703)) (node (node (lf 14832607389) (lf 8781650055176219508748) (lf 14832607389) (lf 14832607389)) (lf 11953940565910847266882) (lf 16443547829) (lf 1080962877084827676)) (node (node (lf 101716705222793) (lf 8707745996286051516448) (lf 101716705222793) (lf 101716705222793)) (lf 1540295949585891350) (lf 141304358756543) (lf 74774777298952)) (node (node (lf 7084346957107568115856) (lf 9445795918614033694780) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 70925010329681) (lf 3309873) (lf 120952453726259))) (node (node (node (lf 14295670941) (lf 720652908340920332) (lf 14295670941) (lf 14295670941)) (lf 9298010295745849426076) (lf 69826438324327) (lf 3441023)) (node (node (lf 35736342749209) (lf 96762392346650) (lf 35736342749209) (lf 35736342749209)) (lf 44535120437257) (lf 8523849851) (lf 1080987067146305576)) (node (node (lf 15906250925) (lf 9445795903220870905888) (lf 15906250925) (lf 15906250925)) (lf 1117015867253227672) (lf 141304359002361) (lf 5369126938)) (node (node (lf 466995) (lf 9445804930211334963268) (lf 466995) (lf 466995)) (lf 15101304993) (lf 3440961) (lf 5903588682303826657288)))) (node (node (node (node (lf 9740205152083657170950) (lf 6493974564656153624584) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16711622837) (lf 16040911015) (lf 3424599)) (node (node (lf 101715631349897) (lf 8117360102938608271372) (lf 101715631349897) (lf 101715631349897)) (lf 35738221944865) (lf 1153054011731837104) (lf 131951865495580)) (node (node (lf 123705863905425) (lf 122052099571738) (lf 123705863905425) (lf 123705863905425)) (lf 14832738445) (lf 114852675792889672658419804) (lf 1080987068354265146)) (node (node (lf 12819243183) (lf 8707854091473201627184) (lf 12819243183) (lf 12819243183)) (lf 12839492372788973043740) (lf 3383707) (lf 96762392371248))) (node (node (node (lf 95118293082253) (lf 7231970428395444469768) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026797) (lf 16040960235) (lf 3309929)) (node (node (lf 33537319477261) (lf 8781532961585907662860) (lf 33537319477261) (lf 33537319477261)) (lf 141300197695649) (lf 8121131093) (lf 6346382606463792283672)) (node (node (lf 15503532199) (lf 8781442900588476366880) (lf 15503532199) (lf 15503532199)) (lf 1531287651155091538) (lf 9445872513900345000124) (lf 1135039062526099552)) (node (node (lf 1369129474381430828) (lf 999902477678149692) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 105785658228184424664121374) (lf 3195163) (lf 1112511166368432188))) (node (node (node (lf 11879456909) (lf 1071931485487497224) (lf 11879456909) (lf 11879456909)) (lf 95509714830349899516968988) (lf 139104396091627) (lf 3539315)) (node (node (lf 34636831121435) (lf 9445804899425009385484) (lf 34636831121435) (lf 34636831121435)) (lf 116561924391109) (lf 974935) (lf 1080973872201269276)) (node (node (lf 15704899756) (lf 999887084515360800) (lf 15704899756) (lf 15704899756)) (lf 16711868629) (lf 9445881521099734106302) (lf 1112496869495832588)) (node (node (lf 434227) (lf 1062957271447371844) (lf 434227) (lf 434227)) (lf 53332555735073) (lf 3359031) (lf 135805524607056))) (node (node (node (lf 5838675991) (lf 76971182866444) (lf 5838675991) (lf 5838675991)) (lf 8523341883) (lf 13503584176538449985582) (lf 94567664214060)) (node (node (lf 10625612834976808796184) (lf 1071953475719790618) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 13490495625) (lf 17114833147) (lf 7084387488397454164012)) (node (node (lf 12684992653) (lf 8191201142220318539824) (lf 12684992653) (lf 12684992653)) (lf 6376104027) (lf 141304358904001) (lf 140746078707738)) (node (node (lf 417815) (lf 1153042459476590672) (lf 417815) (lf 417815)) (lf 7181475939) (lf 3195205) (lf 630578719991365640))))))
set_option maxRecDepth 524288 in
private def p24411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c3f1c6f5025e1e461a482e28cc70c3c54a45c1801a00720a3c6530b8101f6331807d064e0f3c1878147062e0c7c45f86e18aa60d641e2414780fa0d6403e83cf061e0f1c1e28553028e0c9c370466380fa0c9c1848305079e198a292c5250a5a12e2388c2ff05d9198e1878359078e0f1406e855301da291c18082fd10aa256448c863f801a02cc2e8c0370b5219ac2de80a8828f0bf417540f9833a00e203ec10b064a0cac193807d028e03e225dc51d097516060d4815e897705bc062845b143e00ea0a3c349028d0abe22d8237951618aa113c2af057e08320ceca1f08b5051e17e82eb09ce0bb418d83cf028e235c509819d027e050402a806100ca21b44d384a102921bd20cec3cf012e0dec2788a8f00a601640308065033221b44d3816d01fd051e17e82eb09ce0bb420e841f0622051c0ce84f109da083425c8227035f06bc248422786220c3c2c082370a1d06761bd80a3041a0abc2c88485151e01620a3c5510aaa12e410684ed01460dea07cc32506560c9c1e780f907be25c43c882fd05da107420f85d70692051c1bd819d0aaa088e04e820c833b1e4418d819d041a0294111806b093216420cec31b062206d42488499013601aa0a3c31109e208342aa81b500b2067424840f9862e0c6c1e78a0d0fca259c17e82ed083a107c2eb80f900b2051c24c848300d6026c0ce834906f50676188830f0b0213c4276820d09720a2c2874147862e1f9450687e30636159c18884910e2215442aa84b9041a12ec2768347041e1cbc1bd84eb014a088c113866300d6218c39086f50cea06dc13d81470ba2067207cc1a9009e06d4242806b041a1bb405280f90d89175e02a84850d5d0e9e04f802881ff00340a48a3680fb0c9419389ef00fa03f60d8805880fb0c9454f831f11760e3c19389ef021627b42b3832b06120c1c1e7830f01ba2a8c02a83a70932262c0b6807d12aa01ac18082eb05da106c24180fd007602fc5528533136903f618f88bb02da0f3c18785b10b5618d433686490bae18fc2e5845b0a2203f455280ff052a16342748369086605140164aa5816218de1a283ac81fb020c07e802d07cb05140e1407d8f9a1f3c079806107ca214431b800d029200e433385b10b56178431a866d0bae168c0de81c3003a008410a827b00fa005410043a7864a2a8c02a8a9f064e27bc188848f0922107420f85510aaa1f441e78aa505ce03c4547810f022613c41bb83a70b252a9625c820d0a5613b41a1859304460dea551c325064e2a860d889ee953f0c9419389ef02160c8c4f283df12aa1b7e02e869d83620152085c32506560c9c18c8321063a2a7c085869d13de279445d849507be1abc4aa81b100b2042448a80bb0dbd1a7634e8a9f863a0c6419283cf061e2a6c54e89eb07c62a544a94a9d879e0c3c1ee83df152a256a54dc9f107ba2792085c31d06320c9419383cf0622042c34e89ef13ca1f4424a83df12aa06c402c8055091e1244149810f05ce107c10684f106ed2a5e31a85d68d3b0d6454b410b95360ce418e832106320c9419389ef13ca22ec1ef895506ba0c041b682f110a2003408580bb1229042e24a8309060a0f3c34e80370b6617cc316839f0a2216242c9848d0236042c028469d863a0c64192832706120c141e7869d153621444f789e5001a12541ef80370d3e25542d9806506ba0db42f9898b05e218b40a4841f073e1b3c0ac8511057e164a54dc35d152d2a6609e8058952f0c7418c8327079e0c3c1e383c50aa61b864f483df01da256234ec32106320c3c34e86e10936125403589ef152b0d64549c0ed078d29b60088a6c95230c840264a71862e29c2515c31d14552a3e075820c951b0f7c19a4a8b8c6a1922544c31b00992a1e18983c68ac3138c2b04a8586060b8a541c22902b12a061f683ae8c2318441864a7f8bfe185253ec01100720cbc53dc5b30be6186a53cc0390b5a00742d2c6610b4929de33686428463078411844f389c208a42794a7594d600e22ffc66d0bfd29ce32282da94e30d0416f4a6f944216a2536c03705b229ae2d985f30c0d29a6317866b0c2517e62fc85fb0ce5299e04d80288bcf19d42f34a658176202a531c21d02b10206040833706ad298627084f294bf02840144a5d86b20f1a2dcc4e1045216e20f3c1df03cd296e27184ff0ab91996333866494b3133c29f46698b3619a229ec4ff0a79295e2d586598cda172a231c4cf08c6106425b853a899b1384266821f09e5167e2cf8659095917762db86710bb9177e04582010bbe16d22dcc4c909e5166e2cd85b894ab026c0164a5389f208be0f0822e94a313fc2af4a4f888a057a2a2c3f7012e032c09545418a8a12c42a042cb89a2150a163c2cb04060b1a3a1c7250e8615ac3a24a4d81960d3c1d54a4b819e011a524c0c7008d291e1ac82ea948b28cc2068a438c0a10c42ccc5990c7d29060ca83210091191632286018cc2180251fc31f01aa011a51ec31b009128ee321866d0c79061e0c38048947305042008420946f00e40de8a358b5619b42ea4a33859a103400782da8b2f00e42d685970c020b6a518c40d08b128be2d78a2d8ca618a2515c445062928a60c1846c944f07d429f4039806200e2512c1a100a9177e33a85de9447054c0154a218cd616f250fc6490c6a16c250ec4e5027e083250dc28d0a1608e250cc13f0841) (q (ReplayFast.packedGroup 6 0x1024575866a8cdf084c02c867107da19ba338c21300b21974337c9bf06522bca31bc16d0fc517e604a820c89ef01940d4805684271edc32d821309ee1f8c42080610126009c0a68a8f0442151227bc2130cb6241407689bf070a032c1fb89c109ee10e44e181b113d62c1c28685050c6d13de2d88a8b0b5200c42d0845b059a14444d8831715ad084e1fb865b0196084c3f1884100c22bfa109cb3d0cb6270410980fd1385084e2d88a8b071e03cc21c845b08b213043368655152e06fc0de847f04fa084c2b584f7055217e4290466d83320162335c459081a26c2333c34f062e29341a682e50712104425c4661852a2c3232fc06500a519761c38a5c8cb72704326c16d1679190e076863983420162085c2cd021517ee0188a6c8b2f00442cb45f3859a190a2a7c16d1485137e17c8a448103137c04042d9859a0b6216ec2cd05b90b5e16682d685b70b3416d44eb89b613aa1abc4df06ad137626e854e8a9b13742a640af806602ba053c033014d02b601980ac815700cc05540a9806602a20f4c1df03d100de0188036807700c401d403d806200f22f5c5fb0bd516ee2fd85ba8b3b199c2ce45958cce16522f8c5f30be1170e2f985c28bc719b42f1461d8c72187231ac6710cb518be338866e802f19d400b460f8c6a19f22f7c6350bdd002e330800a8b4319ac2d0460d8cd61932305c66b0c5d12b632f84ac8c131974256430d8c1a0c322f1c60b06191786307830c8b43182418642018bc608022cec5e10401005e2ce80168b2b168400b400b8b2a002a58fc2cd05f210340078b1e94a3138c5284a3989ca28e2519c2f914651576271855c8acb138c2b2455f89c6157a2b1c4e30ac528662728a18884313942104b4182fa293a59fc33907552cf64bd865380ca2892328c47f077e18ce32886530c65050e20f8142967705c40af4b3981260c040144b378bfe168a1a6c317069a2cd620b82e496670e2425c4b2985fa29c20a9c153004d055e17c89b0829f0194049802702ae053c5478b2902452cc603283f70a8a025c15e8125151e069402a4b2f834a083232ac6350ca92bae18b8aea965b05c40d0815d02be113c58380569657152423f4a93870e0fb45494b29855a0832593c31706822c9618182de964714140b14b21887211fa58fc2db0c8b191422c45a78be6169a58ec305163714741ce4b1983660152578cb19017e2bc258cc88f0172239a2f2c2010bf617922dfc66d0b7d2c5e0bd8aa6915b11340b24659841a06ac02c46258cb2189243dcb17111621ec05b88ac962f2c5c05980c1120d2c5e4a380bb11c52c560a480009627168c2d5c66d0b552c464d98515137518a631486530c052c3e58788cd017a220a587c0b9018a249a2b0c5090ac12c360068149007228d40e145d1801a1742585ca35037d2c260d6820c835f15540d74b07851608e2440cb07017e02d40618880960f2c1c06280bd10ed2c1e44880b911d12c161f0839c96070a7c0df4b01889e12e257fc09302492bf60bd8a3c95f705ec0b145d98be6176257cc1ef02692ad61f48ab495ef055404c802695eb13c42c64af38362270a32dc65b09592bc605a887e95df059c5534aed88121162575c34f05c9190e008840d0b2d008655d8614803f190c336861480030084000801e94e728c42068a7295d30a4c2b04ae7845a095a2dec5bd0cd617f230fc6670c3d2b96227844d09712b8e18f8ae181aa2afa56fc05b00a92b760d88ab695030e1c5404adb80b628fa2e7c3f5075d11262f985ce888f112422384b895670bec5594ad9853e040a56bc34f07652b560a2813895a706fc0818aa98332037402c453d870e2aa429e83c895a30e2c2248314959f032c1d54a4b863e292a566c4b3096e150a565c5530921293618b8a4c9593112c563c17b02bd2b161e9839c955f079455745ed8ca617b22d9c5f30b652b0e0d889ea958302c455fc17b00992af61a280788b9b194c2e64abb8cda189255cc1b113ed2ade2258490956b0d141d54ab382920072558c44b06292abe0bd8134955b0e1c1e44aa9870e154c5544aab870e2aa61f583c8954f06c4225815e954b016c0294aa381860e7254fc2fb06692a760a481c2953701840294a43801a03e24fbc22d13d7112c0b247e5863e017452547e3801a00e2324c335038618fe54b861881f30c1c07c4581862206ac0af432b81de0a4402c4309814a0554016410b94860b6a03ec07d146e0c2203ec309062e0c6c3f2807d02160c941958327141e282c4668a0d07c60bf44b389eb094e2674357816d00c21c1c43181490fc50c263f2807d02160c941938307079e0c241f1863f153627bc4aa80fd13da0c7c45d85810d3a0c7c45d830f00c20424428800d007216c431a864908b6144431b49eb80ca198e0d480548b030c440b3816d0b02262a31fc3cf0c7e0c3c1ac83c701da254c18f888c8c7f0f3c01a83230cc618fa48dc34309de0dda31fc30f12b21e1c1ac83c7078a0bc40778559083a107c10684b9068613bc04e837686131f9403e8325064e0c2418283cf061e27ac4fb89f1063e230454a895b06b2291c1e3830101ba215c31f891a952b03b407e47e580fa042c192832b064e0e3c1ee83df0fca2a7454d47e586362a543f28a3711b12a564b98a3785fa291a3f2c3cf0cc6285c50a82fd05da175c03280611352129c437816d0292) (ReplayFast.packedGroup 6 0x2514314833b17ea27040c1844506420c545b881b113860ca45f5897b120a0e0407083d50f661ed40a48bf70b46172c3188001003a040c1de8085010e005414c835697ef2fd44e0844502ae03544de890500ee25145ed89bf01c20e042df8bdf01552fd603b894502ae03544de890507022fa44d88bdb137e03845f9ca330bfa28840544bef8a2211c25f6c50504712f6e3db8bed02ae2f6c56f805b17de2bde57b820c97e305540134bef827a01b40134bed82ae21045f489b106b20bc45f68bef138101c6038813a97df0c840c18445179e0c545b881ad0472058a5f6c41b02ae2fac4bd814909bd2fae02f817503420124188815e979f0e2c5e74be982ae2f9e18d8bcc97cb2a2c2f04be3957e055a5f0c35109712da62048b6897bf08b457d4ab5870e035455a4bcd86922f325eecaa5051e2b7a5edc0ef15492f6602d8bd78602299a314c62905b12f561808a468c5318a430e4bd3870e0d642858315080a0bc2285c35908420bc2244c38706b20fa417884890789061e02f8186851b142c146855e8c9b0bfc326406980d22f460c78048979f113c18a4bcd85fa0b7a5e3c3e907512f1618e846c978710e422c4bab814a08325a4cba1062922ae1c08bb907aa28845a4415782ae026c4828bab137a0e044558077178625143db8157178e25ec059802d028a2f344e08b85136200445e28036979b05b401d85b10b522a5c51081bd155202a25e5c38714552eae5e18a71175626c25e4c3290b412eae4558077128a24140598011006e16a45108bc317552f1e0318b2f02a52f162d48a2117572ee45d54bc38602055a511c053144601525e0cb09168106ce0d981b504192efe04d8152977b2e2c5cd415380c6054a5ddc3e907552c260d58b0896c303bc1064b2f80a6015404c8a23851e2cba310c063144504c6171802d026201e230ec3d516c118260cc80548bd7020c08041578c422104455800d00ee25140ab80c1006e24142d48a21175601dc5dc894482af17ac4208621137a29c40ab45eb9082188430444ad8bd612b2304c8ab00ee251430e89bd14e218244d84bb981c22ede1c280a88c43241442082f30c4222ac0068077128a030401b85a90b5a0bf44d8860105b61024510838101520374029805900d6071c0e2813697670c645d94b8995ae0b92310c2f300ee2514455884105fa26c4304861d81662412304c8ab137a003403b8945176200dc4e085a914422e241be8387137e241407080a8867f0cfc30e860886af17943108356976b0c7429a835107612ece20a8b68976300442068baf94d600da5a1c3d30731084e02e8a4880ef084c03b8b4306420134109818316852eb6190818300992eae52389be974f14145834b43968602845d38b4300c201dc3db802700c205540a68a8f00a2048c092828307f60b125b2c0ed15352c660308b1916c92ea61fc83ae974f2d0c03b87b7029d2e961aa8ba388360bc2535ca6b05b52e86221844109712e6e18e8b9a973316cc3084b8f966612e4221831496872d0c45582130ca60bb420d8b991362210417c897b029200340858409171d2e7e2f18630973b0c6418a4b9b88da11c429784a497332e141094b9782ee11b25c2c31917092e5621f831497230e2411c4b138fc62c4c2e04b4385e622ac17e89b10ca62e444de884112f600341098b43171d2e4642087b700ee0fdc5ca82130a4e0d144bd8213063a01dc3db83ab07660c4c1c485350a5e12e4203841d094a2e440b3846c972b01940298055034a2a3c15e80a3814604aa5a1c40905b6181c2d98b43006d2e4e0a281368a4f0c74209840f0a4d2e3e5c78b9196b603fa5c7c167168206ac09d8a63026d2e365ad81bc971706c45a0452796660ebc29384b896d310fc0c48b6896d70c6420a8b6a970f05f42364b7f882a2baa03bc21316fe01dc19080670306012203bc0770162084c4558b871362004401e85a914421114058817d1682058c1168289120a08e4056850d07022e2651589bc970f084c5ab8b7e970b10541704b7f818e2dfa5c1c329137d2e0620a82e496ff01dc42088ab0ca625ec5becb7716f7066407f4b798b2616442b2c4ff0ac92dde02a810900b12dd6146850b0ac92dce31a85b68aef1004210453f8aee14fa5b8c16116df2d4402c4b6d82be06640de4b6b86920b925b4c49708d901de063807696cf051c1864b65951e2a6a03bc8ab00ee26c400881670162084c01b84450b52058c510822d019626f433a890496c706845a040778426059c18c807696c30dfc1cd4b5f8c0e2d762d9803696b706645a04b59851208e203bc41505ca01dc09d4b5786322d561a48b2496a70bfc0144b518a1a2c1a5a7c31b157d2d360a281bc969717fc519464d85be00a41b082ea8427084c455805d0c9a2d1a5a4c62307352d1e0bd8044968b0c6c023465f818e0112326c213018e22aa2fbc3f1078d0aa62fb82a8842727043268213137a197c06e890501762d142d4803a968b084c4de80bb1499197e4e0865f12f605b454d88410cda03fa5a1c0bb12092cf60d0805095ff0e0405546798bd619e2579c45b06160e7256bc411082e12e2536c65508f929365108a45870202a233eca210ceb0e04056466f895a17ac117466b801a00da32dc093004d084e10983071382196c33780ed137e0ca44e1866b0fc62104338c0610d3919ae2d88a8b08b2))) (q (ReplayFast.packedGroup 6 0x48e01384a0804b009c25081b10246277c03089571906016c45e87d300b20724012820d01de245c4f680b3064a050e0ea8332804b009401381430941075630a81d38b7e2ee20e4c30106110096091806112ae277c013802505d60bb41aa84a1090a016435880dd064a0f6419986130c160ef41c289168247009c02a830105da018e24284a0805f06c42504027804e0bcc0e487d30246018c597802e834f18646378655061611ea0d2c3591879048e61f8026822f09040814027804e0752088c51916e20086010839c804f277c0e4802703a60194031895710a6161435685ab064e18544f9833509320f8c4fa402793be07240888957022e18542d5858510a6026c013411786620c9c33189f2822307240d2811710a62cf40888026822f06941e7842513be072400683350c2a184c2d5860b0cd600e405881670246037408b80ed03ae245c4f681a901760e1419289f313ce0efc1fc854913e9048e1b984f7024627cc2c382b7055a0fc41fb89f50ac626dc4f689e70a82152428c86bc834b277c3e986a905820cd430a85ab0cd61edc02a81a7034a17e23dbc0b102560adc48b80b9136d1aa642980a10392009a350c7b706591096212805f084a074c35089df039222f435486ad064a1ac652389ec8d5b255c19886150b5619ac05f8c7b136d1aa60318852884b1a844ab842513be072435483df07c6279c4fa849913e60c9c51f88bd066218542d5858510a6026c01746a1884a019435482c180ca0b0448289ec858301944ef83d7190227d44f382c10a89109635088530392018c21246ab936e07c413c46a1879e277c0e486a1084b198c2124585801a1612350c05f00ca0cd445e89570c2a00342d58585806e109e0598916884b12742c286a10d62109c21286ab0d5a28e402a41d597d622f20e4c1c903aa0152641c3d917aa27b2640c3d113bd096e28c825a98ff05fc066804498fb030c56c4c7b83e204d263cc0c9057609e263bc14d026931d605d80a898e728bc01d4c718826103c25c465180a6015406e81990ca131be30c86130caa182c1df83bb01ba0d5402c82f10332106c2404c6d823a0434029411580b2045402a4c6b81da0d6402c82f10796066420d8547090131a61e88c67864a0cca632c33100fa0cd2631c327064a27ba0cec51d08720672630c41d05d9317e193833298bb104c2078b3298b705f40b14c5985ea306c615404b8642065c0254c57853e070a62ac381016e02a2629c0c307aa0dfc58d4c51817e00f2627c00f05ee0b62014cadf17ba00a2626c01105b1117e18e831308be0ec2625c51108ad31260b68038967f02c459f4b5d873a2d743164c4780ba2412531c137027604fc5314c4594de00da158c2b102a20772314c38703f30c7431440918422022a044c09103f20222621c31b05bd31060bd813a987f214c17d89de987b0e1c1e247058c2a0cd2380c0b30c751bfe17b832e8dfb074416346fb85ea0cc237cc17b009114ee06b807887470e8c268853a8497092c38286fd047a1c02125c24b0dfe091437d424b8482092c37c4c3b94361242249ca1b092530e653f832e986f004401c4bdb812e2f6a61ac0d1186714cc1d64c3182fa1062617c5ab185b18541984c2b881a30a617a82da97b7032c5ed4c278812309617a8bae9847139c2708376975f00445d74bdb97b614cc60b4c21883a0bc260fc28f051627aa60ec3431665306e53f833094eb004453a82d8983302e401d4597859a165a58fc2f7163d305e1a283ac97fb0b9c1bd4bdb871206c45ed812717fa2b0a60ac439064e1682609c33508b20bcc20482e2878303741aa83c0982305b422d4c0f81920aec0934a4581762912606c37f064a178a1d9c35f05d50eb61d6830f07652eae059816d007500ae008897a805300a4015813d1755302e2a483be981303640c5804a833b067401e41db856e076a603c2ff14cd301653d8332980702ec31dc011006d01a6190806888e70c04016836905d511ae235831108e516ee24283e782821082047c08f07ce16ec31d45038a02140c18a4c01862e0c525ffc44b16752ff6140823897f715e4148848714a119a6045866909d52fe6282823905122d025fbc325065a29a41dd4b1f94662c7c30083070c2e0cc25fac43f08dd2b161bf8ac497e70e1c18a4be9864e0cc25f1c3d106592f6e5a889ea970703041ab87b496e30f74196462987ea18a25aac5a10c82116a598ca87078a0a4c2af4a7381962cc24e1c387078d270606a804c937f0d0c5d049bd936229ec3da49b1801a25ee0608036928b02ec1c0839a8017002c2d6490581da014a420ca8b08b11ede2d086128f6b0f7c19747b38aa60f2a314c52f07510d5e53d8036861b29ec01c42998702178a0abc0ed0791051e1668a72810b0c6c5aa4077810a01dc4a28157028e0c7c4de80b71209051e0ab8ac1010b055c3db80851082016c5ee8147010e009a0a3c08501362102043c155029a0832042c08502ae18a4482829906ae021c4d881470872270c0d8805901ba2fca0a3c08713622c7c019815705320d5c04389b106220b340b3858115f6057c1168289036208e44e180ad096e051c2858b830619178653685e08c532eb44e0435782ae0c7c4de838112090a660428be2810f055c5a7808582ae02145ec8840810b2fa44d882f902ae03544de8be91362003c5ed89bf00ee) (q (ReplayFast.packedGroup 6 0x54e27d88b50062054c4e680c107be1f4c30a86130b560d4c2c1803713ae05b400289850a42276460a8381121d1f4e0a98a8d13990d4e27d88b501821f142d58abb0b0600ac0b389bb06321bf420a833906a60e845d08bee82a713ec45a87d313ae2aac4dd821b1096026c0a98a348fa72bf430a86e10fa6274a57ec4fb116a2aac4dd801115f92aae10d8b27109513ee27d821b0602212a27dc4fb0436299c42544fb8436016c425449d8642084a10dcb3d116a13ec10d8aab1399086e27d894f167a22d402e8b710f8a127419c80c7012e0494095807901d6086c51182c4893b13ec4a78b3d116a017424e89bb00ee0bdc62786010c2e2cbc48289d296e32cf445a84fb129e017402984fb129e2cf445a805d021b04345a34b3d893a26ec17c8b3c8bc30ca42f04b3d938a12744dd800f16e218542ff82db167a12744dd800f16e218542ff85ab006e313c27d894f17022f241fb8bc497930ce405883ad17892e0624e89bb16e218542d584fb129e2f141fb8b80978b27345c9cc03121d2e0624e89bb16e218542ff8c4f0672003c2d5803701620c741d5831317f2316a5b8c4fb129e0cc4192832713a62a544ec4b2f864a2f8a570c44517892a4e1ac8a9289f712744dd84fb116a01dc17b8b2f15c22eba5a7c16717251f4e54689cd068a0c743e94afd8b562bf2370c3250dc12cbe24e89bb00ee0bdc59785ad0b56180430a8c4f066a0ce41ec83df13a627343e9831d167b10344eb4b2f893a26ec27d88b5001e2bf601b8ae18166243a55ac37f073928d64c287b782da17ca27dc9c50f6e2b8c4e6433f877e0ffc19b84fb067d1f4e1c383e906b20c5454383c5075212240778a508f6f0f7c3db80b7121d1ede24e89bb05ee003c19a86150c262aec2ff82db08121edc24e89bb059a28cc4eb8321032a243c01983810b420e7421b8bee8f6f12744dd82f7001e0b6c2048305064e0e744ec85111466275c190843f032a11c224ec07705f61edc24e890e8f6f1edc03b449d956a27341c08a350c2e169430980330fa62dac4eb8077093a017c4c28ae1007e2a9c4ec8c1502920014004801c95c32d3c24e4ab5893a0c6c55f80d509392aae3f2894e946b0cc403b487b85f61aba3e9cafd093b2dac4eb88b5001a01dc24e89850fa63122398c3250085127603b8b6b13ae22d4006803110f600dc29089d9093a0bec193843917d21cc43094881889e2c1a398c2fd14e21a544e685410b420e44398487b80ee1f4e17d85ab0c2a0cc43dbc325146e274a37ec31917011b861ec832e86eb0d641ba467986fe2f222a6c27f09fa08bc33c854c8a43068c5ff44f989f2148236dc88110f51b5603f808a8987179c52941e78986079a2cec2910ac50aa62ce857105511b46292858c8d9b0e0463a8a6f00751af6204833905b91ac601e825d0d5b17b42d746ab8a7211ba319c1c3146a00ea279c4cb09e509ae24086330775009e13582c6804b009c01288528d5301842c3cb19013f027c5f84585854214642ba4583818200ea2bfc1b115bd15e60f58155026909ce1e783c8824726dc0b488bc805f05a4062803a804f09cc4ef812305f600bc45e8027001a14dc2d5861506620c944f68387094e0fd4370453795de00e2296c2f106ba0bb224fc5370971109e1068b0904660572139c02f117a279c013898d04e626dc0b487e30b56185421389df18d227b40a480ff18ae06644ab846381da0162139c179005e22f44f38427004e263400681f1027604d40a28463016200dc48b85a9144219d4116816302ba112c2268199093e10640e0852d04e5118e0f8813b005e22f44f3800d122e02ec1c080370b522884031827104ee160c2314427805e22f400685d50b56109c4f380370176245a213c02f117a0034013898d0baa16ac01c8169136e00dc0b381f1094e109c2998c78884f109c4ab42c1883e08320eac0d9063e0132021c2fb066101061ef8332805f245c020802f01a626dc02182c113cd010e2bc8957004e263402080b1005e0f3c1c080430c2a186c55d8449073a075428c80e113ea0fbc4f64273852a09ca2bcc0c7008301044ab805d168d0106020802f0583009c1fa84a6808300bc4f380430c2a2aec2df817b0082315448b4041879e161402089b703e2245c1c0839d0a2209dc031c22d015901061e78917070203841ce89ed0a320fbc4fa402f804e2634017805d13be255c020806301ba0b044f383df0086186c2248c7d03aa26dc026c19100990b060208ae080c70104017806313ce270402e895713be00fc0c8857f05820f641f189ed13ea0e1c5558579075d15fe4db8957016a245a160c957004e26344db829f0d9a1b6c37e8583075e0e1c160406382f600bc02e89570086186c22489df07be0104013898d009a075403182c193da038448b4063804e01641ac806305e1010e4ef8a8d18d20bcc3584041805e01744ab89df061e0c4418f80410086279c1ef82c10b0a1b344ab8027131a245c07089ed07922b1c2438bfb094615fc36d829f0d55161605b8916858300bc02e895713be0c7c4f383df00860104013898d01ba013c2c28c6505e60b022c2c61b0892245c05b86d10daa06ec08144f78a220a5413c402f804e1be4188802f158d096e150825a884b04f40ac42c193be31a435842ad80a60bac06e83550779075e18f8ab483ab02c456c80d3136d) (ReplayFast.packedGroup 6 0x40a392c17b009e2b1c385c88102b91be601983810082193e60a86128a47064463d447f808229343094273887218543278c5f08fe151c139450f81c20e141de44d789ae070a157cc530a3a0aba26bca770ba90b5601982d488e7148c287442b80b61be2014c2f305a60bb417a80290f4e02960bd8aa714c610044c2841909ae04d2014c2f505e60b4c01488c7081a0bcc0148bd5118a231c44e888f05da106c385816702f201dc14f87d709422324194843917861904325860d0bb211f40e18199028a10ac02c802d08e61c94052828505851f5e0d88059183e03c2385caa709421f5c09b870b029a05540b5842700ed1f5e20085770832135c63b47c380b21ee60ae87af851603c2014c05b00511eae06183d518a6189456c47a785f21ffa295c7a70a562cca3d3c3af183a0eb23d1c0bf02051e7e15181028f1f28bc01e4789861e0c4c237478380ca288a3c0c4e509ce0bc23bfc77f01720314495477f921a02ec4e5477d863a11ac22f84708ef72534062896a8eef0e041bf88168eeb0c9c1928a0c8ee70f441ee886e8e97063429c846a8e930044186c30d06611ab62228b968c5f0f441ee89728c3b25ac1e889708b8b0c745c74595818218722c3c3270659147e24d81a9087e2b2a254cb710dc10e8619282d5870a168212cc2f910b5095e1c0837f123d07fe1c280e1015507de22281a102c107861ce83a1060a0b5419741df87b20f8c507400b82fa002a073c0dd0a8e0efa00bc03d0d5a095a005cb630022002c20480e703c207dc3cf874b00ee05a401c8413081e16c42d680170bde18045e487d705ba2ccc19c81df076231b41d441f783c2002c2048b6304b210243cb81ff0f460bd460d41e181ce002c5b181f70e96104c207801717921f5c29c80d116660ebc1fc81e083ef039c0058409002207dc18e853901a22a045c98327064a2a9c3f841f785ea002c204801105b6180430b8be917161fa44e2877c83c311145c584a508dd039e0058b630022039c0fb840916c6078412cc2f500220b6c30386010b66185c01c8be902d22a9c3e141e188121e5c3c080bf1849039e073800b081207843c48777016631bc5d780e105e6291c3ed41e1881200440f082f5002200dc05884090a720c7416d86010c2e0cd41e783af070e0e243a480b306620c943c740e7801630fc61a8c2701cd07862d686011851002e254800a83bf05a40f081df0a2214bc12e825901720a843bf44a9863a12a2255c16316b2057a254c44517e2125609d826508e107fe0f080110f2e1dcc05c80370b522884056838517961e9a0fbc79f00ee07dc3c441fd83de2c220fdc3d918cd039e3eb8017938a1dda005c00b01d2005c5b180111902039c4e2877502d2165401c85190b561dfc30a849518161df2073c0f303fe12ac0fd84a903c2077c22880110f7205a401c85b10b5217bc510877b0172029c056825d04ae0e1415080e70a3e18bc2e2400b81d22d8c0fe800b0f3e01dc3c4802b0d5a161a005cb6301d207f44e2801700161eac3c185b10bde1dd42c3876c8f07004401c8037005609543c147ab8f2e1e0428c802b0f5e16ac24a86150f563216193804099070b6453fca7f066932063b989c50f451e36187831308e11ac61798a468b8f1854634459583c2077c0088594801707840ef801103fa002c3c087830b2b05a406286b083fb00443dc87a30f1a07de0b485870d5a00e2074c1f10275005e2358bf104ca04ea005c02b01820f7c00585af05ee26f451683050739002e4e281ff03ee07f40fd82cd006200ac06083df0b5e002c2e68a2d073a0dfc2ca80170b8e16d4074808d020131d6602803680af03b402b4c6f83c200440598c45014d316e547805298a3139c1064c3f8eda27143c64c35818202cc3bd4b2b86522caa60dc0c5175d306616d8a7f165d302e5558776833b05bc0ce46cd81761b32455c0b7115512ee01884ba981300346284bff82de30625edc3f917b52cb60328b2c86a706041a94bfb87f230d25fcc31f181109961328bf88c8b191416d49c1863e27025f8c44518b52fbe18d82e497c7113420345bd8b7a0b6a5e4c31d0fad2f1e1e783ae8e931d246384bc588122cf25c9c2f517032dc419846ab863a1aaa5b8ca7f05b52cfe15281be967b0bd416d8a7f17d12bf618e8539088a11ba555c2f517d129be1bf83bc94bf182c1df4a3594d20efa4ecc5ab0c2a01024ebc3d31815161e0b4858693a7306c16c49cd828a29524e2c0bb180629bc0f149bb83e201e20f1c1e10ce9002e0f18011001618ea4c2c4011431253e1f683aa916b0e14057484b860229523e9c3dd06651f166268b3f0c75188606583ac8b0f07840ef80bf053e095a27dc387178d067e0b98233033e05721a9c445046605820a7c14f1389086e0208a7b0b05054e0308a5e829f13ec45a8153130a053c179821b10960bd44dd8bd5164e274c4e68a6718d201845c28615129e275c2d5816d0b05054e0a782f304361884425414f829e18545f4858713b1053e0a9894f09f622d42d585ff06a627343e989bb0c76053c51a8984829f02c410d884b0f8a053a51ac4fb116a004416d8c49007210244eb8167121f0c74222816317f211c23e9c21b10960d4c59389cc86a7086c4258153129e024c1a989bb00c22d4a2c3c153129e086c42580610436212c3e2858686a716ac27d8b931169)))) (q (q (ReplayFast.packedGroup 6 0x217c21c839700060b3438285a110b60dfc39241b985a6170c16b85fd10ba20cc1668b1710be10e40dc885b05aa204a0dcc1b910bd0b5e41982d305ae170e58b885f072f0ca4052885a85af217441286b5059a000c382885b162e05ec42f89c1087221642f8837f0cf204ec30886410812170c16b8457072e2ee4409470580060b340eb885910260e0405b8b1702f6217c21c85a10c2217c432085c3027602b4204822d1786115c0b5851104ee01da35ac85d104a0b6c2048b1710be10e435a885b0e0a1c9657188588e0b30a43f846b590ba0b3440981d7006621641c08c2900ee13de0b5851d1101085e04e828b00d62e7c46482170652231402a88c706b21284178840d14721ad210bc09d118e2e7c4648439059a13dc46282170bfa0b5443f4287850e158a27bc09d0052231c44e8b9f11920a2c3ff800f037313dc0dc45f183ca07c403b816b053e147406185f08c3b0d144e6449382f2124c4f54217851602743ff8a33118d02761458029112a027410b8b170e4a0c9c30e893f0f5226841ef8b4b0e091ea6193832503ae269a392c217013a2c5c60f861d859a207c41d83270872187441b86e10c260b54406461d8c3a075c41a461d864e0b341ef832d0c262dc440644258c2a2a3210bc09d162e085a1e2c0e1070a0efa10bc9ab17d220e400787a90c2a17fc16d84090e49081620f82f0813b02741028217078a2fa419a8425162e307430e442597d2075458b894d02d62c7a1e2c217183602761028217084a25a46438be9165e25d44b7833501de1e4c1e783dd12ee0d642a982f118420f1420f838b041a12e4278809d06960dda643c00f0c2a17fc16d84090f261c960bd82c3027607f43e14425840a085c2128be90e4a25d21d5c38707551c9618f8331064a12244b7442583aa0c7c00786150bfe0b6c204817b186a012409d8725043a109402c42058f020812073c1b115ba039c02c4c679612057a1d5c3eb0755081610b82d3040a2c5c5718c1b17d21b8454680a514192b1e1888ac698af05ac62b4c0b881a0524178841b02152e4e1aa850e840b085c58b820517262fa45468a109727003c30a85ff05b610245c9817b186a04ec10e8bd396121f0a5c9c00f0c2a17fc16d840902f60b0a54ec2db081230a2379c0b717710b0e1ac8a6305e108160ea831f042e2a745f486e113aa284c14f8bd306b21284102820905e20524161813f0de52a7610b86150bfe313c19c86170b4a186454b81490942000404181491382035403c8167025a2a7407d86ce8a570d141fa852b0755085e10b882b15c6209c58b882d17d20b34309880b16e300cc5b84aed87a220a227bc41b0bc5085e10b8b1709ee1b845f48a8d10da075c43344f785a613dc193832510da029605285e386b20bc227bcae30c322a5c30a8c59000613dc2f1843918162e4c42445e394ee0b342f18aed070228c40b5880e95db210c633816b15d932060b5851d169b10e422d44f78c2a18645718a9715762d3427b830b0872115443383df073a02dc40d44f794ee034c026831103e206445118ad9158e10240a2819908ae13dc0e04b4d9902302c0cc8b4d15b1320653b845918df10245114c67908605ac62b8145186b05ec09b4c0b886e2b1a5b9c51104ed2bce0b5851d01862bca10bc2cd162e21c41938be90c2a16fc61a800302f627044328c0b061610dc57d822d103202dc056408d842e2dcc0464c3f88120b5a61acbe90c322a5c30a85ff064e0b3416d84091852211c14f817b026e05140e08199158e270421b8865181600cc40c448989122fca614c19101d1302e2f18381103122563c0828b18161fe40078895173e30944524c0b973e302c44b828b0fee309c44a4c1f801e3162605c029181622545cf8c1f184f003c612c32718b1307e60d86e111ae30761ac82f10292106c26f4c1b96961852605cb9f112a0a2c0148807064e10e45f486190caa2d3c0cc847d035a302a1d0c0330741302e20d828b00d6014c5eec2f106b203c25a7c06b00a922561458805001e228c44a806b00522e7c46d8be90c2a18642ff8a9705b6102402a8199035a06ac1068bc911620a7c0df8b4f03812f260bc81eb02752e7e1458b9780d61a72145c78105152e4e0cc8ade94db00cc1c28b9f0a1d0a2e145802906020bb417784a1081a1cb44c28a548373103421c82db0c8a042c30281b914d92e3e5108c5485170a2c5ec88c696e30e0460a4b5987be26725aac40d08b92c0e5f486e114252be6198863f03790116069804495ef16fc62a453b813207b429d4adf82d62c0a56cc17918f52b2e0708472954b05e4553428b85162b7c5528bdd0356013c57b428b85162254014830117aa0bac46a8355064a0f6437086130c16143c4424a8182aa2be2511c17901d127360f8853a88e702d456c40ef81de06d60da8058851700a41808bd505da27343028619066a2fa419883cf064a224c46b8a8d07c6107446688d9081a0b5c19c8a5501360c2450e837b036a155427680590972111c599828b08e52736014859906020bb420d840d139a10c2177cbd50fad00a601484e509ce0bcc1774a0f94362b724fbc37f07aa0e624e2c2f910b925ce17c8832915727dc05747e987021fa2440c43916a917c612f845b0be2192a13bc19103e2034c13b47f180ee05ac15747e9816e0e6a3edc079067222aa3d3c2a507b6) (q (ReplayFast.packedGroup 6 0x2a5c0b682ed14ce00b40a28a19037a19b402787af115915ee0088a01124214f60598c450585124e1f787b2870710f41c185a0858702cc5dc40f585ea03d213ac327092503ee04d861c81eb00a407d82c30a7a03d413a857b064e0c944d380ed07e20d6447f89c3134202ec5d8457b805203ec161859b0a7903d601480f501f60b0c29e85a310760c9c2cd453d802214f44d5832706621d2430a81670b5617fc01b82db081203a447e80b9130114f629e8325152a269229ecaef0e910b0e01480f501f600d403582c30d3a14f4193893f11fe02cc5d8453d805203d407d803500d6166c161c69d127a26ac1938011066218542d5857b006d03ee01487b701f5074e06883ac81f703ec07a80290b86074c29e816902ce00442d685ab0c02185416d85a708120ed416145c383a6170c5f485a701da0fc41ac89c31422300c49845c383a614f40b38781002218542ff82db081204dc09d81f514c608745f18b0909721706227815e8587288c16189ce8a7b00442e5874903320c9c19284631425074e00881d315de004401c87490b5a0c942d280f302922c3407f85c1000209ec10a81990026005423187ed0fd6177a0e9c53d06620cd419283cf10d603b41ac81d308c503ee014801101ea03ec01a806b00aa06642e5816902ce12842e185d30b5a16ac300861505b62fa420480e913a9174e00885d317d218542ff82db08120524351813d02b2087409d45d3802200dc4ba80b31261170e0b4801110e22cf420485c28b9700e42d5861517d203fc43845c39446211a07dc0f5005200d45cb40f581ea018418080550362128435740f5805203ec0088bd50b860bbc180878114ce004425080f5184a24fa07ac0f50c2a0cc43708327134d170e49e89a50af60d5c37040fb80521edc5ea82ef060203ea2d3cbe9066205561928a1281f7299c01487810022128407d8975167a2fa420486150b5600e40b387c3026e055458440fb81ea185458140f5802216ac2ff8039006e0b6c0b38409026e021c01186c501f603d439082850dd9168e57785f28b37004462c457b816623f229ec6150b5614da26fc033070a17820adc1ed00f1029619482d4805300a415a80a5118e22740ad88c9005202743ff8c1d118a21fc1948439059a0b542fe8a3282b7029401488c7113a02743ff814909be06c420d844b02b5124e21c847c886b037402943ff86aa037453743e583de01e2052c029014a0ad602e817b0cbd0a2e27384e307950a060b5851d08b9029617a80a5114600a41408c1f064e0c944528a9511410a0601480a511461fe45b288a1064a0cc433888a508722d9445082cd0c260b5443c421787ba0cd2107c1b102b7124c55340a58052029410b815b001e083c19383250502235c1ac8c0a85030c9418380f31696168c30a863d066a0a041ee800f146610340a48605086a00740008a8b0432004c22b851b0cd1022e2cd808a85032a544664279812e09de06489ba841f02940148217183e056a0dcc51d017a0e720adc8cf02b60c9c19288db152a23520adc7670ed21dac00780f3059a09dc1e8837f165e185430c86130c2e2aec2df85ff152e169462782db0672131419d8409110a0b541ff81b911b610f431a8149144616dc00e80011162004c05e815b011601641078b088373025c4428149037202c40648b77015a0e744588199048e06f213bc8d501da0fc402c835907960bc437d848d0c32236c32a8c6a842f02940148217183e0c9c19282751526235a13acaef163d085e54988d5064a0cc430a85ff189e0ce4309876b07ee0b3406580970c3a221403c83ad05aa07bc21b8b0900b22e9c0b241b980f207bc3b581b300b20374455415b81ba2edc44240a5814a201401482d3059a056c19188010372200c5978613042e201c5b887f4842f06c455389eb00b205e45a88ab0837303b41f880590fea06e4193880706b2074e178848d079506e6198861316e206c4403415b814a201401483f70196025c30e8345075a1fec03c851102d607d40ad8803064a30b453b8b5482b703b41c3853d0792049c195857b14a1051e13c815b04e90296014809d8602054a014c0290516027410b8147132e24dc052899515c6264c47b82cd006602dc0dc807718a6188c51081ff045a2c5c57d8999086e19e20dcc0e107aa034c0f887db0106172a0a3c1b9014a074c4af8961001e2b8c4ae827700ee05ac58b89630872051a13bc00f059a2a7432085fd000e2c5c4b184390cf1097e150896483a706e405281d304ee01dc14f816b001e2b8c14082b5123a314c061851d0c56189c2f7860104be0b6c0f2840918810ad603b829f02d6003c16680e10f562c5c4fe84390652191416a84090ba60f9461a428182d6003c4fc8b1702f6280c21c85f10c8a102409d4277801e034c54e804d0bfa180c3038311144228b42d385c30e0a0e5c19c80d3032207c40ea8779123a27dc288851504ee09e44928281056a148c3d78a9904191c16070838517be02ba2e1c1d513f2247c05b85c28b9702dc0808af70b95074e5008ae313f60f5438280770186248456581d30b951c160078a9d124217f435ac0e1171d19060078a9d166e0b5e16b801c8b870e042e14611955e097a2e1c0d3009a0c440318afa814b0b4c052439783e2034c03c808300020b5e0a28522837320cc412885d05a60b5c2fe81b9162e) (ReplayFast.packedGroup 6 0x2efc42d8329015210e442682cd0be60bcc1758355038e21641a2881314da0f3c1ed808310c1071e16680310cf216a401540a9977e01dc0548151839a28dc42640a9977e216c0548151165221620a8c16f017e00c421c8c530c4618b433c85b3000a00f2054cbbf02de02fc4268011007a16c454585d280db02a420c806c82971e040a58151038d1816204833905c510b65108bb888332ca451b82fd11862314175832906aa21fc1ea80e10a1e2bdc318406d815222dc166843908ea28cc20682f90c0a17f454585990cbe144403688c30a3a01dc5e388c506b21064178406d868a2f441ac83e905e20eb420d842d00da13a41bb4bd1916e0b344628bc7814a21fa0e3cb61038d07160e280588833061412cc1f118f6261409d41cd8d6217ca09ac1cd00a502a60068439177e096451b8a4706b20bcc17884190836244405980370b6216a432a8a210152276c25d8a4500ee03740c281f1038e04d2054c35907d20e1c1e38c3d01ba151c054830508f5096623a825917630d2417e82e305da15dc51c820901e2016212cc25901662dec4884259801a10e45df80370b5216b4510860104b22ec40528a3312212ec61668bb9122109664ee82590be527664ec89b0839b073402c4b9f98be186430d84490caa04045548274973b101421049ff93fe0f545024b8f85ea17ca5bdc2f90be52d9e006847896ab2dc43094b4b96c6214a59bc5ff12ed2c8e0598912808b017c0224b0587ea020a581c387063a0d1427d853516912c061c28b6703fd2b3e24d8ace95d310246254acf8a5e11aa0e3c059038e014a562c44517392ade460854911752ad61908bd0955f0e0405b85e0953b2e843d34a998606054a0fbcbeb112d05de0bb81f6952702cc01b8a7f8b5618540fd4a6587c60cca420c61517d1062e2048840808b062c0224a6387be0f444494a31864e0c9446b47eb81821faa3bec0110b5617fc01b82db05b202c43be4a198c32195423d4529868a07e224fc529093d077e1ef81de941f0f844fc417382e6057a503c4b5041927de602803884e303240f882708ed71dac06080b31029271618e8ace8af7032429c857a81eb03d448580bf11d926ee5558870930300e42d6860112ef0b6c20480e892e705440a5820c929f0d14041477d88120ce43be4931964612aa3b9c77310c60f5c4344929829e0f8c1eb8948915b05dc23747b388121eca44ac3870196253a3c7c011018a1e3c3f841e187ba14640f047f18a322b121bac3f106e91fb618983b08fd702cc49446ad88121ab23edc969017623b23e2ca7f05b51f0e28881e08f670c7435647a98a720c743d3863d06260ce45e38c828f4f14e418e84708ed729944134265888a01e413281628c7b14e43be45f3977e1062257c19f15b2052c56c81510419106620c8bb10be6059c0b78077095e02cc63d814b02a21de421344af82de01dc0b386530f1618f40a58151084d115e0c280e8883310643298011081a115c2908bb1016610340088b3d1035115e2908b3d1059106620c85f28347154c0d18ab68833059c0b781a108ae11440088521167611342068bb1167a02cc48682d314462b6420c814b02a212bc21344578ca600442908b3b086e0c44189840d14662ec459e86050c0202c4545861708ae0cd42888395079e0ebc4b5463d82de18f23b4c2f910c11d9e06280b912391c9603280548e0b145c5a646ed84ea1b1632a861917d1015e0d08056865b0f5c19646a38a2a2d32338c5b108722102336ca2d073d19a6065857a8cbf10e422b439986fe0e62327c64f17d119161fb81d28aab138427185908583164c2c784f10aaa0b0417643438686111c248848f0aa2107425c46418672274a0cec0c5033918f656c80768c4f16ac2ff87c48bf70c542488bf307122ba22f8c0b301c21e9a2f0c5151609170e0b288ad1601169e53d866a8a6f06c450789ea88f30c9c18642ef8652143a10fc3d5156903d605c80b31295020e06b8c32805300a407a8083132e0bbc10f8bb105e6054c4b942ef81ea020c4cb8029126e0bbc0b3816f00ee23dc05987a117620bcc4b98a470af22f4a177c0f50106265c0148011007216c454585f305e6291c3eb85d31331087e10f8993017623da10fc0970c3a01dc05c88f6810700a40088083189216c4545821f087205b4518421f810600a40088c490b5a180407a82ef0b4e28cc0088c490b5a18040b6878110be025c0d88059022a2ddc20685f305ba0bcc19c82ed06f601e420f821f151d0f0e1138b788107169c17780f500520b34041816900ee248404b80c903e2187403c89fb067202ec4e285fa810703d401482ef0b4e020c503885d01fe025c00880390b52182c166819900b2118c06e8a0112420ca4052838508f20f0c1aa82eb05e629d419c85c28107217400889c5029214dc57785ad14ea169419c8001010606c42e1c921006201642318b7701ba280403c838503e2174405c80768b4f0bbc07a8029002200d403585a702da31242d88a8b0b86174e21c8a308b8700a400880f505de00d403585a7189216b43008a330b85172e1a283f517f9170e34e885e8b4f0154029828f10ba1a742d1816900ee288c56c898517b9168e5bd80548af70fdc60b42ef813a00a407a857b12c205b4008840d05de258c5e1864b0b6631222bdc02906022f5407a82ef013615ec0088c490b62))) (q (q (ReplayFast.packedGroup 6 0x2ca44e484c512960f7c07a89b70e16211c17f8bd505520c94175835508fe182c53780dd00b21c2c42387c101ea26dc17f8309161111fe3858847098a252c5ea82a9064a11fa385c0f5136e2f9c07a89b705fa291c154870b139213144a5832513b222c2262c0f5136e13145f388b0898b1314423870b13921e44154890b115f29242d586150f7f0bec597479181ea26dc1bac2fd012e0d241ba470b81ea2ca44db46fb8e16057a262c0f5153226da07ac02901ea14844ea40f58df613144588aab0c2a16ac07a863a8df7194c014464d97aa0aa2051c2bf01450e9e30582ac868710e4194847c85531e444da82a906862c9c4e343438f7e0aa437d89d10f2226d432682f3074e25245df897f00ee0d0c457890f0b6216bc2d58a8b145a1854060804107be0c14183839b06722c9418c89cf02da304a1d3cb1900c20e9a326c2a90f2226d403b8909138e243c2d5861518ca2a34326490f85521bec4e88343115e1efc354894915de160a484c2a90f222c9c4da464d9292018432647918df627441548b8b0c611bee15486fb177e25fa37dc2a90df626d417f879114aa0aa23c8c2a90df626d417f8475029a1e442bb82ec8f230aa437d89b505fe1e4237dc343115e01dc19380110df631644e746fb868622bc0088077036e0c9c23a82f50df62cf418686150812059c2d584451736271c601890886870aa402d83431482273a1a1c2a908a218c41a148458c621eee02d8a408553243c45782a9138e24a44e042a9908a243c4578a2500ba25243dd807717ce26d400782a9139e0f7c5cec7c5081229e60ca8071175924a648788af05522e72487c84500ee0bec4228a79121e271c5248908921f21140068a790072059c15489cf121e24a430a85ff108a003415489cf08120b6c20a89b4925324a403b4a7980ee16ac30a8929855224a44e7441d883a0eca494cbe917c510962d584248f7b017c01447bb97a62112154ca25055222bc228805f00520d0e5f389b4855301dc42282a902da25fc0548521136a274417d8be90c2a16ac422866b1652271c05d89088553211403b82a9015226d4512800d007216ac30a85b115161efc17d8be9061a319419a89d1060e06a40328459129224a42048a8d09320b941a189c68553289403b8845001a00e42d586150b5a169401a87bb0f7a01ac4bf80f305f603fc5868149066a0c3413d8a790002153c00a8013042a0aa2512c845144a2f7c5e88be3971627425e8cbdf13a201dc4e78be5115e2f8c5e88077001a31242d5861505f631925f2c31b098a26d25efcbdf139e01dc1938bf3115e2f8c4da831705f6271c5b389bd02da2f944a44bf397be273c03b831b063e26d44e382f7059a01dc19383310c262dc44844be5965a25fa5f1c0a900512f7e03b831d06420c644e388af136a00344848bdd8df22e162d58615155528965c28a2512fd2f4e17d807697a314844bf4b85970a26d402981b700522fc42228b5106292e1603b8845036e0bec17e85d70d5e2e142504bc788722f945e14bb1854a053a5d4c43918212e7e1168bf0973b060c4e74b1585f22c525afc48514712cfe0bc8162960b05bc0b489ac890f121c148855e95ef1d0c57b87478ada1d1a57bc5690e4d1d1e2b78746957b00445af82dc82570acc095448b891605045ce417f82fe2a223c4c52f1751173e29785ce898b2fac014433f898a184c30583850a1e0b54070833e88cf2fbc544846707610ebe3c483ae956f2ccc0fc4a91869e2252536c3df0082185455d8a7715e5292605d866a880f003401e41e9842207a21d9c441080d0db61b683b294330c5c5f944fd80aa0a3c029422f89fa08ba37cc0bb006d05760b8815c8d6b032c04b8abc819b03345d6465f8a72074a025c0cd009518fe21f831d17e518c65df80288c5b017430ec31b1491175e2eb82ec8ba718fc59f45a7836e00a22c7c30b073d161e00682fb0619154e1a48c4288ff184c020417582ea270222bc61318bd106620a813a86cf11ac288839c838f154c1f7858e82a302cc53f866a8107065c548406d80da020c0e38367146e2efc3fe82cd05ea054440083df0fea2d542c34367838e020c0368a3702a20c9c523835905e60bc4198841b0c2a17fc20c8367146622e220cca3310f9071e041806d146e071c0a88bbf148e0d6417982f10be6106c408884f06cf0f7c23f41c7864e2764054815105f6244c19880b30b4d054621c8327148e0d641f482f305e230f4198841b0a8e2862041c06d08ea020c5d88439177e05443fe8803059a0bd43708613014a1fd20a8c3270832184c0a881c7184e22e435a887c838f0c9c0a883d90832184c3058345184e21f40708385085a0efc05a8ab7160a22a20a8cc1f1175020e23a8bb1006211d45df80830ba6185430985ab038e2efc0a88457030a187463d898505da0d9c17845d383f62fa417a885081071e0419389d90152020c17d8b6702de12bc4d94083868a02a43c0808318be18542d5866b017e02cc257890281070f3c1f183d913e2020c17d89b502de2d9a23fc0b7064e002437c8b9f01ba03dc0298059026a072c3484009816e11fa003c0070012305220cc1fb17d20bdc45d415182a202fc059880e838f10645df81c6883300140088c1510a20dfc42741c78ed600da0a8c63b007605bc41f40a985ee17ca036cbbf00da1ffc0a884751762) (ReplayFast.packedGroup 6 0x22640638bad00511076243864d055210744be807707a220bc192800f0dfe18542d586f911e5107620e8899067e28fa20ec487105e1934154839b126601dc19282f7083a00a2326c39b12660cfc482439b873625f4328864d105e121e18084868c9b0cfc1cd897d00ee0bdc38a8a3f1131121e19f8a66873701dc1cd897905ea121c41786a1113200ac2d586150c991a861cd897900520cfc520464d8c9a1ed2243c39b12f20bd4014833f0e2a290444c439b97ce2264060839b105e19ac17d84248737301c19fc39b090e01dc3508979067e25f41cd8061126600ac2d586150c9a0bd43da46a187360bfc3508a4705511a861cd8077064a0bfc1758355067e25f4030893307be1a84309860b0a1e23ca350c39b00ee0184499833f008225f21cdc33f12fa20bc1cd889900ee1a8433585ab0c2a1c4c4bc8a370f7e0aa2389c39b113201dc41786a10cd616ac30a806b067e25f417b8b2f05522a545f489828d430e6c44c833f12fa02ec479439b80ee0e6c4bc882f05ee1a821cdc077105e0bec19f897d0e26310c19c831b0f120aa41e8837f165e185455d8ac107351e26523871385e60bf44bc86a180ba01dc417800f067e25f449983df173a1ef219fc33f0ca32ca44bc448780b6226219fc6511132016c3288899067e0174499433f905e01dc32888990f7a003c17b82cd071e1e6c3cc8797090e0aa437084a90c2a17fc627833f11e519463508b270ca11a86417803500ee01ac594897900521e2417b841c8ca325e403b806112660bd43894535965225f220ec2cd00621e6c06588f30f620aa41c286510f82053c1eb86a114fa0cbc4c181670c2a1df429a841d16651f0629786688d430f5c2a48be917ee2e940d34651863a194418a814f086e0f5c35047b1863a032c1c38bb516911e26193832513060aa431f80288c9b0c94326433f864a0f6419f86e08e2701dc0148713016623ca389c63b0b5618545f486e10e251c5603b871512fa1d0e212802a8e2b01dc00787150e0223ca38ac5ad0b56180430a8c2b0dc22aac07a8713855218fc4c146fd888a05f4336c93108dd17f60078a6b0fc5012602d804889b3141c2ae44cf81ae18f2243c32107d20e1c3898315137e07e2226cb3b02e21704188844d08cf2b5c5c484b909b204ea21fc3f9080714bc1d643cd8ce200ea1dfc44502c10a9e25b838c84ff19b4323408381a6020a080c1831381024e13f82f30202024c4d4899b0bfa0efa13fc99b0202024c4d482a713220c6c13f83cd134603541a7838708cd0f3613f810103060a9c4c881011512031c4a083df066a040448080c712820f7c1c080b104fe0a9c4c8861515760e6c19c86fc84ff26b408082a713220c6c04989a90f6209fc4d180d5069e2bac1c38c010762100c28184cf097109fe080827f128224041538991016e0e041ef83cd0c2a2aec1ce851d029e05fe069817e879b040413f8a8d12810a9e080802917b220f452084870203266c453871513460a9c04989a917aa20f433585ab0c2a16bc5168101132217f45d7840906b20f34014879105e22fa44d78a95087e12144a0846907be1f0a1e6c99b114e1c544d182a7012626a45ea883d0cd616ac30a85a9144204044c885fd06b20c3c3c882f117d224044d78a95091a25041e6873181ba315238ac1011322024c4d487b1160600a21bac34511290a9e05d8900820304044a0809306ea26a2080c101114e268c153883d136216ac30a899b0bcf0f7c54f42a781262f544d44101812626a41a78387062e040406b8bba8203229c5bf89ad012626a43c4894115d610240a780bf160a00ec2d88a8b178626bc2258a1880cf019c59c40938126229c0808be71321040604988a713360a9c4d18bd9107a09fc4a083d1064a1bfc30a86130c362aec2df84491202182c1bf81008127179c398883d13360c9415389a3012625043a185af0b5628b430a85950f6a0ce417a899106322c92049c731107a266c15389a3012601840a98b5305e61c544c8474380562d5c4c845e78e6220f415389a313360f44192802913220bfc175815306aa25042f386130c16143c4804731854e268c2f386150b56292448045e7854e268c634899a820302dc080821e854f266c3a18941054e20f4049834510960c0433483f70b720dea153c5e7114e1d0c4a0800d12021cc430a85ab006e02e40a78b290af60a9a2f3c5e70e87266c3a182f314e20bd44c847438e86240437086150b561c04453831f01aa1b8430a85ab0e022afc4534743965226422fac0111525115e60a84568bcf09fc4a043bf8aa62642153c029132109fe063849d00ba00a45a28990845f13341bd410181c207fc1df8101020609fc1208215054e17d42f3822e8e2b2cbc30a85ab18062402389cb9506b20c542218b308bfb0bdc5ea883c8afb1114255448793361ef45d680b1032a240400782f901aa268c24382db0acb102403844878bfa180451086170cea2aac1168ac3135d0a46148856484a715f4243424784a6091c389423f847e093c12487148e171c2c3a187470e511e4602a846300d51e2618b8a908f070bfc01640a387f6028a385c54715ed194618e87888c5f0f7c31742b1830a0ac2263c7810f051076207841c83d3131c0f4422f84fe08ba2e8c0610cb51316194865088ff00cc2e8426b865209aa0d3c329034d03d603b80f5136e)) (q (ReplayFast.packedGroup 6 0x132c1124771852629423b7c055022601623a6c01b10a91b6e05d89028c9b06040b1463381861fc22edc00f05ee3062196c3250659175e1c58c708af3053c0b4809289e705e42bc44c38a0a150a24fc4f308d50846617803a83cf127c10881e6893f130c2ed43a3853e02fc31943898a420dd65c58028823f047c409437383262a7208fc0b1023e00e43b580bf101e0dd4408838906e60e8a024c0490d550dce29c8345075a0dcc4e643a386ea20441c48011006a0bd417683a300d6175c02a8465947212fa1d1c539063a063423287a9178a206a1c4c819171e00a21bac74d15d60d3c18b8ad70822127c1c483b0823f047c1ba8815018a203c3a6849484e303b409341218a62191208fc0b106ea2054062880f10321b6c326876f103a0f7432984a702f207c438687090d4a047c090807904e214141d1476f82f207c415d874d04e231e42828653101a12bc408876d95ae288a36dc16d0ca62032326c375102a03144078515103a1444322c1f102f231e21bac375101a1d3453943758cd2191440c852f103a0dd40088b7f102119163a684af10222bac18b850315ad0dd618e857b06ea203c40b8169064a0f5c4fb456f8e7a1cfc2b787228c7f0d043224635860231822efcc051891177629885928257316c2fc812a89cb11140c086aa85d3139c27282e88acb18540b3877c892f19043224465892e2fd2230c46108ca0c5228fc5390c9912fe0c980e8889f034c026441986fe14545a144158356293a104c2090406056218cc1b10f2108d62228321062904de09b816d02d203d4511816d026e05a407a821d0f2606dc56b802912ad08762278235167d04de0b48137082a087418c80770f16071a18cc409006a0bd45d78781081e104c5f88c710b8a08d436d421d92861e1c0e3cbf1046a31c209bc16702d2288c222878502be2fc41448137027602a610e813d041901261898bb5174100e6054803911c2071c405831911da05b443b804900522392024c0a902ce0c6c02443198152059c18c88e508320bd447344198152059c01c88e1083221dc0b488e30632239425f8615171623bc55588e6897f004459b4419838e1eec40541c78832239417c8039005202a401c88e10ee2071c43b8169092a238a0e3c445001e02a40b38083175a2704190893111d211c44738409038e1f1224acbf1046a10ae6388a2288331064476803911c202a40b6887702d605fc47144198152059c18cc44506322fc420a849481e313f407840a98152239a1cac707025e1bd20cdc41f05d902a601c88e1033621dc21588ed095e239420c83950b5618545ea8b27015223aa1cac19b083200e44708877085623b425788e500762c9c1ca44af85ea1eda215c19b10ee10645ab88e505ea004418683250bb9106643b803911c2202c142c06b0b45066e14288e50636066c215880a850b066c422880a8337066c4748419033623a401c88e102920bec58f88ed050a2a5c30c882f066223bc192863f11d50a1601c8b8d11c1066e01c88e102920bec3b6876f17ce23940078b1f11da06545d6808311c6071c19a86190c2e2a5c2d281bd0386000400e819b04f60a7400985de838f00e447082fb0292003c1e888eb06b20bc420d85650215066e0cc803911c2066c56488ee815331a4474403980722efc405403980722fac43b403991ce003417d81c7007223b405488e5061a0c9451b88ea8073239c17d800d038e00e42d5861517d223bc1428bb311c90a1647382fb001a071c01c85ab0c2a2fa447785ad0c020a1418e88e9042e2cbc478851f11d5071e0e38b6311d9071e473803505f614844778be90c2a16ac33581c70152106659488e4850b2da416d41c790ee12bc0e388e5097e1b6a0e3c8770db6004420c88e105ea17cc142818d130223a417a88770832238431a86010c2e2cbc47585f3050a1b6c55588ef092e085c47882b90a62071a31ac16710ee00444bb86da883321dc00886db08321dac17b86350c2a16ac2ff87e302ce25da31ac87708321dac17b81b700d62fa434e88ee8833106430a8634883321dc1ca82850db617fc0f881930a9e1064472454f80220bd44bb439590ee1b6c0b683950ed618d46378846872b21dc474816d0fc616ac30a82fb00860cd41ca854e908f185430c8a77152e116421b8ad902f205145b6463591d231a42eecbd511d512fe20a8a22895f23b4257816d11c112be01a8771095e1b6a19bcc39146508961128a6083d312fc19b8634812307a42ee809084df09bc513426784ce2fb241ec4d914b611ba417c2fb17d11fb619387d2875f065c06c8539075d1fae521830c8fb70ce454247c3883609d23e0c3ed01da2ab23dfc2a1037d1e6e49d879b1271193632686aa8f631ec445c42858fd61f6a141c63100d50146142828300a11ef6014898c8f632c8c4a9474992ce233405989268ccb0bdc3a444eb8cca13aa3cdc3d507a224da3ccc32108d11e5e40a88010172210a3c4c33f018a02f443c43c9861e0f2238acb0f05511c4e14280f08d431b9c2b486e88ca302fc05c88e48c9b0c443f6461d95e201da29ac4e109c61622243c487162203d2243c5190a2e279a20ec4390975048e091816b02da22a21cdc39b02d205bc4d2439b914205ac46a433f867e0e6c499841d12f2187420e89790a6a226432682a9090e20bc03b88af11e510761cd8933083a) (ReplayFast.packedGroup 6 0x4a62b1859d01d6016204fc255049a15d2028c1db058a0cb403b8b8b13c21f840db8567093a23240b486e50a9e16e442f83cf00c2027c02880a10252053432d45b980ee2e2c15081b70ace153c42f8061013e01441fb87228a9f2e2c24e88c900ee05a41508b0c865b0b145c587e109290b160ed8b8b065a0c941eb854f056216e2028c051058916e61eb83250b72127445988d10a32008405e88868b73004463a86fd063a1dfa2a7c9b90542127445f81690666185430c85ab152e1f8c0e18a3f10a90cb62728b8b07ae0c942dc80cd0a9e2344353832d100d1a9e4e685da8a9f0ccc30a85ab186e059c2ff854e8b73064c2dc8afd13d116e606688bf066618542d581930faa07c42dc885500c2027c54d8c77151d16e6524891883b72e2c0ed8b631331077617b8a7c83b7076c0ee82b1863a1bf2025c05d009507765c581dd16c6268419f82b1093a2292158c5190d4d0776596898e83b703345c582b103b622940ee883b065b054c05082f3065a18542ff890483bb004419282f7139a2e020edc0cd0ace2e2c032818d056e076c0ee859d05ea0cb430a85ff0b7225e400789cd05b516e62b38787081216e423542b19716263c03282b1098d1da62b1859d06a50efe1908183088a23ac23783bf0a0a296239bc741050e1c8a2fbc5190bed0dae1b587368e670f7451246e58dca27f2397c3dd0e5e2d7418288e48e5f0034008883f0eee226442a47218e421cbc2b687328ecf1e0425c46e58f1e280a350c6a10dc9080e2b1855d040612c4530437186ca0dc4175425b82d2096a39ec0350f2d12a617b84a88c5f26443bd45cf8ace18ba025c04b0cd904c604d813089b70c742e743b3881e0eca139c32704e5121e1f88c6a8093035c02443a382d20e8a19bc2f9066d09162b3848683cf09140f341e989b607a238bc2a9128e01da353c37f00220f442fbc0c516b9165e0b485968a1303b42fb44b589c6142425c4239841612d411c8bf083bf077c3178717141e257a2b4c73d0ad21cfa2dcc5b90d4d1c76428866b1175077e0ef89ff12c91c5e1ed83d312b918be1f1862f07ae259a36ec6dd07a60f744ca46dd933a0f5c4c946d98f360f645ac402d8f02021c01646b7823601aa09ec209044204f22b4c5690e811a9e35386b70ada1aea36bc19b116112460088b5c847b1b7436c823d0dad0a3e544876913c5091e1508722836b0a3c0da4159848e01da09ec13d02b10a3e149828f0921092e0be813a827b287409e42478ece2864461424391862744462423f847e092c123871704861c72544c2fb05ea215a11fc295047e092a540c3d9104d251e1ec83d1128d22c662882ea83bf077c4584649853e0f64324436385da0d8c1784a7b85ea20c253cc1830f1929ce1ef8aec94d718542d58700946b29ec524432f864a28d41974a6786aa0eea0adc0c902b504461c080bd0221294653d8a9e949f0c9447340f181e2014a520c2f3165d28fe0a285d094530f7c4e345d38ba61f4a3d1c29f0f45289e04989930f1e2652512c0c518e911861c684608cdb0c84336479f87b61e7a50cc0bd10fd1aae0cb86aa93ef059c0b486ab00ed08be1fb86690d6a025c1a2852f045d27562c18c3712a1096e062825a87c30a941f0810293a30f4c46549cf8df225ec01c49cd881212fa4e4c2a507c21c8a4e3c0c10b0616c42d78a970b9a0a94569425f80ee23a412f893684ef025c13b49b78dc221aa3cbc11f01761e5a4dac16f02da0cfa4d7c0bb023d26b6552883e8f7f05a43df413186060d24098421182da08424d4c16708122b824d1c4131741266e1a4809b00f1264606080bf1395260e0b480bf04211db610e876c93030fbc611837709e22d824bfcaa5067d083e225820e87330f441cc497d80e20f9213bc34904ed1f6e3ed8280920b07c40648079067230fc25f41b9870206e2221c443120905360a68a8e92f32efc4034977913e2c9c44d496d977e21224a5c34508070fd420141db831a076a2e3cc0d0b8d25261ef8941818231d22c7c51d0b1e12ea499c7a7067d039e1e880e6925303143f8492782da0c32010c37f07a20084634412b87ee04aa487c14918ad242e23684710a621292336c1830cd924260ca88a790f2111445343e587ca0832482c38b062924065638abe91e72a9445444a9801e12a2478c40911df11140c087a691d323a404982a3067d1f6e20487da8b170a542c548ed8a3a2a8a2eec3390fd10ae615c85dc91d70c842228a2891d30a7c5d8480f818602dc407429980660a62473c01105ea0c32073c37f01cd23961ee8c7491c7140c1c648e188222ccc55846a3817600e2119c233035a058200fc6a3003e1fb2458c62f12d912660be8b4115022c220d1c499034522be5aa8be8914f12d425548998fda14641ee8020912b0dfc1e8839c90f32fc453c82350a1a31c2336c4450cd921de0c789c0908f2d8402c4845818a2c6a26ac4d506f50a462468290903b11140b244d589aa12e210bc2f5042d205e014898a86af0d5c265480b80aa06643e182f08f770bfc175426382ca098c0af453f8576164a27fc50515f5123e05f816f007504f609e848e899313fc264853e8f6f00a444d47a986262cc23c9c1ab00a91b5610c86d4848f093c123478780220b6a32ec3e90cb90b062aa82c08f0b00cc58044cb864e2992036c0f300d90e0e1948382844b))))) (q (q (q (ReplayFast.packedGroup 6 0x3de4f788d7141a00444bd85ab0c2a085a06cc56703be224c4b8895f12ce255401c8011064e076a024c1e902020122066c53901b213842b382070416138c164870a8093012402580f703d22d8c0668203046213942b388e9058e152418e8b8b0e5213642ae8a5b08d212c425b8c308463080c2a4831d0ace2e2c41e84e5058e23a43944203971623245c58999124617c452b8700819b2d8c0f4831d01ee01240258567171627843e589870a920a9410180d90199080e4c389e10652152445b891107b617c41c280e114be17220e2c1c500a507a607b83db0096159c1fe81e9031e2fac11880f7009207a403b82a30096159c1fe83db1716080c1ed8b8b13fa23241bf80c30a321242118c0f70092012c2b383fd17162d8c11841e9809203dc025856707fa07a45c58231049215241ed87690e8109265c589fd1332020c464802b0b5e17342f8892284630f6c2b3898713c20a94101c5490e6d07a6025856707fa03dc1ed8049171606340ec854913fa27840f48083119107a61bf854907b600440608bbf10be26c45ae85af0ad6173408180e1124507662b387370e820a5452d859d0ade127c0ec40f78092012c2b38b8b12c6152407b8b6309ca0b1c12f82c50e5103de2b383fd03be2e2c4b185490e6e1d042b18b7514b6167438f873f04820d4c03b40cd858e07a2024c0cd15c60122040c0f7031d01260248081019a06dc1eb804b0ace07de1fe81298106063a040c3d7010204a20f4c729030620f2094c04b019a01245c58795064206dc1eb856702520364163894d05421c8c0cbc44503062eb41d2846e82532e2c0db856707fa020c1638247129903361248049036e0f5c025856707fa1acc0358781093102060d38c5e8093012404080cd02022e2c12188a4819b2fac0258049010203340cb82430251065e5c58243112d036635580d9032e26fc28f40cd971601240408243019904a618e8b8b12f21ab425440f7863a0eba066c8bf10ee263a040c04907ae012c2b38b8b07fa03dc0668129031e08ec0f485490e821cdc2b18b75050e157452d808083d3020c452418f858e23a439141299716090c49f40cd87ae159c0c781e907ae04a419283d712f2003c17b80cd0666063459b8614831f0c941eb820303ed03de1eb856701ee226c49a898f064215243a08737107a065c47440f787ae159c07b818f03d315243a087370ac62dd4143855d14b60a8c040c29b05261c7c27a856f01021bba0c7c129117d03de2b38959111a1524190818f107a1d02040c0e101ee08c436385e906d20dbc30f873901021cd2066c3d7064a07dc37f861515760334094c05f0d65033646886331165012619283d700962e2c066804903d2090c00887ad127e0ccc63a8615017e16ac19f8129186d07a61eb8b8b177e090c0f441a78a920c941eb81a683d30044192825b03d231d405f896d0f6612a212dc011105a0bdc0ee89a917010126066832507ae2e2c024898f040715241014049864a0f5c0258b8b177e0124121c549064a0f5c101c333034f184c12a81a70c16066420d805907820bc2024c9590faa21540068c75017e26e40c6804883d30634008833318ea185405885ff0e961af428f412982ce0122066c3d70096159c5c583fd019a15243a0828714b6080c2b740cd864a0f5c0258b8b0252004406689a1128224fa066c011064a0f5c5df80cd18ea0304059892a819b0f5c066412992b2263c4f48bbf018221540068c74819b0044192896b105a1bfc028c6150b56273a025c04b05621394025c051019a277448f812900962312094c9f902520aa405e801116c626540b4803d0b6217bc5cf825a82531f7424a40cd80a22e2c066812903d2012c46641e98252090c02582a90e2a07a44414243893a235a0f4c381113104a61548567006a1c5409482a102d200ec2d885ab152e18540df819903d20044121847918be0bdc3b9806100a907a663187d313c904a615481e9025209ac5b1899c84d70c9c008873283d300d438a82a9131627945df85190e5d033602881e9019a1d9424a41e9819a01445c581e904d600446378b3c84d700442b38b8b141a24bc1ee8381017611140c0823316ba158c28880c90d420dc43714243842e28320f4c9ef13ca24543f680bb0c2a16ac064871d00c21a7a0edc0bb18e904a65b189a680a3014418e86fd09ca01460ed812903d209bc02885490486012c461424380ee0f4c2c2867b15761fc424e815883d309bc0948051019a22dc16680cd11860dfc3b1856704861d842a48b8b10fe11140c08233082a158c2fc86cb0e8203cc1b1811506e2106c0cc874504d6137c36a8355087610f42db82eb03d20daa137c05103b604a41378077054215245c5828d058b2dd45f8428d806a0564374872902361aea137c26f0fb21252137c5490ace2e2c1e98445030208cc2b1874104de1ba405d8779092909be08e86ba83b7076c124c4e50561076e0948b63058a04a45b1898713261b7402885490ace2e2c0ed8077144e146406289290c56183c5f885750ae60a3412487470dd21c6c282826e83b704a45b1899300a215242b38b8b088a060411988f70ac6076a196c257070a2472162c04b113909561eb83290a92186430981a70caa182c20d8b2b05e20c2c53341298ace2e2c094805107ae15243a0814d18bd076e05d80c90dd105360d3841b06c5) (q (ReplayFast.packedGroup 6 0x4fa0eccc610a4904760628c73108902861fc85330a7d00b61a481cb01420c0c01f8a851672174438882e9130a09dc098812f005a2b5c03b811d0212156c0b587090dd60edc38741cb97ce072a034c2eb05da0db41ad8361080201a426a41cb82320442094c48b05e1044603580f0810f0ca4305860d077a2aa41a1407d88721a0c33c407b83be1aca01fc07b102e00fc03d89a500fa2f9c41b82fb010e044441b88a1001a09dc15489b50a3a1faa088c06b039501f64d28085153201f2043cb29133901f64508b291276267436c80c1010e269c1938c8518ea184c0028b7111f501ee03d81d900f604a4088803f00fa00a402e87e510a21a0c02a891513ca0bec4578aa080fb00fc03d8129022200a406689f110a205b400686370236052417d8b0d01fe0c3407c85b1079e0a540cc85110b3201645bb859301ba24540f486cd075a279203dc1110c5a00fc03e812910d6285408888d5001a0bec0f38a13105e11e430a839b0b5603d403d892d1492282a03ec1110c5a01f209fc2810c0a163a03ec03f0252044403e876511b2200c1fd82fd05da052417d81e70dea082409f8a83078501f601f82d3025204440b6820305fa2ca43838179055201f4437886303ce12ec21c886c84070bcc17d8a7110de218c0f3886d087207de25d8277055107a6274843306be2e8a0dac44b15ba079c55881b50ac101f60a4800d02360e54493807d05c1079e5528add01fa2b0c2a88b0682530274088c11102522f9c0ec4129822204a40f481e7007e00a442881f713ca0754154890f152e18644178b1713dd07de17d85e707be185430b8abb14ee169457982a9072e0ce43f4891483d300a44aa41e797b20442094cbe7022304a408881d9805227b2088c03f0252044403581c910d5072e17e86ae822300fc09488d50fde04441cd81978eda03d2088c96f164e282c10d8327069204445094129807e04a40cb806b019a05b425785a310a1065e094803f032e22ec17a828306021aba0cbc03f025212bc4aa816d0fae27bc631821b13ca03ec15480bf07460f342148982825300fc08c806b032e072c0b682fd00aa0bb40948a39105221b457583270436218a0e5c80303930bf443d419782322e5a094c16d0b45046e52886368233021c18182ed06922a144c2884a810f0c0c17582e902220d1c1b084470f0606d4043411186060ba40cd8b25062207240da820c819b00a445d40698a060d6c2c48507096a0c52025c3f5129d00fe034803f1402281457189950fba231402580cd12be04061fc8666819b0aa40b6829f161a2c9c42d404b809601ee299863e80972654462816d02f2012c352403f807e01a4066807b140227e4154841d118a0c6c080850109fd01ee500817f00f503364fc8995140203340bf82a90a3a05ac0bd870c819b280421c89f9118a01ec25d82a880f72654462816d13f2033454c885b01fe06645bb891f02f201ea066c995118a05b44fc895f0b0616c4545808198de2f0a01fc069007e280c4ca8aa513f21f74040895f019a280415480c50222216c31b85b10b5e2a2c51682810b1e102419c82fd05c504463ee86a881030aa428889f914021f7404080cd819a2312080c54305962cd2066c31b159a112c57d817b0a0a119a040c0c3053e05ac58685830976216c2d885af06162a2c51687db073d01ee05d86d2807f280c4ca8a01140a0204154816b13f21474386803f00f605ec50082a90a3a2314062808f8dce047435c407b932a2804154816b0a3a1c340bd899514020aa40b588c5089601ec42d80ff033230ec4f5407b8a3a0314373873f01e6006435c811b0232042439386c90de20a7403d808e807f28044fc82a90a3a26544af80c30dce05ac38680db007e1ae2040c6450fad01a601489dc80972c9c03540498ace012c0248069004e0204066895f03be07da040c10100d2159c025802702520f8c08880808253040401380690096159c1fe83e30ace04a2080c02700d2012c08080cd819a19b2088c321032d0406034804b009224ec2b381df07fa040415482c7048d0406041802780d201240258567004e257c4628995054a040422284e513ee0b1c0be87028203012401388c50096257c0348995054a2e2c50189dd0ace077c1fe89f9031e1cdc39180c10056152c37185af04da09a413085cd0e7e1c6438f81e70209009e013831d0dfa1394013c04b0ace0ff408083e300d2063c02580690ace0ff408083e3171601240888699064e072c0f488a1119a220c15289c90fda02dc39b86150dc61c4c14c826d004e016423b846b14721cea0e5c7d1092904464f788d7141a0bd43a14101809601a40248b8b112625c449d8955026e0c9c473406982020ac403440f7801e03da080c4e500d103de17b8b8081b32e1431d40698092012c2b381df07fa036403480f70ace020c1548ab505461c8c0e583be81ef012c2b381df00922e2c4b8895f12ce2554414832705ee020c154811100710366025856707fa077c02480d90e2a036c37140d99716012c02480d90ace0ff40ef818d01ee27744fc88c504ae030400881010ace2e2c143818d0dc609b423582250ad104065c5818d03b20304391856b16b903de07b8327020207a44668883016e0e045df8803001e0bdc37f8b810c2a102455d836683d300441ab80c10e91040645d89e501820d5c0068bbf10a1) (ReplayFast.packedGroup 6 0x18603089df117a03d4091807d12ae02fc53f803a80fb277c48b807d0a6e27ca03ec0f5117a02e4091803b0b56185404e882f10a5006e02d8ae300fa0444056803f064a01f4014805b005a006c0308857118200340b68094803702b401f832500fa00a401681230036215c460800d012b2a24186401b805a00a4056803f00fa016c04a87fd0a6e22fc43e83850066048c192801a81571a6422b401b8cd21ad404b8511169a2204545868f0d0a1864096833100361a2a04ac05b005a00a4056803f00fa0fe409183250a6e0254058821100760bcc2d88a970caa02ac029805505da041c0cc841b0d3606f413a874c81570bcc3c086b702120bb402c8141015606b408040958f02025402a80a31611025629b878107f202540758113009e2de433484ed174e170a04ac05916120afc04a8126815b01f4014805b005a00fc4f1804b122201dc29b88b701720e14426816d0fc616a451085b1151600c44f0832908722ea42d086830d0e02b435b82410d2101f602d8adb00f9021e0f8817909e631dc213407d80fa03ec02d407d80fa00fc1928029005a048c04e810d0666185430d85ab0892021c454887d15962232043c03b010e02cc3288902821b0c941ec888d128600e4043830117fe0bb42d885a90836195451087d712b210e423d83b7176d021e4468651128501f602d8adb005a00a401f809d12a222dc48880b3175610b42d440618a66191202dc02d007e016c01489e713ea277c030807d12ae214c1e88325153e0bec30a86170c3626f455d85a5089222f448b80e108e61fa407a8339072d01f64ef83fb10a60f4454f86150b561acc02e88bd1492245a030c09d12ae277c18082eb06aa279c1e883250666184c305850f122d016e016803f00c206d4014805b00fa254c0fd86130c2a16fc58b89e90872244c07083a117721a240588901009e1a0a03ec17b00ba31fc352816b1365016e01481b5005a018401f810d00b605ec58b8c690c2a185c2d286190caa16fc309837f07a207a421c800700fa000c1018b710d3205341b1841b010e0d0c1dc81bb0d121c4c3484203956620420f4c9590de6246200ec1490039016e02d81e8821b06d4030803f07a20174029810d0d65007621c8007000600720f4c6830d02171c0bd8b470d4a02c422a80208397150435c41b580c200b401f802913b606d44a88b1702f627840e5868312220384344804f0f71072e21c8329039605ac03b8911016e02943c28623045a2dcc10f41cb88720ca40bd837f0d1a2f1c1578409144601da0dac05d18fe01dc0b5891100660dfc58b817b13c21a3c19484f6829f23b411b828080c300a40da814f007e00b40e588b918d2184c30583d10ebe0c94030888d14da22a4279830103bf2c240ec407d8d1e1a3422b40618ebe1aa403088bf0d0201f20e5c1b5029e00fc01681cb013a254c0fd86150b7e0b0c48941cb82da00c419283d106fe31a410d85df0c2a00142d58457005e02744ac8aa5128506d6014814f007e00b419181cb117231a430b85a50c260dfc3fe81b5117e10e400380031565072e01f814f005a0c8c0b683250396161c42741cb80620c941e8837f0bbe00140068457036a21520a7c14f005a00fc01489db013a254445b816d13aa16a41ea837f06020bb4175841b06aa021c3eb89e0829f00b401488b713b621340b680ff0332016448880dd0d9900b65f38b29005904fe1e883d912d100b608c802c825f18d40ef402d825e00b40e5813f007e053c07a8325066618542d581e9119e21940b487e283d303d4017880511ba079e17d82fd07f61caa0e5c13f025e00fc0168277029d057e2d482f3074d053e03583250666184c17e860b055a1abc1bf82fb10c904fe016812f007e0c941e888cf10ca00343f382fb027e0c32001c003000a171a097cbe7023200b401f812f029e01ac0af81c91011057e035832505fa07243fb83d903f61acc30983f50c1620041bf82ac829f00fc016812f00d60bf435782fd02da0c9453882fb02660ccc30a85ab0ed600ea099c3d1150104be0168133007e053c59488d318d2185455d837f05fa202417d81490d261a5437a864f039604bc55388de829f00b4099803f064a2ca40af877310d20ccc30a85ab04ee00bc0a7415f864a057a0ecc2eb07fe01620e5c2e30d2a1a4c39683390b8e114c1cc41af8aaa07620afc16d0b0d04ce17e878105da01a41888197012e0d24081c2e314722ddc03c813302bd01a617e82e105be105c03440ab8b260a442c8402d97ce2ca4016803f0156282408c896113f60f5446380c106fe2174035800d13621acc17e8b5d0b5e14442e68a2d0b2a0ce4029805506c60bac17180dd147212341b2858b0205065e17e83fb179a0d2404b819b06220dec0d7810189e20832055c02d141202ac4fd87df020102ae0168a99118e1f7c055813f82d2065a055c8c710ba03fc0cc805901ba1b34490402d839618b401640698f0201a2016cb29005a072c13b807702d602ac3ff8859018a04fc01d40ab839609dc05588cb0292230c03b82fd07f60bb420d8349012e0b8c1bd840909d20a0451d842e815700fc0e5814904ee01dc0b58b0d0c6e03fc14a85a9033228840f3807700b22ddc06e832d02b2247436986cf015604b4116823c83cf18dc09fc5af145a16c454582fd027d077e29282c083b30764160413f818a))) (q (ReplayFast.packedGroup 6 0x151210bc9e9064e010c30a85ab0cd6194c3d841b5917222fc329888d00da22f418e82fb042e22ec1ec8335034e2304297849b0369085e18e875f041b0e1c221831508820fa41ac8be10c521ea20d2c3e90349080e02589f482ab0c9c0aa41bb864e31d20d9c2eb05e61b14405411d834218e432987af02b9044e18b834f15d62ba41d8403f822600fc4188be7007e044c0d987f9023a0c6441b411d901a0e045c5883907a204744bf41b3822600fc41881b30c5a079a0d9c113007e20ec41887f9040620e44068381017606ec1e881b28407044c01f8b6b106106ce51b8836811f2e2456b835d05c100fe0d98b17007e044c0d9889b001a0bec047898b152a24d4212897a811f0c941e8808e836700fc089898f0366080c62389350bc60f7c41786150c322aec2df865511ea0e0405b839d0a221cc420d898f06b20c9c02c81991472122c13a8481131a151c3cc83cb07de1292101c98f1316080c49a88f5041703841938008840f069c265420393160dfc1e8898f00ba12744c68439098a1524020c4a1008106ce01f8113131e0c9c44d81b313161ac441789bd0c3224d40edc655090d06ce01f811307a2226c006898f064e023e0ed88f4807f044c047803e832f02b424184f10da1023e17e8553172e0d2417e819b0f02025c047805902b72ddc07583e4811f025c1a482fd0aa60bb451b8b8b0f0206cc242802d032e0f740ad833f0a32023a0f4c8a5034e228201fc03f03cd02f606180bd0071079e17e82eb0286154c035419d8302079a01fc62d033a28dc22884a1007e159c1ee851504ee023e1c787890a82023c39f419d83d2228c4d5819d11f907a651b838f05fa0bb456282a7071a0f9c286881c83cf122c51c890a8227072c08941d1807201b440c41cf900a01b43fb41cb8f02068422641c98a42201a010c80510061fd428e80bd004106ee018832708ae001463a41b5888a22b20a6ca69029906be0e781d10455067e51c82f0833b28d4417415f87a20c942d485ab0c16185452081d8829b0c941e88a6e823b05bc08e414386b203c2097c38118be115c30a861305a20b3c55d867d073a294c28d85130959044e5f58112825b0fc452e411980da194c41141138226046429088bf165a04b4446411982322cb4411852110aa01b45a54119825e04640978b630a4226c42d78a2d01820f7c17d89b913e62c744de412f825e003441786150b562cb44e7412f8a42194c4ac412d80da2d8c45e4119864e2762089cad9033e1e044b9410d8cfa16a2084c4710a6202b203dc0ad07fa01ea083c4c313d5040625d830b023903ee1a7862081cf16345ba823e819f05a40b680f480df01bc09c40ad894e2e2c252409582d22c2c01d407d87ba0f5c505406998fe159c12281ca80cf10343e2406185660aac106405b80b626cc05c891280b7031436d402d803600b401f8be70f7900fe00d802d00c2006c01689971146016c49e803f07b20c944cf837f00ce20e403589b102be26f2033c01b005a016c04a81191319016e016801b00b6018659487bc80b700fc00d8093005a1ef44cb899f07a22a640f38838805b006c0168041063601a40494041807e006c049802d00c2010402d806707b20c94014879d13120fd418f81fb0d2e184c30588f5070a143c0558355131e0354610852a80cf24e449a832515b6307c40f404180c200b400d803f00b600a449a802917b220c4192837f00821854309861715761694629833f00ce263c21c800700060bec16b4067864a0104309860b01cd0186016862d00ce00fc00d8093005a02b4030879d1312033c02e8055035601f2030c06101f60c9460f40fb8fca20d2056c03f0036024c016806107f60f4402e86b280fb017402980a3151d019e033802c80c318b402d402d803600fc030807d005a02b403587f90052072444d40ad91120f6419283330c26182c30c86550602025444d897706fe1eec0ec82ed06aa066420d83bb04ea151c56e88a4812b0a0c5eb402d80fa00fc030802d0036024c056806b0096025407d82fd014221ec41a40fb85fa21ec40f4095812a0c9405080fa812b24d449c881f00220bdc04a40ad80fa018401f802d0036024c08c8029126a02840258988814303041ec8325043631d40108455000502562068c1880fb01f401f8061064a00b400d8093012a02b444f83d10202226c17e8095113e0f441bf83fb057606bc34b80a082030cdc3fc40ad805a09dc00d807d007e02b403040fb8b362622056c325005220c44c488f5001a0f440ed407d807e0184016801b01262a6403e40a18d32115c452407d8f6e01f404ac0a106da2fea03ec27700620aec19283fb06021554097859b131e26241bf83d101550186030801b02222f5c1418119130d018600d802d04ee016e0148986805b006c049803f005200b402d807d00c20cfc593889b012a24d203ec09d005a016c030cb29064a226c41889b50b0d016e0168b29130d00b603e806100b6222419f889f018600b419f405b867e016c49c809594fe123a03ec07d067e025444f851d0f12008204ac325067e26d402d89890b0e2a6441a407d930e227419f89930f422a64419800d033a065c4cc4061867e264c44e893706fe26d41ea811c80b726d41bf83d1023900b628e8020803700fc016805b0052006c4fa8ae313be0c9445e806112ae0f6448b80b30285) (q (ReplayFast.packedGroup 6 0x2f404f8043004e00fc07a82cd041a072c01c8195103621c443687010be60c941ec85a905e6182c5c982ea807300c44168821007220ac414832708720e145cc8bfe81eb02f404f8043004e057c410884900da019c07a415f817a027c0218027007e2f2c0e580c70c7616ac30a8043004e027c0e5803f039a26ea08bc327170502f6013809f008600fc08b8beb017a05dc0d082f502bd06560e8806d0bea21aa0afc1290be618ec432815f10d505de0bb87af0c71045e0218beb022d02f605e8843104e02d440a40bd817a203c4104117813e010c013803f05ea2d8c08b8129900a1fdc03681c8822f00442f9886501ea2064415838107be2e0c2fb832710e6068c43840c78172047a04fcb2d0087027c571803f0052009c41a8043106e009c01f82d314f60dfc1e88027013e2cbc30a861b157616fc2248bad010602c4063880d067e0e7440f80e1022e07fa021c027013e0c84221874f0085027e1188027007e1fe4008809f103e04a441b8a93101904a60138129179620d2094c027013e207c01f87f9002225ec2d68601025220ec5c58c2b107104a60138129007d027e01f802903b6009c3fc803f05a629ec0138b8b10760c9c01f8011032a20dc0ee809317d20f5c2a481bb0c3229f43e289d30162183c0b384090672027c12041dd802214bc19885650619065618e838707da06520edc027007e2e2c41d883502531fe40088bdd10190106250802c804f046401f8029004e04a45c58119007e0b4c04984a50091009e01f8119171604a41228041004e03dc20482f7001e274c19c852f14f207e2013c119004e01ac09480f0804f04640948b8b004e269c4528245008200fc00782f70196076c47f809307ae077463a89d301ee059c05c83390812090631e833e804f04645c58129048a010401f800f05ee0b4c06581db0126009c5f489d301ee069c30a81e90672102447d85ab0c7630dc22f80b902ce24ca0edc3f90a5e19043104067870e0c740d2865d0a520d1403341958c4e2102094cbcb0083046401f8041005103661ac812900b10106020807f81062422021c195175a31c40384041823201fc03580f1023201fc035803f0082227c44483df01b2010c45140d9823200fc17b800f1716229419387b50c2a17fc16c82db067210243ae87910bc613f40a0822302fa25f2020c04106ea24e44d08aab14d623e2020c0291716003c17b8743008224fa03fc119007e036403f80290232024c0ed803e84570c9440b41db85a62e2c048c4a5004d01fe08c80d9007e003c17b81db113e024c1ee83f101e60d6404b80ad0d8e1ce4641807f067202441bb84cd0e31076e08c803f0456076c54a89a083b70bdc0ed422b823203640498119007e003c1f880ed04560cfc1458097019209c403080590282178a0edc32717d2076c30c422b87ba17dc1be8a5c81b308ac090803f023208ac120800f05ee036444f875d1142306411fc40903fb2d040fe824a81b3046419f803f045609045c5823f1342036405c88f8847f08fc122c327064a269a120c22b024209020cecb8b0f2229742f1830f0339090611583f301da0d6452e8a87071605f4255423d94ba2a1c1e583770716094c11e423f818a18ec2d5861505ee0cc211ec3f301da0a2c1ac879114ba0f2c178830f0aae050423485f909920dda118c029007d08ae01f8225823200a20dac49b0a5e2b3c1fa846f0a6a268a0d9c327064a285a08cc119023904ae12a8be881a303443c0812a829717045834119829606840b88ad90df618e2033c77109f501465068b8b1415010e00782f700cd01060288aaa807f0104021803f106a2ca4418404180822c5c0d940418086046401f8989036601044c6879d0406262c4c787e5126a0f6417d8335034e024c06a894a8083263c22881d713161f9449a8207008106ce021803f0232262444d81b305f62bbc3f185870b560c9430a898b18ca12220d9c1190086226c01f89890f3a263c193882f0b0e18540b385ab0cd602c40d9898d0406262c0d380930a5e0fd426d85270f1906ce08c8043131e20bc01f898908a212840d98225131506ce3c8865d06b2013c0d94119836a2c5c08c41b59652010c01f81b513420bec2288be9094228dc4ce8225834e00b210fc2070059086e4708aea842f0c5c22581b10d3a2ac407e806b17b602b42fd4119965204620e7c17d17790466021803f113e04640e7899d064a2bbc2c341cf80860c6408cc043007e04640dacb6b133d0466021803f13420c9c44f87a50b0e1db44da4043808600fc0da884f02ea010c0da85211696046442a41b597ce010c01f8b290369072e0e78806836b14840da8b6b10c906d6433806d0ca6209a021cbeb008506161f48223123612e2021c521007e072c0da82170f02010c3298959030a27cc101821a830b194c4ac8185043727bc0a88918830b194c4ac821b137206140a58c7a84370bec3c0816f091e161c2d58c63148618541c385e307d206942888c65062a0ea4283840517c1010e10d8b630085083631c817716a228aa101c31d0419010e10f8225008601b44f682070405010e112832712aa010c0d3804b12b50896193800d044a01b44f680f507b202fc63a422592ae250c0b78586843f0c9c35885e3034a0cc420d85470c2a18642d586550cd611ec2408651086e10e40cc817301e9086e03284c7057a) (ReplayFast.packedGroup 6 0xac58b89f302f61e040db861900a216642f1841b086210240388c350276240410480a8807301fc015c039165200ac02d82fb001600fc467804311aa2cbc1bf8615008a16fc0d880fd01ba22ac442404591aa06dc250804511b5016e005803f036e016c34e81b101fa01ac3b7811501d62a944f5820f0a6e286c5838ba7083e02b457a8a0680c3002c01f81b7042d016e01c8b29001600fc01581b709421e0401c804302aa006c03e83330c2a16ac3f1876d019d010e51b80398056002c01f81b7004a0bec01c81b101fa2b743c880dd0a8e27b40218917070a0cba01cc02b001622f401f82fb001a06dc4f9803908f220bc0b380510bc61e4451c80e880a300940db805a80572dac5c5802b01a2014c02a84fd01ba06640d580610016014445d803f02920bec5c588bf117220bc09583d106fe022c30a861911820cbc1aa8abb152e16642a382f10382024420d82950a6210cc274858d10fa0fec105888c81a3002c5c5803f036e01ac088800b007e014445d814905f62e2c45f875f117220bc30a861915762a5c24a80919716002c45f8327007e22a45a0819915f20704127824d11290146005803f02920bec5c588bf064e06dc1da85e30f22106c0cc882f0c32185c54b86550b3216940e0848108fa10c4219800104fa10f425e856d0432137427586768057002c01f8b8b0122318c07b802b01a2161c4f4816900a226e2015c09101ee002c01f802b01a32e2c02a84fd0356018605e80f505e203440a1402b80a600ac06e805113ca20bc5f88615045a244c2df88b480a32e2c02980dd18c600344a48587026e2fc411680510cd631d42d483d114422bfc48a40518f0201540d58053151e07ac10e80610162051c230805081ef002c5c58c63007e1e0408b80f70b0e05a424a89b8822f002c01f81b700d62e2c088c0bd09ca03d4252852d17f503de24a802b85f62fa430a85ab00550246005803f171606dc3c085e30f2205042bb81fc80b727b4022c1a70035010e0db802513da0f5c00d4039824627cc5b388bc8057016c335400b8016169c0218039008a00aa013c13314e6218a005c0270106002a045c14d165d009e484800b805606dc005806b1716009c1ac8051033e0152013c00b005606dc088400b811615ec5c5800b004e201c015884902d22e2c013800b100e022c5e58a4f10d9022e17a80911716009c0058867100e0044045886d139a3062045c091011600aa048c2f500562e2c0058027100e219c424802f0b5618542d78a2d036e03140b48b2f0b2e29d4436840903c20ce43c880ed06b20fc404b823d10e9009e048857b004d03d60c088ef082a15da048c0bd004f0bd43c08be90c2a17fc2df800b17162fc45a081fd045a0a240d58409081e10842fc87870a5a0f9440087f5016219d2005c0f5010603dc07a80270122002c5c588d7022e225c47884a8822f2e2c5188539001e0bdc24b40f79796024207ac091017b2fc45a08a2b05122e42013c027064e03dc2048091036e027e22281ce81231e040058b8b0122027c43c88d0813f02443c088790f022d040fe800b1716102451c85db0bc6235a048c32701ee1024028c78103f9002e005802717161e04028809102d2080c04f832501ea02f409b40f582ce0c7400782f707ee0cc44e9861506721df4313865f062624c205ec4a902a21024477890c813f0aa40e388ee8123002c01a8027036e0a143c08b8b04060bdc53a8339006a06dc1698665013e02440d9409f96fa100a028c00b004e06dc00782f717d211e430a816702d21df429c852f0af2069c5e582a8801700d401381b71716114404f80bd001601ac2d1813701ea01440a8892a81eb0bdc3a1400b801603d40b38b8b0192025c0f88c7b097e01e44c2852c81eb0bdc4e685fc817b0c9c07b8409097e002a04fc00b006a009c0db8b8b0f220d6423282f0811706dc07683f10339002e01a8027036e2e2c005806b00aa014c0cc80dd0116027c317866b0b5e16ac2e68615017a1c5c077c16901fd02f637f83250eea0aa463e8970813f003c17b832708f205a409b82a9137a0544483408b806a009c0db800b00d601540cc8b8b06b20bc424583e7096e027a005c027001e2e2c07980bd01de002c1928a4f02d2272c1e8877f18e9002e00582f71716114415480510fe600bc0b48149161a16b4589829d052e169400a80130402022c58a40ef85ee2fa430a85ab0cd602c4193800f13a60ce406cc781012e01e40f78bc0817b00d401381b70f2203b40cc835901b214241c5809f8956059c07f402b817a00e40218027007e03bc01580f5025203d408b82f5013e18542d5863b0e02047a07ac0f510061fdc5c58807063a063410381b5101103d629c818d01ea0bd45c5877d0c2a1b845f4886c81eb14e40c682f5171620b43be8840805702f4021802716c604a401f8027008602f45b1811700560bd407a402b807e03bc0218027005616ac30a82f5013d045e5c7882a81df02f40218027007e03bc08b8359040a06942ac865d0526138c5b08c210309045e5e581cb0d6217cc4158871103229ac5f440ef817a00e40218027007e0bd41698b630646045c1ac82050f02198c07781a915a2088c6108847097207b427781af154d045e07a81cb002217cc415811710e103d640085f310c902f63298042813f17cc4db4039808602f40ba803f0712)))) (q (q (ReplayFast.packedGroup 6 0x1640ec80dd0012220a009c8d70a1e221a005c1b708a2002c00f8040801706dc00082ff010a298c19986130c16114444b88d703b206642e98040800f0bfc174876d1115000e5ea8001800e000c0058001002600ac01f81b708a200743fe8021004e2144192802f07ae215c016803305e6084402580c7107d00ce17582ed090a015402c80eb021e1b5c27885ca805f002c0098001004e2144192803f003a1ff4015816d000e0ccc30a85ab0076031c4d64027801600fc00e802f000d0086005803f003a016c003401d962e001e00580130002001c4288855005600fc0db8451002b090c020400780060e1c0058013000221541938753005600fc0db80070ffa1e440b68199003a06b400a87c101da151c1398659164229dc32b8bc30bb210240de81ef15a900563fe882301662042003c1d70007002c0098001109e000c1e8885106b20f7c411802b148e2a5423182f105e601a442a40038026002c000884f000e00ac01f801500061b7c3fe816d020226b2001c00b002600044288325000e00ac01f88550872008402e80030bbe1ff2010c02b0016004c0008855087221441bf803f036e1144262854900810056009800b0002213c003803f036e311c3c880150362215200acc47001600fc0db87910332004c00087fd064e26bc00e40078026002c01f8001104600ac00a8851064a31a453686150c26001c55d85bf0c16204405b8aaf078a15340ff40158026002c00088230056001c42a8a4706b20bcc10283350c2a186c4088abb089202dc3f48aaf0672215c24980dd0bd62602003c013001600fc00088230ea200ac1938c5f14da185430985bf000e2042009cb29004e00841928307002600040158015146e07dc431401585fa00841928015001600fc009802b02da00d400081b708a201ac51b886310520bb402a89c7090a00b2010cb290042009e1e7801505fa0ba40cd800b007e00ac00081b708a228dc1768c61004e1dcc2b3802d090a120c113805500b2043c54784f1032e16341bd84d1020d0086005803f0056004c0b683330c2a16ac01d878100021db439e401585fa29c451b800b007e00ac00a8001036e11443b9856700810076005803f005605b4108803b05e616c417686550f8500560008015064e0c9451b886c802b002c01f8013005605b400081b70666005430a861906160df42d58a77152e195422c845b007614441c880b1006600740cc8021001600fc0098035036e2d3a019c11310cd008601a8791022a00841c2811e804303ec431401d801600fc015816d037a108c13a4015801600fc015801302da0ccc30a85ab0076177c00280310002115c3ad876d018e2122003c0b7000d004e0008a3717ce004c00a80611001005651b8be7002600040158451154a00843fd40138002200c005803f036e00ac22884a100a2201a003c03303c604bc06f8a4c800300ac005803f003a18dc2d685a50b5228842d88a8b001a05b401c8007036e052417d8b0d0b0e046c07f8ab3000208541828307064a03e40cc827b0026005422c857100b21e4420580dd0f9a1f3c48a847f015e179452282510ce613e200ec0070072002c17d803f02920074022807111760c9419886150b7e2bbc57c819900b2037443e8385115501c6003800b007e06dc3c885e3091a0692022c0070072002c17d803f036e00ac22884a1117e011402888ba808b001c005803f005606dc038401d800e00e4005802b1172007445f8045117631a41e88615157621f40dc88f2808b00e4003800b1172007402288be803b001c01c800b05f600fc01581b708a2007406680718f22178c034c19908361bb200ec37f05f6002c01f802b064a0cc430b85a5003a184a01cc2fb001600fc0a4802b036e114451b82fd05da01a4630819b007216ec245848d005a1bd409e8a830e4100e6003800b007e06dc01582fd08a2052417d8a3705da01a4630807100d6066c3c0805916ee03ac087803880e30bb402a85bb10f501a6250802d0dea159c1048a1d0ac60884114872080b706dc5cb4045801600fc0db8007063100e61a483e4800f2c5c003802b08a2002c01f81b709422f9c01c81d503ae00b402282fb17d2090c30c895505522a5c4874045801600fc0158959137227bc0a482fb02d61922003c02b08a2002c01f81b709422f9c01c804505f6001c5f489530c32185c0a48a970b4a315c4d98191072e148c296898501d1001e17d800b0056114401f81b7105e185430c86130c2e29dc2cc85a519020524003805b005a090c48a405b836e178c20d84310812240c61a8bc904122872028c2430059011600589e9008a256201ccc47007200b2022c00b05f600fc01583df0bce185430b8abb14ee169457980451371001e193802b0872002c01f83810532001c0028ab2808b24642ee8396805f06dc18c402b808a00ac005885317ce00ba022c07f005f002c015802f10a62ca4015802f001600fc40288530f02219402286150eda16ac067873d00750116005802b005e214c51b8c6910d500be5b58781001600fc0db87fd005e213c04f8c5d145500be0058781007e01144288c690c2a16ac01781fd107e103c209821d0ecd01160be84150f022e2c021c50b081e07f201cc05d149601a2015c02b02f600e451e805d001600fc0db81e68073002c01c802b162e27cc17d8be9001600fc01c814905f6) (q (ReplayFast.packedGroup 6 0x3d40468a210b92024403b811701c22f643cf840301d5024622281810a76319a046c0e1070a11145dc80af034e045a017c631177e2f2c0218011011a14f42018059005d02363188bcb011303a424c4085977e010c06680ab093218c202cc0ad0091014e04e815480872c9c04e8303010a026c27384e106f100fe05f8094807300e401f8b6b00a100fe5b18b8b10f201ac005c05503561e040fe8143001500e601c802902fa00a45f8803f0106229a01fc029007e06ac3c08b8b00d6010c3d78052807f111402a805900d6020c11a818316a2058201ccbeb007200fc5b180fa807f005401f863903420be45d7840902e2288c0a5815c8073005401f80390b5e180c31d845117d6054201fcbeb02aa04f407b4039945a005401f82d317d6114419181b7002a022455881a306fa02342f08038811b2dec075408988a207340c6403f88a22fac01f8b7b031900fe5f5803f16f6027a01fc1a117d606dc01f8039807203da01fc44b145a314c0b98076802b0474045801500522fac329801f004b14840c2401582fa00540488415171604440214015823a022c0128b63002a01dc01ec11109290056166801d026203e40088031171600fc00a8113018a05a43c7803d004216a42d683830cf2180421d808d01e6025c1fd810506760cf4071859f0b6a02240be86c0820b0044088823f05b9038e04b80f3171600fc21d801502260cec19e83930b3e16d40448b4102fa2fc40d686c304ce1afa046c2cd01f200c40628011003a05a401e85a90cf210ec2d78a2d0b9a0e0c2d88a97002a044c00f83d50b2a0a7c3d1833b067a070c08280e3011904c60888878823b28dc012811d069202441bf82d3003a04c45c580d102fe03e40998bef003e10241ea814f027d05fe09889af003a2e2c068816d007606c44d785a9144227ac1168675005504c600e8349012200fc17e8b6b18860b8c06880f9081210e40b6813108b2001432585b3135e00f2098c329003a0dfc098803102da2f1a098c01d06fe0b4c07c813302fe007c03b83d5031d041e1f780ed012e303a06dc16d033d028601280a108a2041c318809d00d202160428131010e036a050c0250142041c24c41a98966103c1b941a7845a19320d2c4bf088631c20cfc03b143e2ea20cec0b30065065e5ff80b90c7601c20cac37f13ad063e640823711d9063607b80fb00da04020c2cbbf01a201b401f417981ba07120b1c1691811030e03b80c300e201140b5816282ef01c464080448267027407c862d0265017e02f8bf882c7320428e829f02c6191c0a285ed0c21058e640829f09ad057e0c0800682b32e2c038415581821a8a0a9c7ab15c601a20a8ca3301f500e65bd8038829b28bc20c414791c60c520a0c0b7155e18941f0413f82fe01da09ec0b7018203d209dc7a7137e133a099c09d011504be640851d04fd04ae5e78128811f139c047412982fa15f200dc1b70035043605d810d0df1047e05d8032823717bc57340018002056208bc0010c39044e0008754822300043ac410f80021de2083c0010fb101de00080768203000446440fb8002231a07cc0010ffd03de000888e81eb000443f40eb8002232a074c0010fb9037e000878a81a3000442e40cf8002265a066c001130d031e0008992815700043d040a98002230a050c00113f5027e00088c48123000442d408b8002213203fc0010f8d01f600087c880e300044ef40698002276a031c00113b9018600089e280b700044a8405180021f2a022c00113c100fe000885e8073000449b403380022442017c001124900ae0008812804f000447b402580022162010c00110c1007e0008824803b0004419401580021d5a009c001116d0026000889c80071d8c000c78100061264000400780c6058a001c0010c62000c0038001004a002445e8013036e02744ab8bd513da006c0fd861b089217c448b400997b20002001c0030c620002001c001013a2f543eb801500022f5400480070006004c4f781fb0c2a16ac00f401580022f54004800300261e040db8475064e128400d8a650c2a16ac00e4009800e000404e800912b2001c0008013036e02745ea895508ea005200fc0071756246200ec48f1756000400380871205004e003800117aa0c045df815305d6262c115893503f60d541ec86130c16143c47a4003800218c40008bd90002027400180071176223419283d903f6184c305830105d60d54287887c801715dc1784007800e0026000809d00061f5a003c001164e002c00e80090026000c0038a11141625a4250821e803b2dac00e80090006001c00082ff05d225bc0aa8975027e317c30983090c16077a00ecb6b07be0024009800300020bfc17484a1005a159c1fe8087031d004e5df800080172d5c000400995320002003c00708a200045df80850006091425086d9066600b40f48009134e2684050893e801300045df86d9066600c4228802d0ace0ff40d380ab133a0e0447d4007800606dc2288001010a12840168007064e0c94518877512e205b45144007800611440db84a1005a159c1fe85cf00020bfc17483330c2a16ac53b800702da00ec384800904861c143b682a8801305e43174007800611440db84a1005a0004042800711a2224410388cc800f000417f82ed08361eec1aa808514c60ccc30c86130caa182c005816b000e004c21c847d0332) (ReplayFast.packedGroup 6 0x1400d8111036e0a7c0148879168203e40cc803e8043006c0888021002a0c5c1a6821a8043006c00a83170042061c5bf81848043006c00a8b7f0036007414f8015069a0c5c08880f301a205ac01782e50812104459980310baa29dc22e85110a2e0ea401083eb008100c600e816b002a06fc0cc805515c601aa017c01b06820052011c6310692001200dc23b01e6005c00286310472126200bc00300e601d44cd4005802e004c011844f002e004c02d801b067200140268069004600bc19081910086018c1ea80310fd200ca018c063008a01c421c862b0c461954305803106aa0bbc019402f802e015a011c017002601bc00280170026013402d806900a221e4061401780b6005c0458023136201340344023807601dc002801b0672016c2d78a2d005e008c0b3834500d216540218062805f030401c40238b5e00bc01180cc805f00bc00b8078805f16c4545803b00ee00140228081005d008e516803b00ee016c00b8035000a011400d805100da01c4019802306a206a42e24023808a00d40368071067201a4011894506da01841e7849b057100ee02d8035000a011401d8065019900ee02d80170116001400d816902c616c454b807f08a2052401d407f82c616c454581770071005e00280450036016c0288bbf019a005c03b8169093201c401980750872065c1d185b1028a062c09c400580fe00142bf8012800b01fc5df80cd02b2016c04285a914422a940d880fd13d601dc06e822d017e0012042cbab006501fe58b8521172d01361a2801a80730d14034401b809a018c02d8011002601fc066803301c200e4228808500d2050400d8b170941021602d80110026013403f803900a60334031803301c200440a9801280730044009800300e2060c4e08038809b0044009804d00dd01fe008805797d6004a026c01100260134069805680fb0044009406f97d6033202bc04d00b600440098003162e015c06180d500d1015e5e58039807201a2026c0330022004c0268b1700b6015c0db8011002601bc5d680c3094601a418f83aa80df01dc5d6817b00e205ac369404d8022004c0268311032201442c0823304460f9202bc011002602dc05a806900a7075403b401180a60334008805700b50046008806300a60334001808b001a01bc2d88c4900e22f2c01986f900d101be02980cd00fa01bc54b87bf011201da03ec07f00fa01da03fc0610022041c031407d80a603340b4806f000601e607f808a80df014c001801100c600d40cc879080630ca41da82f10836128423d85490059004602980cd0006022c03780710c6e16c454585a902da00d4006803100fa01fc0198385010a0044034832300f201dc5528045065210e45d48bc3149a168408684c10a26039416882cf0cdd01e606680710c6e16c4545823b02ee06c45588b6f13d5004602980cd0022016c038808700ee0fdc0668003011601c431b85b10bde2a2c0b680cb012e188403c851103ca2ea412e8ab90089021e02980cd0022016c1fb8003011618dc2d88a8b03a614445d48aa50089021601980b30172016c13c807680df00cc5cf805300de016c04380030116003404280370b52288433a8068811301bc13c805a80b30164030408580de016c02980850179021e05d80b900d201dc042cbfb015a1392037c053019a015e0ce801080a700d4029805700b60196036806e80af00cc029806516c601c421c808500ee05bc05c81970b52015c51080a50cfe05e45db408580ca00cc001808b001a0adc042854500d1021605d86f90b5210d4526406f96c601c202bc05700c5014e29080448047022c00680370b52182c0348b8b0312008c021c2590bc5008e5c5804500c60124194813501ba0652008c01102da05a40388077043a014421540118006022c20385b1152e0044011803b837a00be5ad80708047000c0a4808a802300d4001808b080e16c454b8a8b01e606dc0358011008a2f0c2048a2300ee182456f401181e600d45cb800397b2010c0018b8b0c62004c04e805b033a000c07e80dd03622f640218b8b0c62004c5df80cd00e205b401d85a9144227ac1168005814e00ca001c003002202145ec8043013a2f54002808d0022008c0218bd9010a000c5ea8005021e1262011cbd9010a000c021801117aa001401180b100a616a431d802e80a7000c5ec8011008602145ea80050112288400880b1173e07fa011c00317b20044042804317aa00140288498800b02c404e863100e2048c02d80450026018c21c8329007600cc2d482d5000a14f2001c0430006005e0288086800718c425f80110162000c2048baf05e629544c282ec80072f6400180868023010c00880510046026c03c81f315ca005a011cbd9008600440098033010a014403b816900a601e404c8b0900aa008c03b803300260114028849900de01c40cb84090ce1014e021809d00b601dc14f8bd9002605a4059805103ca12640fa81ef032e2b9458485b102360592008cbd90c620044017c0030931005e0f68090802300bc04d8079003202843188053002e07b404a8381002218c404e89cf0b522884222815e812b043c22280919612098a00bc019005e028403b808500a6026c03c8091053e18c40b4801103ca005c116881d03320252048c631013a0232017c631013a00bc046c0df093100be318809d17b22f2c0178003013e))) (q (q (ReplayFast.packedGroup 5 0xba00ec3390076027400a8781003a007c0098149001e0be4296841b047e042a00fc339003a007c01183fb012e00ac0278b408057027400a8661024d008e0b4812100ed007e1fd8097024a028c3c08793151d007604e8015000600ec0048023004a0be462686070b66300c00f4011804a089401380490055000e0018b29004a004411240038076000c079801b003200a400e8b8b00ce03c200ec00301e60894594800480231e0400e400380760d145948003002a0044112803d007e00a42d180f6807f00ec5948345002208943c080cb07ee025c35a8669045e10fc4e284cd09a62ccc1bb82e7076500f61a28167007a032c04b82650cd100f609b80f680771e0443c822517ce0ad40024039804a018c01c80128023004c1a280108073089401b801100d2018431b8339029900de1128070806b046402c403382320102018c11900f500b608c802c805f04642bc402b8232024a014c11900d5009e08c80ac804b046406640238232031a010c1190941007e08c802680130464004401d82fa007405e4015804a008c00a80210052022c00d801f0222199a012c025002900860d087250041009600d83f7003d008e00a803d0179008600d801e801b00840068a9501da0cac2af838b025900860068643015a03b41f883cb02ae0f24145864300420e2c189808f00460332010ca9501da0fc41e5815707160c4c1e4828b0c860084047804500470094014402181da0fc41e4821300421f041f88157071603b41e583c9011e190c006802307e2055c07683c906260a2c012c5d7170d008e014806900260184038851501b500863e083f102ae0e2c07683cb0792023c14586430162008400081a5005201a408f801280430174023400d86b203b41f9828b150e0f1c187838b0c8600345c48c4700fa00a4010812a801b003454a80ed07e6270c5b28463188e0f1c1c5837d020e008a010c19318e20082011c199067201dc0008023020202a4097812901f5008e03b816901fe0052006c0ed07e6270c3218b65002a311c19c83c706fa0c3c00480c7004e003405d80370b5e28b41cf810700ee147409580ce80430424236401b8036000c07980230f02126400dc0210056006c03b801500be0092015c03101e600bc03580f9002a006c03b80d7005602b4059869e8063006c03b804b002900be00a801b00a500865c58015003601dc5b1802109ca23bc08881a908262adc2524021803601dc00a88ef08120ce400a801b00ee03cc041834f01f2001401580b3157900760d4813b0826171200dc01b002a00bc00e8175003600c4017801d01e600840028389030900c600d802f16c60072017c0f30042) (ReplayFast.packedGroup 3 0x1e0400480a90026001c006809d013e00540a4834905fa0bb417184010016008401983e7130a0f4c08a86f68017025c0cd81b102b603f2003c03b01ee006c00c802900aa00041128013000628dc1a482fd00620bb4171856716be00b2000c781093200045c5803b0052002a000cb6b00760034008809f000602a41bf809d002a007403e82f9001e1e0413c800101ea11140fe817d081216f40034011813a005400f80c900ee2ddc0cc80ef003e032403b8b7718da00345c5878100222c245f8817d035a07bc27882bf04ce039a00fc0d9003b02740068b8b00760ce4039801d004e00d402480eb051e14b453a816704b2)) (q (ReplayFast.packedGroup 2 0x41128007000a005c0008007000600ec01480550062159c0d88032800f027400a800d00060004003822500761e0400483230072009401b807d0ace0fec0b6834b06da14b4019802d161a111c2418295028e1632004c7810692002417e800a80130d2404b8bcd05fa0c4408182ec800f000411280030076) (ReplayFast.packedGroup 0 0x18001044a001c51b80048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24411 : (runProg 6 (evenMask 217) (s24411,get4 s24411 0) p24411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u101 (R u99 (R u71 Z1997 71) 99) 101)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u89 := (R u121 (R u91 (R u73 Z1296 73) 91) 121)
  have good : Claims4 f s24411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1377 27),(R Z7809 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2516 121),Z3635⟩,⟨⟨(R u27 Z531 27),(R Z6926 u77 77),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1580 91),(R Z2831 u56 56),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨(R Z799 u8 8),(R Z7342 u77 77),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 (R u99 Z1853 99) 108),(R u121 Z3136 121),Z5452⟩,⟨⟨(R u85 Z1130 85),Z7640,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u37 Z2285 37),Z3301,Z6301⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6782,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1425 91),(R Z2642 u116 116),Z3724⟩,⟨⟨(R u108 Z609 108),Z6977,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1621,(R (R Z2908 u104 104) u116 116),(R Z4789 u8 8)⟩,⟨⟨Z823,(R (R Z7374 u77 77) u104 104),Z823,Z823⟩,(R u101 Z1941 101),Z3181,(R Z5713 u56 56)⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),Z7676,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,(R Z2355 u38 38),Z3343,(R Z6464 u104 104)⟩⟩,⟨⟨⟨Z288,(R Z6831 u104 104),Z288,Z288⟩,Z1504,(R u101 Z2732 101),Z3810⟩,⟨⟨Z686,Z7000,Z686,Z686⟩,Z1652,(R u57 Z2951 57),Z4959⟩,⟨⟨(R u91 Z980 91),Z7433,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2154 108),Z3208,(R Z5849 u56 56)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z7709 u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2407,Z3446,Z6524⟩⟩,⟨⟨⟨(R u71 Z384 71),(R Z6862 u104 104),(R u71 Z384 71),(R u71 Z384 71)⟩,Z1529,Z2784,Z3854⟩,⟨⟨Z728,(R Z7295 u77 77),Z728,Z728⟩,(R (R Z1761 u66 66) u97 97),(R u121 (R u91 Z3029 91) 121),(R Z5161 u56 56)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z7465 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u108 Z2253 108),Z3260,(R Z6069 u104 104)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7746 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2451,Z3575,(R Z6624 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6730,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1387 91),(R Z7816 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2541,Z3661⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z6934,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u91 Z1590 91),Z2843,(R Z4239 u56 56)⟩,⟨⟨Z805,(R Z7348 u77 77),Z805,Z805⟩,(R u37 Z1881 37),(R u121 Z3143 121),(R Z5490 u56 56)⟩,⟨⟨(R u82 Z1134 82),Z7646,(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R u101 Z2310 101),Z3311,(R Z6317 u104 104)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6788,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u91 Z1429 91),(R u52 Z2663 52),Z3746⟩,⟨⟨(R Z640 u9 9),Z6982,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1629,(R u57 Z2918 57),(R Z4861 u8 8)⟩,⟨⟨Z828,(R Z7385 u77 77),Z828,Z828⟩,(R u37 Z1972 37),Z3194,(R Z5749 u56 56)⟩,⟨⟨(R u71 Z1184 71),Z7681,(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2376,Z3372,Z6484⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6837,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1511,(R u101 Z2740 101),Z3816⟩,⟨⟨(R u74 Z709 74),(R Z7014 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1657,(R u121 Z2973 121),(R Z5052 u56 56)⟩,⟨⟨(R u52 Z1008 52),Z7439,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u108 (R u74 Z2158 74) 108),Z3219,(R Z5890 u77 77)⟩,⟨⟨Z1234,Z7720,Z1234,Z1234⟩,(R Z2432 u103 103),Z3469,(R Z6539 u104 104)⟩⟩,⟨⟨⟨Z391,Z6873,Z391,Z391⟩,Z1538,Z2800,Z3863⟩,⟨⟨(R Z750 u7 7),(R Z7301 u77 77),(R Z750 u7 7),(R Z750 u7 7)⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),Z3052,(R Z5189 u56 56)⟩,⟨⟨Z1109,Z7476,Z1109,Z1109⟩,(R u108 Z2259 108),Z3265,Z6091⟩,⟨⟨(R (R Z1331 u10 10) u18 18),Z7757,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R u108 Z2462 108),Z3593,Z6665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6769 u77 77),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1397 27),Z7840,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u82 Z2577 82),Z3670⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z6940,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R u91 Z1597 91),(R Z2856 u103 103),(R Z4539 u56 56)⟩,⟨⟨Z810,(R (R Z7354 u77 77) u104 104),Z810,Z810⟩,(R u101 Z1892 101),Z3158,(R Z5547 u56 56)⟩,⟨⟨(R u82 Z1138 82),Z7651,(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2339,Z3315,Z6332⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6819,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1470,(R (R u52 Z2670 52) u56 56),Z3752⟩,⟨⟨Z671,Z6989,Z671,Z671⟩,Z1643,(R u121 Z2931 121),(R Z4865 u8 8)⟩,⟨⟨(R u82 Z924 82),(R Z7395 u77 77),(R u82 Z924 82),(R u82 Z924 82)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3199,(R Z5784 u56 56)⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),(R Z7689 u104 104),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,Z2380,Z3378,Z6492⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z6843,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,Z1516,Z2753,Z3822⟩,⟨⟨Z713,Z7025,Z713,Z713⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),Z5095⟩,⟨⟨(R u82 Z1026 82),(R Z7445 u104 104),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u74 Z2162 74),Z3239,Z5991⟩,⟨⟨Z1241,Z7725,Z1241,Z1241⟩,Z2437,Z3536,Z6552⟩⟩,⟨⟨⟨(R u74 (R u73 Z491 73) 74),Z6881,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,Z1547,Z2804,Z3875⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z7306 u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R u108 Z3097 108),(R Z5308 u56 56)⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),Z7481,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R u108 Z2266 108),Z3280,(R Z6236 u77 77)⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),Z7762,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u108 Z2468 108),Z3604,Z6681⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6776 u77 77),Z141,Z141⟩,(R u27 Z1404 27),(R Z2588 u116 116),Z3694⟩,⟨⟨(R u74 Z605 74),Z6971,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1614,Z2894,(R Z4659 u56 56)⟩,⟨⟨Z814,(R Z7360 u77 77),Z814,Z814⟩,(R u101 Z1937 101),Z3174,(R Z5634 u56 56)⟩,⟨⟨Z1148,(R Z7665 u104 104),Z1148,Z1148⟩,(R Z2350 u38 38),Z3326,Z6451⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6826,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R (R Z1496 u77 77) u89 89),(R u37 Z2703 37),Z3763⟩,⟨⟨Z679,Z6995,Z679,Z679⟩,Z1647,(R u121 (R (R Z2945 u89 89) u105 105) 121),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z7428,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,Z2117,Z3204,(R Z5819 u56 56)⟩,⟨⟨Z1202,Z7695,Z1202,Z1202⟩,Z2401,Z3437,Z6509⟩⟩,⟨⟨⟨(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R Z6857 u104 104),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103)⟩,Z1522,(R (R Z2776 u38 38) u56 56),Z3833⟩,⟨⟨Z717,Z7030,Z717,Z717⟩,(R Z1734 u38 38),(R u121 Z2982 121),(R Z5134 u56 56)⟩,⟨⟨(R Z1040 u116 116),Z7451,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 (R u99 Z2201 99) 108),Z3251,(R Z6000 u104 104)⟩,⟨⟨Z1249,Z7732,Z1249,Z1249⟩,Z2444,Z3551,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6920 u77 77),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1552,Z2821,Z3886⟩,⟨⟨Z784,(R Z7337 u77 77),Z784,Z784⟩,(R u52 Z1834 52),(R u57 Z3112 57),Z5431⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),Z7633,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,(R u108 Z2273 108),Z3292,(R (R Z6264 u77 77) u104 104)⟩,⟨⟨(R u27 Z1365 27),(R Z7803 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2477,Z3619,Z6719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z1379 91),(R Z7810 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2519 121),Z3637⟩,⟨⟨Z565,(R Z6927 u77 77),Z565,Z565⟩,(R u91 Z1584 91),Z2837,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R Z801 u8 8),(R Z7343 u77 77),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 Z1859 108),(R u121 Z3137 121),(R Z5460 u56 56)⟩,⟨⟨(R u85 Z1131 85),Z7641,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u37 Z2290 37),Z3305,Z6305⟩⟩,⟨⟨⟨Z184,Z6783,Z184,Z184⟩,(R u91 Z1426 91),(R u52 Z2651 52),Z3742⟩,⟨⟨(R u108 Z610 108),Z6979,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1622,(R Z2909 u104 104),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z824,(R (R Z7375 u77 77) u104 104),Z824,Z824⟩,(R Z1957 u104 104),Z3187,(R Z5734 u56 56)⟩,⟨⟨(R u85 Z1178 85),Z7677,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2367,Z3352,Z6469⟩⟩,⟨⟨⟨Z289,Z6833,Z289,Z289⟩,Z1505,(R u101 Z2734 101),Z3811⟩,⟨⟨Z687,(R Z7010 u104 104),Z687,Z687⟩,Z1653,(R u57 Z2953 57),Z4964⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z7434,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u108 Z2155 108),Z3209,(R Z5869 u56 56)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z7710 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2408,Z3449,Z6525⟩⟩,⟨⟨⟨(R u71 Z385 71),Z6869,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1531,Z2790,Z3858⟩,⟨⟨Z731,(R Z7296 u77 77),Z731,Z731⟩,(R (R Z1762 u66 66) u97 97),(R u121 (R u91 Z3038 91) 121),(R Z5174 u56 56)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z7466 u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,(R u108 Z2254 108),Z3262,(R Z6072 u104 104)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7747 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2455,Z3578,Z6655⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u9 9),(R Z6764 u77 77),(R (R u1 Z18 1) u9 9),(R (R u1 Z18 1) u9 9)⟩,⟨(R u91 Z1389 91),Z7834,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2552 52),Z3663⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6935,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u91 Z1591 91),Z2845,(R Z4299 u56 56)⟩,⟨⟨Z806,(R Z7350 u77 77),Z806,Z806⟩,(R u37 Z1885 37),(R u121 Z3144 121),(R Z5495 u56 56)⟩,⟨⟨Z1135,Z7647,Z1135,Z1135⟩,(R u101 Z2316 101),Z3312,(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6790,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1446,(R u52 Z2667 52),Z3747⟩,⟨⟨Z642,(R Z6984 u104 104),Z642,Z642⟩,Z1635,(R u57 Z2925 57),(R Z4862 u8 8)⟩,⟨⟨Z829,(R Z7386 u77 77),Z829,Z829⟩,Z2016,Z3196,(R Z5770 u56 56)⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),Z7685,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,Z2377,Z3373,Z6485⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6838,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1513,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨⟨(R u74 Z710 74),(R Z7015 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1658,(R u121 Z2974 121),(R Z5053 u56 56)⟩,⟨⟨(R u82 Z1016 82),Z7441,(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u108 (R u74 Z2159 74) 108),Z3220,(R Z5922 u104 104)⟩,⟨⟨Z1235,Z7721,Z1235,Z1235⟩,(R Z2433 u103 103),Z3470,(R Z6540 u104 104)⟩⟩,⟨⟨⟨(R Z405 u104 104),Z6875,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1540,Z2801,Z3866⟩,⟨⟨(R u71 Z758 71),(R Z7302 u77 77),(R u71 Z758 71),(R u71 Z758 71)⟩,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R Z3075 u44 44),(R Z5218 u56 56)⟩,⟨⟨Z1110,Z7477,Z1110,Z1110⟩,(R u108 Z2260 108),Z3268,Z6092⟩,⟨⟨(R u82 Z1344 82),Z7758,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2464,Z3596,Z6677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6771 u77 77) u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1399 27),Z7846,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2585 82),Z3689⟩,⟨⟨(R u74 Z602 74),Z6941,(R u74 Z602 74),(R u74 Z602 74)⟩,(R u91 Z1598 91),(R Z2858 u103 103),(R Z4573 u56 56)⟩,⟨⟨Z811,(R Z7356 u77 77),Z811,Z811⟩,(R u101 Z1901 101),Z3166,Z5587⟩,⟨⟨(R u82 Z1139 82),(R Z7661 u104 104),(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2341,Z3316,Z6340⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u85 Z1475 85),(R (R u52 Z2672 52) u56 56),Z3754⟩,⟨⟨Z673,Z6990,Z673,Z673⟩,Z1644,(R u121 Z2932 121),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R u82 Z927 82),Z7423,(R u82 Z927 82),(R u82 Z927 82)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3200,(R Z5785 u56 56)⟩,⟨⟨(R u71 Z1193 71),Z7691,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2381,Z3380,(R Z6501 u104 104)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),Z6845,(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103)⟩,Z1518,Z2758,Z3823⟩,⟨⟨(R u74 Z714 74),Z7026,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1712,(R u121 Z2979 121),(R Z5098 u56 56)⟩,⟨⟨(R u82 Z1027 82),Z7447,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u74 Z2163 74),Z3245,Z5992⟩,⟨⟨Z1243,Z7726,Z1243,Z1243⟩,Z2438,Z3545,Z6560⟩⟩,⟨⟨⟨(R u74 (R u73 Z492 73) 74),Z6882,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,Z1548,Z2805,Z3879⟩,⟨⟨Z777,(R Z7332 u77 77),Z777,Z777⟩,Z1818,(R Z3100 u116 116),(R Z5369 u56 56)⟩,⟨⟨(R u85 Z1123 85),Z7482,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u108 Z2267 108),(R Z3285 u56 56),(R Z6245 u77 77)⟩,⟨⟨(R u74 Z1352 74),Z7766,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2471,Z3613,Z6683⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6777 u77 77),Z161,Z161⟩,(R u91 Z1421 91),Z2594,Z3696⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6972,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1616,Z2900,(R (R Z4747 u8 8) u56 56)⟩,⟨⟨Z817,(R Z7361 u77 77),Z817,Z817⟩,(R u101 Z1938 101),Z3175,(R Z5649 u56 56)⟩,⟨⟨Z1155,(R Z7666 u104 104),Z1155,Z1155⟩,(R Z2351 u38 38),Z3337,Z6452⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6827,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1500,(R u37 Z2712 37),Z3764⟩,⟨⟨Z680,Z6996,Z680,Z680⟩,Z1648,Z2946,(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z7429,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,Z2122,Z3205,(R Z5843 u56 56)⟩,⟨⟨Z1203,Z7696,Z1203,Z1203⟩,Z2403,Z3439,Z6513⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z6858 u104 104),(R u71 Z380 71),(R u71 Z380 71)⟩,Z1524,(R (R Z2777 u38 38) u56 56),Z3835⟩,⟨⟨(R Z721 u77 77),Z7034,(R Z721 u77 77),(R Z721 u77 77)⟩,(R Z1735 u38 38),(R u57 (R u27 Z3003 27) 57),Z5141⟩,⟨⟨(R u85 Z1070 85),Z7452,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z2250 108),Z3252,Z6024⟩,⟨⟨Z1251,(R Z7742 u104 104),Z1251,Z1251⟩,Z2445,Z3563,(R Z6609 u104 104)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R Z6921 u77 77),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1558 27),(R Z2827 u56 56),Z3888⟩,⟨⟨Z789,(R Z7338 u77 77),Z789,Z789⟩,(R u52 Z1837 52),(R u57 Z3116 57),Z5432⟩,⟨⟨(R u85 (R u82 Z1127 82) 85),(R Z7635 u104 104),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R u108 Z2275 108),Z3294,(R Z6269 u77 77)⟩,⟨⟨(R u27 Z1367 27),(R Z7805 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u108 Z2480 108),Z3620,Z6720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6728,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1380 91),(R Z7811 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2525 121),Z3639⟩,⟨⟨Z570,(R Z6929 u77 77),Z570,Z570⟩,(R u91 Z1585 91),Z2839,(R Z4107 u56 56)⟩,⟨⟨(R Z803 u8 8),(R (R Z7345 u77 77) u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1879 37),(R u121 Z3138 121),Z5462⟩,⟨⟨(R u82 Z1132 82),Z7642,(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R u37 Z2291 37),Z3307,Z6308⟩⟩,⟨⟨⟨Z186,(R Z6785 u104 104),Z186,Z186⟩,(R u91 Z1427 91),(R u52 Z2656 52),Z3743⟩,⟨⟨(R u108 Z611 108),Z6980,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1626,(R (R Z2910 u104 104) u116 116),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z825,(R (R Z7376 u77 77) u104 104),Z825,Z825⟩,(R u37 Z1960 37),Z3188,(R Z5747 u56 56)⟩,⟨⟨(R u71 Z1180 71),Z7679,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2371,Z3353,Z6472⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6834,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1507,(R u101 (R u85 Z2736 85) 101),Z3813⟩,⟨⟨Z691,(R Z7011 u104 104),Z691,Z691⟩,Z1654,(R u57 Z2954 57),(R Z5017 u56 56)⟩,⟨⟨Z989,(R Z7436 u104 104),Z989,Z989⟩,(R u108 (R u74 Z2156 74) 108),Z3210,(R Z5870 u56 56)⟩,⟨⟨Z1230,(R Z7711 u104 104),Z1230,Z1230⟩,(R Z2429 u103 103),Z3462,Z6532⟩⟩,⟨⟨⟨(R u71 Z387 71),Z6871,(R u71 Z387 71),(R u71 Z387 71)⟩,Z1533,Z2796,Z3860⟩,⟨⟨Z740,(R Z7297 u77 77),Z740,Z740⟩,(R (R Z1763 u66 66) u97 97),(R u121 (R u91 Z3040 91) 121),(R Z5187 u56 56)⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z7467 u104 104),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,(R u108 Z2255 108),Z3263,Z6084⟩,⟨⟨Z1307,Z7754,Z1307,Z1307⟩,(R Z2458 u44 44),Z3579,Z6656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6767 u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 (R (R Z1393 u75 75) u89 89) 91),Z7835,(R u91 (R (R Z1393 u75 75) u89 89) 91),(R u91 (R (R Z1393 u75 75) u89 89) 91)⟩,(R u52 Z2553 52),Z3666⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6936,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R u91 Z1592 91),Z2850,(R Z4353 u56 56)⟩,⟨⟨Z807,(R Z7351 u77 77),Z807,Z807⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3150 121),(R Z5504 u56 56)⟩,⟨⟨Z1136,Z7649,Z1136,Z1136⟩,(R (R Z2325 u77 77) u105 105),Z3313,Z6325⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6791,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1447,(R (R u52 Z2668 52) u56 56),Z3749⟩,⟨⟨(R Z643 u9 9),Z6986,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1640,(R u57 Z2929 57),(R Z4863 u8 8)⟩,⟨⟨(R u82 Z920 82),(R Z7389 u77 77),(R u82 Z920 82),(R u82 Z920 82)⟩,(R (R Z2032 u38 38) u56 56),Z3197,(R Z5775 u56 56)⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),Z7686,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,Z2378,Z3375,Z6488⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6840 u104 104),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1514,(R u101 (R u85 Z2745 85) 101),Z3818⟩,⟨⟨Z711,Z7022,Z711,Z711⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2976 121),Z5066⟩,⟨⟨(R u82 Z1018 82),Z7442,(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2160,Z3233,(R Z5968 u77 77)⟩,⟨⟨Z1237,Z7722,Z1237,Z1237⟩,(R Z2434 u103 103),Z3472,Z6549⟩⟩,⟨⟨⟨(R u74 (R u73 Z486 73) 74),Z6876,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,Z1542,Z2802,Z3868⟩,⟨⟨(R u71 Z759 71),(R Z7304 u77 77),(R u71 Z759 71),(R u71 Z759 71)⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R u108 Z3090 108),(R Z5273 u56 56)⟩,⟨⟨Z1111,Z7478,Z1111,Z1111⟩,(R u108 Z2263 108),Z3271,(R Z6233 u77 77)⟩,⟨⟨(R u74 Z1345 74),Z7760,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2465,Z3602,Z6679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6773 u77 77),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1400 27),Z7847,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u82 Z2586 82),Z3690⟩,⟨⟨(R u74 Z603 74),Z6943,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1606,Z2887,(R Z4575 u56 56)⟩,⟨⟨Z812,(R Z7357 u77 77),Z812,Z812⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3172,Z5596⟩,⟨⟨(R u82 Z1140 82),(R Z7662 u104 104),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2345,Z3321,Z6344⟩⟩,⟨⟨⟨Z247,Z6823,Z247,Z247⟩,(R u85 Z1482 85),(R (R u52 Z2673 52) u56 56),Z3756⟩,⟨⟨Z674,Z6991,Z674,Z674⟩,Z1645,(R u121 Z2935 121),(R (R Z4890 u8 8) u56 56)⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z7424,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3201,(R Z5798 u56 56)⟩,⟨⟨(R u71 Z1194 71),Z7692,(R u71 Z1194 71),(R u71 Z1194 71)⟩,Z2382,Z3432,(R Z6503 u104 104)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),Z6846,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103)⟩,Z1520,Z2762,Z3824⟩,⟨⟨(R u74 Z715 74),Z7028,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1726,(R u121 Z2980 121),Z5108⟩,⟨⟨(R u82 Z1029 82),Z7448,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2170,Z3246,(R Z5997 u104 104)⟩,⟨⟨Z1246,Z7730,Z1246,Z1246⟩,Z2439,Z3546,Z6564⟩⟩,⟨⟨⟨(R u74 (R u73 Z495 73) 74),Z6883,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,Z1549,Z2806,Z3881⟩,⟨⟨Z778,(R Z7333 u77 77),Z778,Z778⟩,(R u52 Z1830 52),Z3105,(R Z5378 u56 56)⟩,⟨⟨(R u85 Z1124 85),Z7486,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2271 108),(R Z3288 u56 56),(R Z6249 u77 77)⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),Z7767,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u108 Z2473 108),Z3614,(R Z6715 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u8 8),(R Z6778 u77 77),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1422 91),(R u99 Z2632 99),Z3713⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z6974 u104 104),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1617,(R (R Z2906 u104 104) u116 116),(R Z4759 u8 8)⟩,⟨⟨Z818,(R (R Z7371 u77 77) u104 104),Z818,Z818⟩,(R u101 Z1939 101),Z3178,Z5661⟩,⟨⟨(R Z1173 u7 7),Z7673,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R Z2353 u38 38),Z3340,Z6456⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6828,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1501,(R u37 Z2714 37),Z3794⟩,⟨⟨Z681,Z6998,Z681,Z681⟩,Z1649,(R u57 Z2948 57),(R Z4903 u8 8)⟩,⟨⟨(R u91 Z967 91),Z7431,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2134,Z3206,(R Z5847 u56 56)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z7706 u104 104),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2404,Z3441,Z6515⟩⟩,⟨⟨⟨(R u71 Z381 71),(R Z6860 u104 104),(R u71 Z381 71),(R u71 Z381 71)⟩,Z1525,(R (R Z2779 u38 38) u56 56),Z3840⟩,⟨⟨Z724,Z7035,Z724,Z724⟩,(R Z1737 u38 38),(R u57 (R u27 Z3012 27) 57),(R Z5144 u56 56)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7462 u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u108 Z2251 108),Z3258,Z6056⟩,⟨⟨Z1253,(R Z7743 u104 104),Z1253,Z1253⟩,Z2449,Z3564,(R Z6612 u104 104)⟩⟩,⟨⟨⟨(R u27 Z520 27),(R Z6922 u77 77),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u27 Z1560 27),(R Z2829 u56 56),Z3891⟩,⟨⟨Z796,(R Z7340 u77 77),Z796,Z796⟩,(R u108 (R u99 Z1846 99) 108),(R u57 Z3118 57),Z5441⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),Z7637,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,Z2276,Z3295,(R Z6285 u77 77)⟩,⟨⟨(R u27 Z1368 27),(R Z7806 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R Z2485 u104 104),Z3632,Z6721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6729,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1382 91),(R Z7815 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2537 u81 81) u97 97),Z3641⟩,⟨⟨Z582,(R Z6930 u77 77),Z582,Z582⟩,(R u91 Z1586 91),Z2841,(R Z4175 u56 56)⟩,⟨⟨Z804,(R Z7347 u77 77),Z804,Z804⟩,(R u37 Z1880 37),(R u121 Z3142 121),(R Z5469 u56 56)⟩,⟨⟨(R u82 Z1133 82),(R Z7644 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R u101 Z2304 101),Z3310,Z6312⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6787,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u91 Z1428 91),(R u52 Z2662 52),Z3745⟩,⟨⟨(R Z639 u9 9),Z6981,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1628,(R (R Z2911 u104 104) u116 116),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z826,(R Z7383 u77 77),Z826,Z826⟩,(R u37 Z1961 37),Z3192,(R Z5748 u56 56)⟩,⟨⟨(R u71 Z1182 71),Z7680,(R u71 Z1182 71),(R u71 Z1182 71)⟩,Z2372,Z3359,Z6473⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6836,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1509,(R u101 Z2738 101),Z3814⟩,⟨⟨(R u74 Z708 74),(R Z7013 u104 104),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1656,(R u57 Z2956 57),(R Z5038 u56 56)⟩,⟨⟨(R u52 Z999 52),Z7438,(R u52 Z999 52),(R u52 Z999 52)⟩,(R u108 Z2157 108),Z3211,(R Z5871 u56 56)⟩,⟨⟨Z1233,Z7718,Z1233,Z1233⟩,(R Z2430 u103 103),Z3463,(R Z6537 u104 104)⟩⟩,⟨⟨⟨Z390,Z6872,Z390,Z390⟩,Z1536,Z2797,Z3861⟩,⟨⟨(R Z749 u7 7),(R (R Z7299 u77 77) u104 104),(R Z749 u7 7),(R Z749 u7 7)⟩,(R u99 Z1799 99),(R u121 (R u91 Z3041 91) 121),(R Z5188 u56 56)⟩,⟨⟨Z1095,Z7474,Z1095,Z1095⟩,(R u108 Z2258 108),Z3264,Z6089⟩,⟨⟨(R Z1330 u10 10),Z7756,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R Z2460 u44 44),Z3589,Z6664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6768 u77 77),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z7836,Z1394,Z1394⟩,(R u82 Z2574 82),Z3668⟩,⟨⟨(R Z590 u44 44),(R Z6938 u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1596 91),(R Z2855 u103 103),(R Z4355 u56 56)⟩,⟨⟨Z808,(R Z7352 u77 77),Z808,Z808⟩,(R u101 Z1891 101),Z3155,(R Z5505 u56 56)⟩,⟨⟨Z1137,Z7650,Z1137,Z1137⟩,Z2329,Z3314,Z6329⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6818,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1469 u21 21),(R (R u52 Z2669 52) u56 56),Z3750⟩,⟨⟨(R Z644 u9 9),Z6987,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1642,(R u121 Z2930 121),(R (R Z4864 u8 8) u56 56)⟩,⟨⟨(R u82 Z922 82),(R Z7390 u77 77),(R u82 Z922 82),(R u82 Z922 82)⟩,(R (R Z2033 u8 8) u38 38),Z3198,(R Z5783 u56 56)⟩,⟨⟨(R u85 Z1189 85),Z7687,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2379,Z3376,Z6489⟩⟩,⟨⟨⟨(R u71 Z334 71),Z6842,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1515,(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨⟨Z712,Z7024,Z712,Z712⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2977 121),(R Z5084 u56 56)⟩,⟨⟨Z1021,Z7443,Z1021,Z1021⟩,(R u74 Z2161 74),Z3234,Z5984⟩,⟨⟨Z1239,Z7724,Z1239,Z1239⟩,Z2435,Z3475,Z6551⟩⟩,⟨⟨⟨(R u74 (R u73 Z488 73) 74),Z6877,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,Z1545,Z2803,Z3874⟩,⟨⟨(R u71 Z770 71),(R Z7305 u77 77),(R u71 Z770 71),(R u71 Z770 71)⟩,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u108 Z3094 108),(R Z5294 u56 56)⟩,⟨⟨Z1115,Z7480,Z1115,Z1115⟩,(R u108 Z2265 108),Z3277,(R Z6235 u77 77)⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),Z7761,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u108 Z2467 108),Z3603,Z6680⟩⟩⟩,⟨⟨⟨⟨(R (R Z113 u7 7) u35 35),(R Z6774 u77 77),(R (R Z113 u7 7) u35 35),(R (R Z113 u7 7) u35 35)⟩,⟨(R u27 Z1402 27),Z7848,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u82 Z2587 82),Z3691⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6944,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1608,Z2889,(R Z4657 u56 56)⟩,⟨⟨Z813,(R Z7359 u77 77),Z813,Z813⟩,(R u101 Z1936 101),Z3173,Z5606⟩,⟨⟨Z1141,(R Z7664 u104 104),Z1141,Z1141⟩,Z2348,Z3322,Z6449⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6824,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u85 Z1488 85),Z2700,Z3760⟩,⟨⟨Z675,(R Z6993 u104 104),Z675,Z675⟩,Z1646,(R u121 Z2939 121),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z7426 u104 104),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,(R u57 Z2067 57),Z3203,(R Z5813 u56 56)⟩,⟨⟨Z1201,Z7694,Z1201,Z1201⟩,Z2392,Z3433,(R Z6504 u104 104)⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z6847,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,Z1521,(R (R Z2774 u38 38) u56 56),Z3825⟩,⟨⟨(R u74 Z716 74),Z7029,(R u74 Z716 74),(R u74 Z716 74)⟩,(R Z1733 u38 38),(R u121 Z2981 121),(R Z5123 u56 56)⟩,⟨⟨Z1032,Z7450,Z1032,Z1032⟩,(R (R Z2194 u35 35) u44 44),Z3247,(R Z5999 u104 104)⟩,⟨⟨Z1248,Z7731,Z1248,Z1248⟩,Z2443,Z3550,(R Z6605 u104 104)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6917 u77 77),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1551,Z2817,Z3883⟩,⟨⟨Z783,(R (R Z7335 u77 77) u104 104),Z783,Z783⟩,Z1831,(R u57 Z3106 57),(R Z5399 u56 56)⟩,⟨⟨(R u85 Z1125 85),Z7487,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2272 108),Z3291,(R (R Z6261 u77 77) u104 104)⟩,⟨⟨(R u27 Z1362 27),Z7768,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u108 Z2474 108),Z3616,Z6716⟩⟩⟩,⟨⟨⟨⟨(R Z166 u8 8),Z6781,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1424 91),(R u99 Z2639 99),Z3719⟩,⟨⟨Z608,Z6976,Z608,Z608⟩,Z1620,(R Z2907 u116 116),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z821,(R (R Z7372 u77 77) u104 104),Z821,Z821⟩,(R u101 Z1940 101),Z3179,(R Z5689 u56 56)⟩,⟨⟨(R u85 Z1176 85),Z7675,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2354 u38 38),Z3341,(R Z6461 u104 104)⟩⟩,⟨⟨⟨Z287,Z6829,Z287,Z287⟩,Z1502,(R u101 Z2729 101),Z3799⟩,⟨⟨Z685,Z6999,Z685,Z685⟩,Z1651,(R u57 Z2949 57),Z4906⟩,⟨⟨(R u91 Z971 91),Z7432,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2140 u10 10) u44 44),Z3207,(R Z5848 u56 56)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z7707 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2406,Z3443,Z6516⟩⟩,⟨⟨⟨(R u71 Z382 71),(R Z6861 u104 104),(R u71 Z382 71),(R u71 Z382 71)⟩,Z1526,Z2781,Z3841⟩,⟨⟨Z727,Z7036,Z727,Z727⟩,(R (R Z1760 u66 66) u97 97),(R u57 (R u27 Z3015 27) 57),(R Z5153 u56 56)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z7463 u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,(R u108 Z2252 108),Z3259,Z6064⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7745 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2450,Z3572,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z6924 u77 77) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1566 27),(R Z2830 u56 56),(R Z3991 u8 8)⟩,⟨⟨(R Z798 u8 8),(R Z7341 u77 77),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u99 Z1848 99),(R u121 Z3132 121),Z5443⟩,⟨⟨(R u85 Z1129 85),Z7638,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u37 Z2278 37),Z3299,(R Z6289 u77 77)⟩,⟨⟨(R u27 Z1369 27),(R Z7807 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u57 Z2493 57),Z3633,(R Z6723 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24411 ok24411)
