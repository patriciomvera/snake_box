import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s28756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 1342130966965370924) (lf 8412580081105698816040) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12396716473473078771784) (lf 7305703364793423233038) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7584194641)) (node (node (lf 1812111379) (lf 1135014318682636312) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 8707800032884510294036) (lf 14967070875) (lf 14967070875)) (lf 991351)) (node (node (lf 10404369013426366930962) (lf 1135014320159031342) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228243487) (lf 1071955127135223822) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 8707800039481580060704) (lf 7181475939) (lf 7181475939)) (lf 70927023743073)) (node (node (lf 123705863954585) (lf 1135030264486920288) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 16577822828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 122059750096976) (lf 16040960235) (lf 16040960235)) (lf 3293467))) (node (node (node (lf 106663500726406) (lf 3195245) (lf 106663500726406) (lf 106663500726406)) (node (lf 7449468943) (lf 9150611973642008690728) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 8781532962685419290638) (lf 5704933445) (lf 5704933445)) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564857) (lf 8486511190180933402696) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 107762474844186) (lf 69825498701911) (lf 69825498701911)) (lf 8389615723)) (node (node (lf 10537361557) (lf 963877535123947578) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568816) (lf 1062947928685772826) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 130307497681061) (lf 122056797306916) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002305)) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 745539) (lf 1112519962998456388) (lf 745539) (lf 745539)) (node (lf 13429734148749317144620) (lf 8707863109667572662340) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375413))) (node (node (node (lf 13490266265) (lf 3375481) (lf 13490266265) (lf 13490266265)) (node (lf 35737416622125) (lf 9150449847353957941294) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 6051252713483388846100) (lf 15101255893) (lf 15101255893)) (lf 2007219)) (node (node (lf 14429659287) (lf 878300894658461736) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 9150593984532266614870) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579599) (lf 7231862355198526914592) (lf 140202699579599) (lf 140202699579599)) (lf 141304224768237)) (node (node (lf 122606352326799) (lf 1135014321366990912) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933327044768) (lf 882803944261713956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 108863462883376) (lf 131407143297191) (lf 131407143297191)) (lf 141303419248833)) (node (node (lf 1026915284316102818) (lf 9150341752166807830558) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906513101) (lf 1112519965682810988) (lf 15906513101) (lf 15906513101)) (lf 62129856897071) (lf 3473729))) (node (node (node (lf 25840603750407) (lf 3506559) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751783081) (lf 9150593965840568942644) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950537) (lf 8191147083631627206676) (lf 16711950537) (lf 16711950537)) (lf 8121131061)) (node (node (lf 10805780631) (lf 1035935128222482476) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 122056528871456) (lf 6510223393) (lf 6510223393)) (lf 141304358887647)) (node (node (lf 2214846489) (lf 1080980471888609364) (lf 2214846489) (lf 2214846489)) (node (lf 11953940565910645915652) (lf 999897535378866224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098341) (lf 8707800048277673082928) (lf 8121098341) (lf 8121098341)) (lf 3162383)) (node (node (lf 15503515783) (lf 9150620975343705309214) (lf 15503515783) (lf 15503515783)) (node (lf 14027448519) (lf 87970459942926) (lf 14027448519) (lf 14027448519)) (lf 8855513644349823500462) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 7315267629) (lf 8412616109902717845544) (lf 7315267629) (lf 7315267629)) (node (lf 1080978823360118984) (lf 8781442890692871716878) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129722499121)) (node (node (lf 10403094675) (lf 878296495806578716) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 9371972915721065496640) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510305365) (lf 9445804903823055896596) (lf 6510305365) (lf 6510305365)) (lf 2040055)) (node (node (lf 102815008776339) (lf 900827139937992756) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575599) (lf 806241100255068180) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8781713116566119088160) (lf 15772475619) (lf 15772475619)) (lf 70926889590881)) (node (node (lf 123708011454621) (lf 1117018065000661092) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 17181335680) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 129757271130206) (lf 16846282987) (lf 16846282987)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 7084333445201925619756) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916741) (lf 8707754993589701623822) (lf 14295916741) (lf 14295916741)) (lf 1153054011731837104)) (node (node (lf 117110136316053) (lf 900827138461597726) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 9150611991234194735176) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 129752707727386) (lf 69825364418591) (lf 69825364418591)) (lf 16980599019)) (node (node (lf 18144022454287) (lf 1080971125435793466) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664302850080) (lf 16577200160) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 130307497435301) (lf 7305793448880598712356) (lf 130307497435301) (lf 130307497435301)) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 8412490000317058220056) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 1062958375723958342) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 8191291226307494019142) (lf 139104396091621) (lf 139104396091621)) (lf 3522869))) (node (node (node (lf 109962438312070) (lf 3473785) (lf 109962438312070) (lf 109962438312070)) (node (lf 4362477615) (lf 9371846805035894243374) (lf 4362477615) (lf 4362477615)) (node (lf 15101255881) (lf 8191075026037589147668) (lf 15101255881) (lf 15101255881)) (lf 2023603)) (node (node (lf 14429708439) (lf 963877533915988008) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 8855473106447699329120) (lf 8120705081) (lf 8120705081)) (node (lf 8265145767599913156766) (lf 8707601881097975398432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140754468946164)) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 1112503468176310308) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 130853695766576) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9482770506746634698944)) (node (node (lf 1368103) (lf 8412580075608140677150) (lf 1368103) (lf 1368103)) (node (lf 1941709) (lf 81373390077966) (lf 1941709) (lf 1941709)) (lf 110621361578709332567834702) (lf 3178821))) (node (node (node (lf 95668115988614) (lf 878297595049787416) (lf 95668115988614) (lf 95668115988614)) (node (lf 132503030833321) (lf 9150593969139103825978) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867253227720) (lf 108861583835156) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 7852564533)) (node (node (lf 10805780629) (lf 878300895061114926) (lf 10805780629) (lf 10805780629)) (node (lf 104466155454618) (lf 806225706689396750) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321425) (lf 7305793446681575456800) (lf 15101321425) (lf 15101321425)) (lf 9445881521099734106302)) (node (node (lf 6509830175) (lf 1008923977362178134) (lf 6509830175) (lf 6509830175)) (node (lf 1026937276964839618) (lf 1071955129416925232) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8120999977) (lf 8781713125362212110384) (lf 8120999977) (lf 8120999977)) (lf 3457297)) (node (node (lf 97318121824421) (lf 6420241649148895789096) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 8191075022739054264334) (lf 14966972615) (lf 14966972615)) (lf 1974385) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 9371846801737359360040) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 122055320911886) (lf 5839167571) (lf 5839167571)) (lf 70926083956785)) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 9298239982621621616704) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402709) (lf 90170288537626) (lf 8389402709) (lf 8389402709)) (lf 2039929)) (node (node (lf 981886983952621714) (lf 1035935128759353396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 1062947928283119636) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 7231916400593078714404) (lf 1876069) (lf 1876069)) (lf 70926889394241)) (node (node (lf 1008911880453079196) (lf 1117019164512288870) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646791) (lf 1112497972765573188) (lf 1646791) (lf 1646791)) (node (lf 68726792478821) (lf 140753327095916) (lf 68726792478821) (lf 68726792478821)) (lf 3162411))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 131404458745999) (lf 9150368781461153497132) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 8707863079980758712334) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153054011597390000)) (node (node (lf 954862087250813074) (lf 1035935127282958366) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564823) (lf 9150620998433449492552) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 8191237158922709663770) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17114816699)) (node (node (lf 86441664369572614550798358) (lf 900827140743299136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288670369) (lf 1112497970349654048) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062975421309026468) (lf 8781532974780047196196) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 9371846792941266337816) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695939) (lf 1062963873282097232) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 8781650087062056714310) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506487))) (node (node (node (lf 1671324) (lf 3219847) (lf 1671324) (lf 1671324)) (node (lf 7583703085) (lf 9150611976940543574062) (lf 7583703085) (lf 7583703085)) (node (lf 14430052505) (lf 7231862348601457147924) (lf 14430052505) (lf 14430052505)) (lf 1859795)) (node (node (lf 1261025489527685140) (lf 1080971124227833896) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622761) (lf 9298276029010826690656) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 7305703374689027883040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2089087)) (node (node (lf 122608365592719) (lf 1117002671837872200) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 12013928496) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 8191237171017337569328) (lf 6913040457) (lf 6913040457)) (lf 3227907)) (node (node (lf 11342766243) (lf 9298023791147809767454) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 8707529813608332689422) (lf 7449747535) (lf 7449747535)) (lf 132507192090799) (lf 3293509))) (node (node (node (lf 927837191354310790) (lf 900827138058944536) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1080961229026328744) (lf 8412616123096857378880) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867253129368) (lf 130851816718356) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16712114389)) (node (node (lf 1319065) (lf 954870335063883822) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 806241099852414990) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 8781532972581023940640) (lf 123710025113761) (lf 123710025113761)) (lf 2105473)) (node (node (lf 4362346521) (lf 1117010368419266646) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 16577511494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7583899689) (lf 129755526299716) (lf 7583899689) (lf 7583899689)) (lf 3408153)) (node (node (lf 11879653541) (lf 7379481348182792060968) (lf 11879653541) (lf 11879653541)) (node (lf 14966972559) (lf 6493992582353198022670) (lf 14966972559) (lf 14966972559)) (lf 62129856946225) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8855446054063609479208) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7305793436785970806798) (lf 14295916691) (lf 14295916691)) (lf 141303419363537)) (node (node (lf 83418980732527781374738436) (lf 1035935127148740636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466967) (lf 9372081002112122585152) (lf 466967) (lf 466967)) (node (lf 1567320846489042972) (lf 7674638252865355120666) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 17249018041)) (node (node (lf 1946378261) (lf 1144021519816441908) (lf 1946378261) (lf 1946378261)) (node (lf 17114325151) (lf 12013748250) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 70926084087873)) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 1712329) (lf 1112511166905303108) (lf 1712329) (lf 1712329)) (node (lf 62129722662957) (lf 8707755023276515573828) (lf 62129722662957) (lf 62129722662957)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176731410574) (lf 9150422825756193669166) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104422856248573974) (lf 9445804900524521013262) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023669)) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 9372081006510169096264) (lf 2023575) (lf 2023575)) (node (lf 140202833862863) (lf 9445732849527552720922) (lf 140202833862863) (lf 140202833862863)) (lf 8389615725)) (node (node (lf 122606352326811) (lf 1026927930309902400) (lf 122606352326811) (lf 122606352326811)) (node (lf 869299194036617376) (lf 1112518861070893088) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 8707800041680603316260) (lf 1892455) (lf 1892455)) (lf 141304224555201)) (node (node (lf 125905692598437) (lf 8855220867485170778140) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925315) (lf 1062971569863491678) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 8781650092559614853200) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3350935))) (node (node (node (lf 2080497671) (lf 3359103) (lf 2080497671) (lf 2080497671)) (node (lf 91882494649641645491191848) (lf 9371981913024715604014) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101239449) (lf 8781388850795878055956) (lf 15101239449) (lf 15101239449)) (lf 2007157)) (node (node (lf 1261038684137005076) (lf 878300894926897196) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12953526425) (lf 9150621013826612281444) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 8781442900588476366880) (lf 6510338081) (lf 6510338081)) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843072142) (lf 963886881576763476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042054213) (lf 891811144321777712) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584145449) (lf 7674737344151785357360) (lf 7584145449) (lf 7584145449)) (lf 3416479)) (node (node (lf 11745419427) (lf 9150611968144450551838) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 84671925010446) (lf 5302181903) (lf 5302181903)) (lf 131407411994799) (lf 3227975))) (node (node (node (lf 5436219425) (lf 1026927927625547800) (lf 5436219425) (lf 5436219425)) (node (lf 434227) (lf 8412724209487914467392) (lf 434227) (lf 434227)) (node (lf 745499) (lf 8707745989688981749780) (lf 745499) (lf 745499)) (lf 16980549813)) (node (node (lf 32437673631771) (lf 1035935128356700206) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 891811142040076302) (lf 8523358271) (lf 8523358271)) (node (lf 17248821409) (lf 8707755003485306273824) (lf 17248821409) (lf 17248821409)) (lf 70927023841345)) (node (node (lf 88521357631641) (lf 1035951072684589152) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486430125394151096454) (lf 16577593424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 122059079008326) (lf 7449976939) (lf 7449976939)) (lf 3162395)) (node (node (lf 3959808045) (lf 9150368779262130241576) (lf 3959808045) (lf 3959808045)) (node (lf 6510223439) (lf 8707601871202370748430) (lf 6510223439) (lf 6510223439)) (lf 70926084202577) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 1342130966965354530) (lf 8486367057400671240232) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 132506252353737) (lf 7674638246268285353998) (lf 132506252353737) (lf 132506252353737)) (lf 7584194609)) (node (node (lf 1812127763) (lf 1144021517937393688) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8486529200181396406336) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 8707863083279293595668) (lf 14698569883) (lf 14698569883)) (lf 1040503)) (node (node (lf 87421711769747) (lf 1144021519413788718) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341871) (lf 1153019920428040206) (lf 8523341871) (lf 8523341871)) (node (lf 6913024035) (lf 8781587015776552484896) (lf 6913024035) (lf 6913024035)) (lf 70927023743041)) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528773) (lf 15972810803) (lf 4899528773) (lf 4899528773)) (node (lf 15906726115) (lf 129756331606096) (lf 15906726115) (lf 15906726115)) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 8855473075661373751336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433477) (lf 9445615749340171108366) (lf 7852433477) (lf 7852433477)) (lf 132507057660081)) (node (node (lf 117108525670547) (lf 878294296917508126) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515687) (lf 9371954905720602493000) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 108861986488346) (lf 53332690001951) (lf 53332690001951)) (lf 8389615675)) (node (node (lf 10805813397) (lf 1008913531397734458) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705568800) (lf 1112518860668239898) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 125909316706469) (lf 129753378816036) (lf 125909316706469) (lf 125909316706469)) (lf 141304358969585)) (node (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 876611) (lf 1153029268759904324) (lf 876611) (lf 876611)) (node (lf 13429788193594314407980) (lf 8781650085962545086532) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391797))) (node (node (node (lf 11275534470) (lf 3408249) (lf 11275534470) (lf 11275534470)) (node (lf 3288719405) (lf 8412616113201252728878) (lf 3288719405) (lf 3288719405)) (node (lf 14430150857) (lf 6493974571253223391252) (lf 14430150857) (lf 14430150857)) (lf 2056439)) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 9150621006130030886998) (lf 8120639541) (lf 8120639541)) (node (lf 122609976598687) (lf 7305649331493499338784) (lf 122609976598687) (lf 122609976598687)) (lf 141304224719085)) (node (node (lf 122608365609119) (lf 1144021520621748288) (lf 122608365609119) (lf 122608365609119)) (node (lf 1153027619828400288) (lf 891811143516471332) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1108016365720846534) (lf 114361021104176) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770506747171700960)) (node (node (lf 1026919682362613922) (lf 9371702681051725103134) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1712333) (lf 1153051258992459884) (lf 1712333) (lf 1712333)) (lf 69826572574767) (lf 3506497))) (node (node (node (lf 43433863536647) (lf 3539327) (lf 43433863536647) (lf 43433863536647)) (node (lf 132503030849705) (lf 9372026952319524274228) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101141145) (lf 8707655917696434176020) (lf 15101141145) (lf 15101141145)) (lf 8389566565)) (node (node (lf 1253527) (lf 1080971124496269356) (lf 1253527) (lf 1253527)) (node (lf 4228341787) (lf 9372063014101892137072) (lf 4228341787) (lf 4228341787)) (node (lf 8657838113) (lf 129753110380576) (lf 8657838113) (lf 8657838113)) (lf 141304358887615)) (node (node (lf 35736342749209) (lf 1117009268907638868) (lf 35736342749209) (lf 35736342749209)) (node (lf 954875284611965122) (lf 1112511165563125808) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7584129097) (lf 8781587024572645507120) (lf 7584129097) (lf 7584129097)) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 9371981904228622581790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 7231844330904412749838) (lf 14966989007) (lf 14966989007)) (lf 9372026984762365821102) (lf 3260747)))) (node (node (node (node (lf 286727) (lf 3293533) (lf 286727) (lf 286727)) (node (lf 7315234853) (lf 8486403086197690269736) (lf 7315234853) (lf 7315234853)) (node (lf 1080987069898670284) (lf 107761669537806) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8657969233)) (node (node (lf 10403111059) (lf 878297595318222876) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 8855473088855513284672) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389402715) (lf 87971265249306) (lf 8389402715) (lf 8389402715)) (lf 2089207)) (node (node (lf 981871590655615122) (lf 954870335466537012) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575583) (lf 12013699092) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 9445795903220870905888) (lf 15504007331) (lf 15504007331)) (lf 70926889590849)) (node (node (lf 123708011454617) (lf 1135032463510175844) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512069) (lf 17180917879) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565946594) (lf 130856782774366) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 7379481350381815316524) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916693) (lf 8781541969884674048014) (lf 14295916693) (lf 14295916693)) (lf 1085498367919390896)) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466535) (lf 9298185943824139583560) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 130852219371546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980598971)) (node (node (lf 52229017165851) (lf 1116999922454822970) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 882803943993278496) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705543946405) (lf 7674728330355460833316) (lf 134705543946405) (lf 134705543946405)) (lf 141304358904001)) (node (node (lf 88255274378863047984037892) (lf 9150395792063801491480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679555) (lf 1112518863621029958) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 8707800060372300988486) (lf 132507057823917) (lf 132507057823917)) (lf 3359031))) (node (node (node (lf 13423149208) (lf 3506553) (lf 13423149208) (lf 13423149208)) (node (lf 7583703087) (lf 8855446057362144362542) (lf 7583703087) (lf 7583703087)) (node (lf 16711950551) (lf 8707583860102396117012) (lf 16711950551) (lf 16711950551)) (lf 2056419)) (node (node (lf 14429642887) (lf 1008913530189774888) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9150666047623862812768) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 8781388857392947822624) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140754468946156)) (node (node (lf 122606218076303) (lf 1026930679290298440) (lf 122606218076303) (lf 122606218076303)) (node (lf 680003) (lf 1112511164757819428) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 140749300564016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770504547611443392)) (node (node (lf 3154452519) (lf 8486367051903113101342) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 7231790287708884205582) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422) (lf 3195205))) (node (node (node (lf 113260302033030) (lf 878300893584719896) (lf 113260302033030) (lf 113260302033030)) (node (lf 132504104607917) (lf 9298167921729048674362) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008923978503880856) (lf 114359142055956) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 7852433461)) (node (node (lf 12416393365) (lf 878304193596047406) (lf 12416393365) (lf 12416393365)) (node (lf 137451705688242) (lf 806229005224329230) (lf 137451705688242) (lf 137451705688242)) (node (lf 17248821471) (lf 7674728328156437577760) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 53330676293663) (lf 1026938375871692886) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 13154803780) (lf 1630279) (lf 1630279)) (node (lf 6778593321) (lf 108864805060676) (lf 6778593321) (lf 6778593321)) (lf 3277077)) (node (node (lf 11342766245) (lf 6641611585233067819048) (lf 11342766245) (lf 11342766245)) (node (lf 16040714439) (lf 8707583856803861233678) (lf 16040714439) (lf 16040714439)) (lf 7584211053) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 8265096200508301541416) (lf 15906250925) (lf 15906250925)) (node (lf 102157552558725185994768402) (lf 129751902421006) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303419363565)) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 9372026958916594040896) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389304349) (lf 7674584209669826576410) (lf 8389304349) (lf 8389304349)) (lf 13872528070710259515448)) (node (node (lf 1286173) (lf 1080971125033140276) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 1112518860265586708) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 7305703376888051138596) (lf 6778806341) (lf 6778806341)) (lf 70926621089889)) (node (node (lf 1008911880453079192) (lf 1135033563021803622) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027399365) (lf 936856486645727300) (lf 14027399365) (lf 14027399365)) (node (lf 59930565189677) (lf 140753461313646) (lf 59930565189677) (lf 59930565189677)) (lf 3195179))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 855780697969049742) (lf 8412580083304722071596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 8781650056275731136526) (lf 1761367) (lf 1761367)) (lf 958547)) (node (node (lf 954862087519248530) (lf 1080971123556745246) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2023615) (lf 9371981927318366765128) (lf 2023615) (lf 2023615)) (node (lf 140202833862875) (lf 8707745992987516633114) (lf 140202833862875) (lf 140202833862875)) (lf 16846250171)) (node (node (lf 86441664369572614550765582) (lf 954870336271843392) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197695665) (lf 936847139521822752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 7674737337554715590692) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 8486529178191163850776) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 1112518864292118608) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 8781713137456840015942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3522871))) (node (node (node (lf 1671340) (lf 3416479) (lf 1671340) (lf 1671340)) (node (lf 4362477609) (lf 9298185929530488422446) (lf 4362477609) (lf 4362477609)) (node (lf 16711868569) (lf 7674584206371291693076) (lf 16711868569) (lf 16711868569)) (lf 1859763)) (node (node (lf 10330428900450345598996) (lf 1116999921246863400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 9372063005305799114848) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 7674638256163890004000) (lf 1843297) (lf 1843297)) (lf 70927023726687)) (node (node (lf 8191075032088930599054) (lf 1135017070347386952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1728707) (lf 16577331248) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 8707746005082144538672) (lf 6913040425) (lf 6913040425)) (lf 3260675)) (node (node (lf 11745435815) (lf 8412724190796216795166) (lf 11745435815) (lf 11745435815)) (node (lf 5436465167) (lf 8781316789903305113614) (lf 5436465167) (lf 5436465167)) (lf 140203907735783) (lf 3342661))) (node (node (node (lf 3288604687) (lf 954870333587488792) (lf 3288604687) (lf 3288604687)) (node (lf 1080969475564880044) (lf 8486403099391829803072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1117015867118911640) (lf 140747421515796) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712114357)) (node (node (lf 12416458905) (lf 963877534318641198) (lf 12416458905) (lf 12416458905)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 9445615759235775758368) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841401)) (node (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 13959299123) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120770601) (lf 130855037943876) (lf 8120770601) (lf 8120770601)) (lf 3424537)) (node (node (lf 12416524453) (lf 7822203205952626606120) (lf 12416524453) (lf 12416524453)) (node (lf 16040714383) (lf 90169483231246) (lf 16040714383) (lf 16040714383)) (lf 8657969263) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 3288719375) (lf 9371954888128416448552) (lf 3288719375) (lf 3288719375)) (node (lf 14430134419) (lf 7674728318260832927758) (lf 14430134419) (lf 14430134419)) (lf 141303419363505)) (node (node (lf 83418980840616371454885892) (lf 1080971123422527516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516119) (lf 8412670170690432434248) (lf 516119) (lf 516119)) (node (lf 1567320846086340636) (lf 8191147086930162090010) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 1153058410315284664)) (node (node (lf 2214830101) (lf 878307492936286266) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 882803943590625306) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 107763145932836) (lf 6778560549) (lf 6778560549)) (lf 141304359002361)) (node (node (lf 11208532131) (lf 1144046259834699888) (lf 11208532131) (lf 11208532131)) (node (lf 647235) (lf 1062957276212330564) (lf 647235) (lf 647235)) (node (lf 68727060930605) (lf 8191291225207982391364) (lf 68727060930605) (lf 68727060930605)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 8412580084404233699374) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038151) (lf 6493947549655459119124) (lf 14967038151) (lf 14967038151)) (lf 2056437)) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 9150593983432754987092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 8781713113267584204826) (lf 140202833862815) (lf 140202833862815)) (lf 8658067565)) (node (node (lf 88521357582479) (lf 1035935129564659776) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027620231119024) (lf 1112519960582537248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024039) (lf 8707863092075386617892) (lf 6913024039) (lf 6913024039)) (lf 141303956250849)) (node (node (lf 125906229469349) (lf 8264898036627138740254) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 1112518865231642718) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 3154370575) (lf 3383707) (lf 3154370575) (lf 3154370575)) (node (lf 97318524526761) (lf 9298239972726016966702) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711852233) (lf 96766955749396) (lf 16711852233) (lf 16711852233)) (lf 8389599349)) (node (node (lf 88520954929301) (lf 900827139401121836) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 9150666049822886068324) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 107762877497376) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711701987074490430)) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910847266882) (lf 1112497971423395888) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016393) (lf 8191246178216592326704) (lf 8121016393) (lf 8121016393)) (lf 3514795)) (node (node (lf 15503515811) (lf 9298185920734395400222) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 9445426598155821203470) (lf 7449862223) (lf 7449862223)) (lf 140203773452463) (lf 3293511))) (node (node (node (lf 1225023082331373582) (lf 1035935126880305176) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 483379) (lf 8855446067257749012544) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 8781532965983954173972) (lf 6376087579) (lf 6376087579)) (lf 16443547861)) (node (node (lf 50031738707987) (lf 1080959575597277230) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 936847138313863182) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 8781541979780278698016) (lf 141302345375905) (lf 141302345375905)) (lf 70927023808625)) (node (node (lf 106113677910173) (lf 1080987063388209219) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466154191170060422) (lf 14899634270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742819) (lf 129755660517446) (lf 7315742819) (lf 7315742819)) (lf 3195163)) (node (node (lf 7181131823) (lf 9297942731852075089960) (lf 7181131823) (lf 7181131823)) (node (lf 6510223433) (lf 8781388847497343172622) (lf 6510223433) (lf 6510223433)) (lf 70926084202545) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 8855301938875533361192) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966728) (lf 8191147080333092323342) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 70926084186193)) (node (node (lf 5570256915) (lf 878288799225069596) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 8781650059574266019860) (lf 16846119067) (lf 16846119067)) (lf 974951)) (node (node (lf 102815008792731) (lf 878304193998700596) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 806234503185203220) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 8707863089876363362336) (lf 15504023779) (lf 15504023779)) (lf 70927023611969)) (node (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 5436416071) (lf 15973376110) (lf 5436416071) (lf 5436416071)) (node (lf 16846266603) (lf 130855843250256) (lf 16846266603) (lf 16846266603)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3260781) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 9150620980841263448104) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704818709) (lf 7674737325460087685134) (lf 5704818709) (lf 5704818709)) (lf 141303419117745)) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 8486529204579442917448) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 114359544709146) (lf 69825498701855) (lf 69825498701855)) (lf 8523833403)) (node (node (lf 87971467575444) (lf 1026927929907249210) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705503264) (lf 806234503990509600) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 134706081079493) (lf 130852890460196) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 9297870665461944008728) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 936857586157355078) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 8781713136357328388164) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424565))) (node (node (node (lf 13423018118) (lf 3424633) (lf 13423018118) (lf 13423018118)) (node (lf 35737416622121) (lf 8486403089496225153070) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 87970862596116) (lf 16711868629) (lf 16711868629)) (lf 2023651)) (node (node (lf 14429642899) (lf 900827139132686376) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 8486529217773582450784) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 7674584212968361459744) (lf 140202699579551) (lf 140202699579551)) (lf 1153060609606975724)) (node (node (lf 87421577519247) (lf 954873085252239432) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 1112497970618089508) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 122057602613296) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770506747171700928)) (node (node (lf 1026919682631049378) (lf 9150422816960100646942) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15906480325) (lf 1153057310131617900) (lf 15906480325) (lf 15906480325)) (lf 69826438324271) (lf 3522881))) (node (node (node (lf 9961593105864873598982) (lf 878287699444989976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132504104607919) (lf 9150548933142830039098) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950489) (lf 8781442893991406600212) (lf 16711950489) (lf 16711950489)) (lf 8389566549)) (node (node (lf 10805780629) (lf 1116999921515298860) (lf 10805780629) (lf 10805780629)) (node (lf 8254873627) (lf 9372081028500401651824) (lf 8254873627) (lf 8254873627)) (node (lf 70925010214945) (lf 130852622024736) (lf 70925010214945) (lf 70925010214945)) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 1135023667417153620) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026932878649893058) (lf 1062947930162167856) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584129065) (lf 8707863098672456384560) (lf 7584129065) (lf 7584129065)) (lf 3260687)) (node (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 16040730831) (lf 7305631307199385174030) (lf 16040730831) (lf 16040730831)) (lf 9372026984762097385646) (lf 3293515)))) (node (node (node (node (lf 548871) (lf 3342685) (lf 548871) (lf 548871)) (node (lf 59926672416805) (lf 8855337967672552390696) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080987069898670280) (lf 108861181181966) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8657969201)) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9150620994035402981440) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389353557) (lf 8707583863400931000346) (lf 8389353557) (lf 8389353557)) (lf 2023655)) (node (node (lf 981886983952629915) (lf 1008913530995081268) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114341567) (lf 891811142442729492) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 9445804910420125663264) (lf 15772442787) (lf 15772442787)) (lf 70926889525345)) (node (node (lf 864779649745649816) (lf 1144039662764933220) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 13490512069) (lf 17181892736) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 140752387571806) (lf 1941613) (lf 1941613)) (lf 3309861))) (node (node (node (lf 1171591) (lf 3211631) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 8486285994806401679404) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416773) (lf 9445624756539425865742) (lf 16443416773) (lf 16443416773)) (lf 9445818464107209818288)) (node (node (lf 810733705035423890) (lf 1008913529518686238) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466519) (lf 9371972920119112007752) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 140747824168986) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114816747)) (node (node (lf 52229017165839) (lf 1135014320964337722) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744817) (lf 1112496870838009888) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260036) (lf 8191237164420267802660) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 8412580072309605793816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794253) (lf 1071965574978715718) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 8781587036667273412678) (lf 139104396091565) (lf 139104396091565)) (lf 3408183))) (node (node (node (lf 13758734493) (lf 3539321) (lf 13758734493) (lf 13758734493)) (node (lf 35737416605737) (lf 8486529190285791756334) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255833) (lf 9445453623052120358932) (lf 15101255833) (lf 15101255833)) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 1026927928699289640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9298240000213807661152) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 96767761055776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139105000128748)) (node (node (lf 122608365592731) (lf 1035937878545055816) (lf 122608365592731) (lf 122608365592731)) (node (lf 811075) (lf 1062947929356861476) (lf 811075) (lf 811075)) (node (lf 7584145509) (lf 7305793455477668479024) (lf 7584145509) (lf 7584145509)) (lf 9482761497348356702400)) (node (node (lf 6912548903) (lf 8855301933377975222302) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 7305577264003856629774) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332567638062) (lf 3227973))) (node (node (node (lf 113261375774854) (lf 878304192119652376) (lf 113261375774854) (lf 113261375774854)) (node (lf 132504104607913) (lf 9150611983537613340730) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 122055723565076) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980582645)) (node (node (lf 1253525) (lf 878307492130979886) (lf 1253525) (lf 1253525)) (node (lf 1126004372998078618) (lf 806232303759261710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321377) (lf 8191237162221244547104) (lf 15101321377) (lf 15101321377)) (lf 9445881518900173848766)) (node (node (lf 2214830105) (lf 1035945575126450262) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 16577495108) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098313) (lf 114362363281476) (lf 8121098313) (lf 8121098313)) (lf 3326229)) (node (node (lf 11879653543) (lf 6862972514117985091624) (lf 11879653543) (lf 11879653543)) (node (lf 13893165199) (lf 8781370833098833657870) (lf 13893165199) (lf 13893165199)) (lf 70926084202605) (lf 3244369)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218149) (lf 8412670153098246389800) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 130851414065166) (lf 14430150867) (lf 14430150867)) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 9298276011418640646208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567320846489043028) (lf 8707601877799440515098) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 17249018101)) (node (node (lf 18143888236565) (lf 1116999922052169780) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819226783) (lf 1112479278249050138) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 7674638258362913259556) (lf 59930162520133) (lf 59930162520133)) (lf 70926621089857)) (node (node (lf 1008911880453062808) (lf 1144040762276560998) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14027399365) (lf 1112503470323793988) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478765) (lf 7674737355146901635140) (lf 68726792478765) (lf 68726792478765)) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410598) (lf 8855301941074556616748) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 9445732842930482954254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 958515)) (node (node (lf 954862087519273109) (lf 1116999920575774750) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1368215) (lf 9150666034429723279432) (lf 1368215) (lf 1368215)) (node (lf 123710025195679) (lf 8707863086577828479002) (lf 123710025195679) (lf 123710025195679)) (lf 9372081034554964132026)) (node (node (lf 88521357615247) (lf 963877535526600768) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197695649) (lf 1112503467907874848) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074083391570215076) (lf 8707755005684329529380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224686305)) (node (node (lf 125905692565667) (lf 8855473066865280729112) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925327) (lf 1071971072536854608) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 9445804931310846591046) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440955))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (node (lf 7583703081) (lf 8855473078959908634670) (lf 7583703081) (lf 7583703081)) (node (lf 15101239497) (lf 8191093040436098662420) (lf 15101239497) (lf 15101239497)) (lf 1728691)) (node (node (lf 1261038683667218452) (lf 1135014319756378152) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622837) (lf 9372081019704308629600) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 8191147090228696973344) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634747998)) (node (node (lf 8191210140627843104918) (lf 1144024264971190339) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1859779) (lf 882803945067020336) (lf 1859779) (lf 1859779)) (node (lf 8121098343) (lf 8781532981377116962864) (lf 8121098343) (lf 8121098343)) (lf 3318163)) (node (node (lf 11342766215) (lf 9150593953745941037086) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 9445399576558056931342) (lf 6375989319) (lf 6375989319)) (lf 132507192058031) (lf 3162439))) (node (node (node (lf 5436088335) (lf 963877532842246168) (lf 5436088335) (lf 5436088335)) (node (lf 1080969475564880040) (lf 9298059838636526469184) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 7305793440084505690132) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 1515673) (lf 1008913530592428078) (lf 1515673) (lf 1515673)) (node (lf 4362592303) (lf 16577052686) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 7674737335355692335136) (lf 17248821457) (lf 17248821457)) (lf 70927023841393)) (node (node (lf 53330676293657) (lf 1144031966183538774) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093634) (lf 13960110160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160192310947151912) (lf 140750642741316) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3490073)) (node (node (lf 12416589993) (lf 8412499016312405999656) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125265038) (lf 7231862345302922264590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584211025) (lf 3227987)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 8486529186987256873000) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8191237152325639897102) (lf 14698569875) (lf 14698569875)) (lf 132507191877809)) (node (node (lf 83418980840616371656237060) (lf 1116999920441557020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123072213014) (lf 9371900862525073948744) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846488993820) (lf 8707655920994969059354) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 2056315)) (node (node (lf 88521223397525) (lf 900827140340645946) (lf 88521223397525) (lf 88521223397525)) (node (lf 70922862469153) (lf 1112496870435356698) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930162274341) (lf 108862657576996) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002353)) (node (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 1112518863486812228) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 8707800059272789360708) (lf 68726792429613) (lf 68726792429613)) (lf 3440943))) (node (node (node (lf 13490135175) (lf 3539315) (lf 13490135175) (lf 13490135175)) (node (lf 1071961176664227982) (lf 8486367060699206123566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 7305604288900155785236) (lf 122609976533143) (lf 122609976533143)) (lf 2007267)) (node (node (lf 5838725143) (lf 878296496611885096) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 8855464092651374805076) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 6493992592248802672672) (lf 122610245099679) (lf 122610245099679)) (lf 8389566573)) (node (node (lf 122606352326807) (lf 1080971125838446656) (lf 122606352326807) (lf 122606352326807)) (node (lf 1153027620231119008) (lf 806241101328810020) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927751) (lf 8781713118765142343716) (lf 7449927751) (lf 7449927751)) (lf 141303956250817)) (node (node (lf 125906229502117) (lf 8412471989217083588638) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398220994) (lf 1153057309192093790) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 62129856929895) (lf 8781713150650979549278) (lf 62129856929895) (lf 62129856929895)) (lf 3408193))) (node (node (node (lf 5301854223) (lf 3408255) (lf 5301854223) (lf 5301854223)) (node (lf 106114751783085) (lf 9150422829054728552500) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295834777) (lf 7231916391796985692180) (lf 14295834777) (lf 14295834777)) (lf 8121131109)) (node (node (lf 10268893333) (lf 954870334929666092) (lf 10268893333) (lf 10268893333)) (node (lf 12416524441) (lf 9150666050922397696102) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 108862389141536) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985967)) (node (node (lf 1318945) (lf 1026937276360065108) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 936847140595564592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 8707755012281399296048) (lf 8121016361) (lf 8121016361)) (lf 3547567)) (node (node (lf 11745419399) (lf 9371972897029367824414) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 6051252710184853962766) (lf 6375989263) (lf 6375989263)) (lf 9372026984762366017742) (lf 3162443))) (node (node (node (lf 149538950479904) (lf 1080971123154092056) (lf 149538950479904) (lf 149538950479904)) (node (lf 1482931) (lf 9150593972437638709312) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 8707754996888236507156) (lf 14967070931) (lf 14967070931)) (lf 16443547829)) (node (node (lf 10404368998033204142098) (lf 1080971124630487086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341791) (lf 999897533097164814) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564843680) (lf 9445624766435030515744) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023808609)) (node (node (lf 123705863954589) (lf 1080987068958376032) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 16577708126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893035) (lf 130855172161606) (lf 893035) (lf 893035)) (lf 3244315)) (node (node (lf 7181131811) (lf 9371729708147047514152) (lf 7181131811) (lf 7181131811)) (node (lf 7583965257) (lf 96766553096206) (lf 7583965257) (lf 7583965257)) (lf 62129856716849) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3195229) (lf 548869) (lf 548869)) (node (lf 3288703013) (lf 9150449844055423057960) (lf 3288703013) (lf 3288703013)) (node (lf 1008921229322191048) (lf 8707655914397899292686) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 70926084186161)) (node (node (lf 10134659219) (lf 878294296783290396) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 9150611986836148224064) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1126021967331868826) (lf 8781713109969049321492) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 974935)) (node (node (lf 120407194837147) (lf 878307492533633076) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 1112479277846396948) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 8781650066171335786528) (lf 15772459235) (lf 15772459235)) (lf 70926889590897)) (node (node (lf 123705863938201) (lf 1080989267981631588) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436416069) (lf 17180917811) (lf 5436416069) (lf 5436416069)) (node (lf 16040943843) (lf 140751448047696) (lf 16040943843) (lf 16040943843)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 9150666016837537234984) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308434414017740820) (lf 8191246159524894654478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153054011731837136)) (node (node (lf 117108525703317) (lf 878307491057238046) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023609) (lf 8855464086054305038408) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 122056126218266) (lf 69825364451359) (lf 69825364451359)) (lf 17114833147)) (node (node (lf 1302559) (lf 1035935129162006586) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268019740704) (lf 12013797408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079461) (lf 140748495257636) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969537)) (node (node (lf 55528894308389) (lf 6420223625954293252120) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972610) (lf 1112503470458011718) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788193594314358828) (lf 9445795923012080205892) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506485))) (node (node (node (lf 13423149190) (lf 3449251) (lf 13423149190) (lf 13423149190)) (node (lf 3288719401) (lf 9150485876150976970798) (lf 3288719401) (lf 3288719401)) (node (lf 14430150809) (lf 7674566191972782178324) (lf 14430150809) (lf 14430150809)) (lf 2023635)) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 9371972933313251541088) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194702) (lf 8191093047033168429088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609606975724)) (node (node (lf 122606218076311) (lf 963880284506996808) (lf 122606218076311) (lf 122606218076311)) (node (lf 565315) (lf 936847139790258212) (lf 565315) (lf 565315)) (node (lf 1108012517094375590) (lf 129754184122416) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9482770506747171569856)) (node (node (lf 1026919682631073957) (lf 9297996769550045495326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1679557) (lf 5682263785514463297550) (lf 1679557) (lf 1679557)) (lf 69826438291503) (lf 3547567))) (node (node (node (lf 113811198828687) (lf 878288798956634136) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751766697) (lf 9298122885732774887482) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711753881) (lf 107762072190996) (lf 16711753881) (lf 16711753881)) (lf 8389566517)) (node (node (lf 101715631349909) (lf 1135014320024813612) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 9372081032898448162936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450596896) (lf 140748226822176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445881521099734106334)) (node (node (lf 4362346527) (lf 1144030866671910996) (lf 4362346527) (lf 4362346527)) (node (lf 1026937276696404162) (lf 1112518862144634928) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121000009) (lf 8781650074967428808752) (lf 8121000009) (lf 8121000009)) (lf 3326223)) (node (node (lf 3288670245) (lf 9372026940224896368670) (lf 3288670245) (lf 3288670245)) (node (lf 14027448463) (lf 7674566188674247294990) (lf 14027448463) (lf 14027448463)) (lf 9372022478413690945710) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 11879686309) (lf 9150485872852442087464) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898653896) (lf 114358739402766) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7583965233)) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 9150666030031676768320) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389353501) (lf 6493992588950267789338) (lf 8389353501) (lf 8389353501)) (lf 2023639)) (node (node (lf 981886983818403986) (lf 1026927929504596020) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 936847138716516372) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 96768029491236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889525313)) (node (node (lf 1008894837821505688) (lf 1080990367493259366) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14027399367) (lf 891820490371940420) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930667) (lf 130857722298476) (lf 68727060930667) (lf 68727060930667)) (lf 3326245))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (node (lf 131403384938639) (lf 8855220876281263800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 8781587005880947834894) (lf 14295802005) (lf 14295802005)) (lf 1153054011731607728)) (node (node (lf 954848893111279762) (lf 1026927928028200990) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1564839) (lf 8855473093253559795784) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 7305793443383040573466) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816731)) (node (node (lf 52228882915343) (lf 1144021520219095098) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744801) (lf 891811143248035872) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 8707745998485074772004) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751857)) (node (node (lf 95119098552483) (lf 9298023787849274884120) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925325) (lf 1153030368271532102) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 8707863110767084290118) (lf 139104127590573) (lf 139104127590573)) (lf 3424567))) (node (node (node (lf 1409180) (lf 3187075) (lf 1409180) (lf 1409180)) (node (lf 4362477613) (lf 8855464071760653877294) (lf 4362477613) (lf 4362477613)) (node (lf 16711868617) (lf 90169885884436) (lf 16711868617) (lf 16711868617)) (lf 2056371)) (node (node (lf 1253401) (lf 1035935127954047016) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9372026976508780085344) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 7231916398394055458848) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140754468897004)) (node (node (lf 122606218043535) (lf 1080973874818842696) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1112518861339328548) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 7674728336952530599984) (lf 8121016421) (lf 8121016421)) (lf 3162371)) (node (node (lf 6912598055) (lf 9150449838557864919070) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 8191020979543525720078) (lf 6376005711) (lf 6376005711)) (lf 110621361578709332299202606) (lf 3260741))) (node (node (node (lf 113261375897743) (lf 878307490654584856) (lf 113261375897743) (lf 113261375897743)) (node (lf 864788446912544936) (lf 9372062984415078187066) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117010369560772760) (lf 129752305074196) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16712114405)) (node (node (lf 12416458905) (lf 900827139535339566) (lf 12416458905) (lf 12416458905)) (node (lf 137451504287898) (lf 806234502782550030) (lf 137451504287898) (lf 137451504287898)) (node (lf 141302345490641) (lf 8707745996286051516448) (lf 141302345490641) (lf 141302345490641)) (lf 9408965512754617893054)) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 4362346525) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 13289021510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098281) (lf 122058944790596) (lf 8121098281) (lf 8121098281)) (lf 3375385)) (node (node (lf 101716705222821) (lf 7084333443002902364200) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040845519) (lf 9445453619753585475598) (lf 16040845519) (lf 16040845519)) (lf 62129856946257) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 129754184655012) (lf 8265105207707556298792) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 140747018862606) (lf 14698586323) (lf 14698586323)) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 1026927927893983260) (lf 46732801187861) (lf 46732801187861)) (node (lf 516153) (lf 9372062987713613070400) (lf 516153) (lf 516153)) (node (lf 1567305452923551772) (lf 96767358402586) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 16712114361)) (node (node (lf 2214830107) (lf 1135014320561684532) (lf 2214830107) (lf 2214830107)) (node (lf 17114325167) (lf 806241100657721370) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 8191147092427720228900) (lf 7315693637) (lf 7315693637)) (lf 70926620958785)) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 999906881429028932) (lf 1646789) (lf 1646789)) (node (lf 68727060930661) (lf 8191246189211708604484) (lf 68727060930661) (lf 68727060930661)) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 8486529189186280128556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419007622332438) (lf 8781713106670514438158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 1134993975838007326) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 9372026963314640552008) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 8781650062872800903194) (lf 140202833862871) (lf 140202833862871)) (lf 2072701)) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197630113) (lf 1062947929088426016) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820014244) (lf 8191291207615796346916) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304224686273)) (node (node (lf 99517413531813) (lf 9372026936926361485336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 1112519963803762768) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 8707863116264642429008) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506491))) (node (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 9150620984139798331438) (lf 7583834161) (lf 7583834161)) (node (lf 16711950549) (lf 8707601874500905631764) (lf 16711950549) (lf 16711950549)) (lf 9224480056518695862450)) (node (node (lf 1261038684137005078) (lf 1144021519011135528) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526441) (lf 8855473108646722584676) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 8707655924293503942688) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843104910) (lf 1144024269602144328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 1112496871911751728) (lf 1613893) (lf 1613893)) (node (lf 7584145481) (lf 9445615768031868780592) (lf 7584145481) (lf 7584145481)) (lf 3326211)) (node (node (lf 15503532199) (lf 9298167906335885885470) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 6493947546356924235790) (lf 7449731143) (lf 7449731143)) (lf 140203907735727) (lf 3211591))) (node (node (node (lf 5436219407) (lf 1008913529116033048) (lf 5436219407) (lf 5436219407)) (node (lf 1080969475564863656) (lf 9371846814931498893376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 778331) (lf 7674728321559367811092) (lf 778331) (lf 778331)) (lf 16980549845)) (node (node (lf 1269787) (lf 1026927929101942830) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 882803942785318926) (lf 4362592287) (lf 4362592287)) (node (lf 15101206689) (lf 8191246169420499304480) (lf 15101206689) (lf 15101206689)) (lf 70927023841377)) (node (node (lf 6510092321) (lf 1026943873429831776) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 13959618640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 114362497499206) (lf 1925227) (lf 1925227)) (lf 3522841)) (node (node (lf 828759099802173604) (lf 8486285992607378423848) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1712209) (lf 8191093037137563779086) (lf 1712209) (lf 1712209)) (lf 7584210993) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (node (lf 61026184060943) (lf 8855464068462118993960) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 8707745986390446866446) (lf 1744981) (lf 1744981)) (lf 141303419347153)) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515699) (lf 9371909869724328706120) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 8781442897289941483546) (lf 1826911) (lf 1826911)) (lf 8523849851)) (node (node (lf 10805813403) (lf 954870335869190202) (lf 10805813403) (lf 10805813403)) (node (lf 11806208975238511067168) (lf 936847139119169562) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 130307497681093) (lf 114360215797796) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002337)) (node (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 1071964475467087940) (lf 876623) (lf 876623)) (node (lf 13429788193594314408036) (lf 8781587035567761784900) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178801))) (node (node (node (lf 13490266247) (lf 3252619) (lf 13490266247) (lf 13490266247)) (node (lf 1450033) (lf 8855301942174068244526) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8781343814799604269076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007251)) (node (node (lf 10671562903) (lf 878297596123529256) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 9372026969911710318676) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612319) (lf 90170691190816) (lf 140202699612319) (lf 140202699612319)) (lf 14020102025499227619436)) (node (node (lf 105014166282383) (lf 1116999922857476160) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231053472) (lf 12013830180) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6912794663) (lf 107763951239216) (lf 6912794663) (lf 6912794663)) (lf 141303956119745)) (node (node (lf 810742502202319010) (lf 8486258965512056012830) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027432133) (lf 1071986465699643500) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574823) (lf 9445804944504986124382) (lf 69826572574823) (lf 69826572574823)) (lf 3440961))) (node (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 132503030849709) (lf 9371846808334429126708) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711852185) (lf 7674638249566820237332) (lf 16711852185) (lf 16711852185)) (lf 8121131093)) (node (node (lf 10268893333) (lf 1026927928967725100) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 9372026979807314968678) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 114359947362336) (lf 8657838161) (lf 8657838161)) (lf 141304358985919)) (node (node (lf 35736342749213) (lf 1035944475614822484) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953940559313576148996) (lf 1112503468981616688) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 8191291214212866113584) (lf 6912811049) (lf 6912811049)) (lf 3383707)) (node (node (lf 15503581351) (lf 8855473070163815612446) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 6493974567954688507918) (lf 7449731087) (lf 7449731087)) (lf 9372026984762366017710) (lf 3195211))) (node (node (node (lf 1204243) (lf 1116999920173121560) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 9298167925027583557696) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 8191291198819703324692) (lf 16846151899) (lf 16846151899)) (lf 16443416757)) (node (node (lf 10404369013426501156891) (lf 1116999921649516590) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341883) (lf 1062947927880466446) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8191291205416773091360) (lf 6913040483) (lf 6913040483)) (lf 70927023808577)) (node (node (lf 106113677910169) (lf 1117015865977405536) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 15839158380) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 140750776959046) (lf 909419) (lf 909419)) (lf 3277083)) (node (node (lf 1342130966160048162) (lf 9150422822457658785832) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7584096337) (lf 7231916388498450808846) (lf 7584096337) (lf 7584096337)) (lf 8657969261) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p28756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6601680469e2f16242c386569e1305047694eef82823b8a772ce631b5a0f6c6d44e6387a20f3c6d847f79cc61fda413c3cb073e0e747728eef181a35ec6bb83dd1af20f0c78c8cdd09e238c42038c691e123be424d880b102a209c78b4f09884a3c2278cceef00e6303278bceed0b453c561cc840c9da713cc7694f138c7a192c3664f118c321b842f14f0f8cda1b32786c6ab05d53c2e1aa86569ddf3b946bb83c31df23b946bb8eef1af60f0c7188c6907960e7c1ce8de1040a168c41288311012126424d84d3084a101c784c3931ad53bbe7728d77078635ec1e5839f073a33747718de100a2081408985a3104a20c44048f091946052c7778d789e130e7c6bd8ee51aee378410285a3103e213c3c887790786014408983cb1dc600b40368219024e0e74783c0fd001e07fa77bc11f1dee0142079c0f303253c16016806c9e0703d40214f0185b20ce277fc4d709313bf676781929df7386440f4ef98226014277bc3ad02153bd627d8ec09de703940224ef187860142777c4d909313bb61028de09dcb0f4c6068ee5079e3bac0a08d789dd701e466e480790a2201a774c037006a08c4767868f0326114c0798747057619043664ee7904a385424c4ee587a630341e58ee3805a01aa770cd7f0dc235f276fc3ad07523b76347868b098d3a5e1d583a91d2d3b6e28b851b1a793b6615586530a893b5e0f980488eab1d541af477f90621dfa76ac61b0bc53b4e37084cc9da3133c4054ecf865e0cd415d4ecd87563b2e141828100413b2634a86569d8f1d342eb87469d8b0cd43a64e57827604fc15d44cf902a209a265c4cf0766132a375c68b0626395a174c68b0dd50a4613f829305220ba40d9808900410d9e1cb83669d8709f405282d305253aee13f8eba9d8318642054ebf854a0a840ad47e78fce0e9a75ec7cb0fd53aee18882e89d730c3419d477590321dd406b4eb788ca011275ac8511041396e72d82889d6711c423587231d6319c434d4eaf861a1cac1a042e784f603e4173485b84f60b9a42cc85b10b13ab623d812f01f93aae0c4833e9d53020407e47cb90a21f2a42bc7d5103d1f163e287c710ad3a9e07680448f4b211c3d24ea5812a0a22751c1d304660a840fb4ea1862a08ca74fc18700893a760eb85468f7b1ef418f4e9586123a5274dc0bd082210da74cc68b096e1bac158843e9ccb39941444e978722207274ac1d304c208ca729c6891ca53a4e1cc84069d2303c40224e8f862e175c0e9823c9d1b1a2416f8e529d170c5c2f04e8985ae0c34136833a9d030cec15781f68d371a2416f869a8ff71a2434d47a99d021fea3aec75d0f510a2613c82889d0f1a2c35386e69d0b39d406a4e8384fa0b3c33c82929cbb1a3472e4e8190b6210273fc2a30465374e13f8dd29cfb16b43654e7b8f7e211642388449cf319d43644e7781ae39d63ad884a9ce7175c11b4e6d84fe39b23d1c27d059e0a4a3b8c5ab0385055e72c884282a7054c15881568eb31e8c3ac877101a939c63ae87c49cdf03c40214773908e1dca736c30705d11eae04780d28ebf0a743d5875f1cd71dbc06b4e698d1219bc72e82a30d35399e344867305aa1a6a732ce5f01a5398e42987709cc339043b74e5f9cb21dc272ec5050a8d396e3de8e5990a61e8a72bc6b10dd539563af87ab053937c614e8df10edd394e336869a9ca3118c0234e4f8c9e0aea726c6a70cad392e3dd831e9c93119423080489c8f1a9c364475b8eb61dd2722c27f0d161ac432b4e4384fa0a4214ac27d0529390642d87fa84731a9c3744237846e0abc11c4e3f8336078a3b5c8310ed51b3e13f82eb0c860aea147c27d051d1b2e367863b0d9538f613f86ab05dd38ee33a86cd0c9614ba71cc27f05d138de33b86cc8a6f0bd4193829d1be21eea298c68d03b6142c2a243438a6218f429b433f86860a8419f4ae1951e2b8437c8ae29c6b02240854e338cf614b2718c12300a138be0538050865b0ccc19682ba903b10ec1bb47558fa215d43aa881c9c5b0854715c3c900a538a64118e27907e1f323cec2af067510e634384388447088c14e879d108e1eba1bcc35106f138961e380529c470b5c16e81929c43083c0294e1f8dc213bc2f183bb098d38760eb85489baf01ac0368047008a032418a82dd1bad386e3018e169c33213c3c84e178a2e168270ac8311011384e1a3851d06bd38461a3851d004e0d7a3ccc7550f31383e2c083bc9c1b03940564e0b8fa21e3640a878c8f2721443c94de39bc61e4a704c4810779381e2bf821d03fd381601381e71c07146c0d54e01808e01146ffc2dd03ed37f621a86370ffa37ee42988389bf30f0c20447d5909e1f526fbc019008d37d62f885a09be70a743d08df190b61eaa6f7c1f1008d37b61e086151bd70f942044ddb86321a9c6ed4761909e1d826f4c0e10575379e42787789bcb1dec6f1c8510ec537861e180528f1720fc3c54ddf87ce01b2207c3af076a101a206c40d0752103a40bc819102d377620884349bb71a2c25d871f0dd5027e04f80209bb30fbc2f24dd78d1a075c15d4dd58626374e35882ec9ba30f1c1b2416b85ee05ac19345db8d16176c6e7c1df0a9537366e58add0aca28926e5c54d0aa6289a6e4c1d70a89371e21f80c108e52b0e34286871585371617982f51471370e15e83209b830ee40d7c1af004126ae15e82c71355) (q (ReplayFast.packedGroup 6 0x13a7aec3db07be36040a08c0e9eb70cdc0c94f59844207fa7a4cf491b0d3d5e35d8f4b09e6361a7aac19b00413d4e19b861b04e93d461cb804a8a57148c29586569e9f120441f4f4d884a0d827a5c6b70d76361c19b861b0dc21d22070c0e11b713b4e2698ed309313d2623a8477107e3602247c48f0b453d1e40a85ca9e8b00cc1c680468023379c23c80fd00221eba79dc479020302040804f0d8a7a0dc277ac3710b961f6e40a87da9da71aec27c8d869d3707c40214e9786563cea731c4330995039e116806c81b7036c07382ba9bbb08b41f9806e9baf0fb401c80709b97145c1b04dc78afa080610d82009b8707fc00580649b7307b40fa82ba93a30fb401c806a90a70f2c037806b045a00e46c283d71aed1d561a3875490a300b46eb484f8d1e371a423c3e51de920fe1f78ed2907b1a1c74d481d87d220721aec34706b90d861a3836086b70d1c1ad435f868e0d7a21ac687086920ee3438ddc8d271a0434944378d0e10da36cc6830db11b6e34186da8dab1a0c36a46d78d061b5a1b9c34906e50dc61a483709073153c6e5428784f20a1a145c27905150dbe1a4836e906f0bcc6e1482b84fe3c3240cc7c71b71203e1f889d08fc300cc74b47c7879a398a3bbc7c70eed1ee642387e08ea7211c3a947578f721d5a3cdc7b90f351e3e3dc878e8f071ee43c1476d8f721db23b3c7b90ecd1f7642887dc9003206440047f990321fe23b4c8370ed11fd64298838882720fc2094751907e1d423ecc83f0fb11ebe42787ae8e9f213c3a747e5909e20aa3f1c84f101d18de41e86368fc320ec31b44138fea104a1d3c7e3074d1f7e3f083a68fbb1f7c1d347b18fca0e9a3d7c7dd074d0a763d8829c8ea71ebc14e40158ea600523abc75700291d463a880148e9f1d3c00a4367869e0d9a74ec68d1d3908e634582389d131cac7444e1d8d1a38721bec35106f90dd61a883748dcf1a2c37349ab859226aa177c27f05dd1bbe34586ee8dd31a2c3744363869e0d8a376c68b0dd90236141808c852709f414945478d1a151a6e7c68d1b9d152e346854a8a871a342a14dc98d1a37222a2c68d0a891526346854886f70d441bd437786a20dda287c3550a1d0da61a78368833f0a040cf443f8d1e10fa777c3f31ddd3b663248ed89e870f9c7714f418e5e3a32561c681158537461a78dd0906303bc0ca48139062204a79ec391008906360728e1f03ea07b472b8f3d031920ce11282ba902b20544194f3f8da6173279ece570656098415d803500d13cd60728f349e770cc479bc02f1e6d3ce6195822b04e93cde01882ba9e6b3c840574f31819e063a796c5790b993c8600b80429e1f0d7c6fdce290b41202678788090c06360a3d6c29d0c6e37ec3d64f0f90120f343048d7a9ddf00dc117806c9dcf19d43664ee5828a0aea6dccee507aa0f5c6dc4dd99da216923d9c29d0f8e1eca413c7491e1e1d2a3bdc8510ef520261e5882707aa0f641eb8eef101230546088c1307863c8460b86bb1bb213c4718840717923be41bf8f2d1dcd376641383d910123bbc1e583d7182a0f5460883c309d2376278ec34f077e0d8a773c395181537665f08c13047e376460b86cb1e61202640481131de23bba4e8c48102962742404ceef104e0f5c1ea83cb073e0e7478e8d891b160f0c7768ee71c623bd46368d8d0d76168c41288311012126c24c842509a639fc6b74ee79b123bb41e583c3073e0e7479b84d31dce3bb41e183cb0c323cd42044f3799c2362411f840b0c321b2c6c68f31867e3cc279ac37f1e0a0e5410c87cd1add3b9e6c686bb1dcd3cce1df8e7e9e630c7427186bb14fd0d961a783649e5f1aec6ba4dd584fe3752796c025073a0e6c212849b06ba3c6e40488310f9d27464e8810a9e231abc1744e7f8726101a3c8cf1b0f21387e016804285db09fc18882ec9bb318642028f2d1bb20c2473f83389bb33cb430c86e11e22387c6ec83bb0b0e1a3c266830b06720a8c2a34f2d8c321b843a4874b0cda1b3423f844f098d3c7677784e91e3a3bba795c4e309310bae13f82ea9e4f0dfc0224f23880e102427786289ddf209c1e683cb1e460f6460783d51dde3602792c0f103253c8e41383cd1b06082441383cd07aa36041ec8c0f1e4605440a5814f079a0f6460783d71b0a360c5bc8b75047e0f2c0168f05043208bc15d8f251e4e35b2794c2d900853c9e1c187cc9e4b0f1c7128051042e04940f980eb00853c8e79188269dcf3b9c2d14f23879a0f2c1ec8f1f9dc6303a41cc8390c6d3c261a783c7072e0d8a775c0190381274600b806a8f0f20643c349af93a205844d74b718a221682413c3cb104e35ec5b88eeb0d7635fc27d83c3081618646be83db07be35e47778c0c9dd72dc46bd88270d6e08fc1e586bb1afe3bac60683df07ba35f46bc86190dc213bc3a4874305b63c7a775c3c307963bb478e84ef1af20f6c6be861908120dfc782839504321f346b54ee980360ef25b8cd7b104e35dc1e78d790d7635fc5b884f31dd53b8624b88070fd52dc66bb83d1079e35e46bd88270d763b846bf83d3181a35f45b78b7107963bac0a08f0900de01ac265847f1dd1208641088510fd53c862778ec09e3f0ce41858309099a0eec78847cd873e0e6c70b8517103e208c427883f0f221f340ff800506bd3c761e183cb1d251de63bc8f1b909e1f223ffc8470ffd) (ReplayFast.packedGroup 6 0x3742003cd83000e303c009834b1ada0d1c02681411b0204d4652847b0afa371c3f387df0f1e389c6f18ddd1a3d378e0098007181e013409a8ca50282360423d834b1ada0d1c6c1857d009e1ec42678dc7041e386c6a14dc38102046407e4013809a001c60781411b0204d4652847b024e360c3b6877f0f021e642be83a7068e004c1a48d6d1aee389401c83ed040a01b410c81fe8d7b030c0638020800f013409386bd1b0615f40038d6d068e1f9c3c1876d0fbe389c3cd878f0fba1d8c6e3804f1bba347c1078d430436370a6eec0270a3a06647a68361035a31ac20f828501ca02d26e3c205009d1db6089811f024632947548c6a8d7b11e423b8ca502723602003c3c71b0615f402681271c620d2c7128c6b0226047c0bd8205194a11e4040801101fa207c3c4877f074e004c003800d0b2a086410d8d431c42347c28c85a1035617a40f282748b2b01946f181fe809b37741d4804d1e3d164e35d86070b4d164621280250efa379c71388051e9a164424d4191884a00942ca859309363c6c7a640618ef23d32026cddd075a01841a38d83032215f47b2804d1ed2350c10d8f311b8e07fc170800b021a329423c876d0fba1ebc6358763103e039403286bd031e04bc6c384f31b011db61a38025084a04643b64f319c321e6440f87b10d7a3d223b6c47901021f9c3d7876d100a02647698f309ed3013c03083471b0606441078d1f004e14747b48f6f9e9a0d841af8c6b083e0dfc07280af1ebf005c022404d9b0615f46ee83ad00c20d1c0c88113023e048c0268ca518d63d7c23c8081084a1e0c3d78ead100a360424d883f1edb1aec6c34f6b833207fa7b4c7d10f92133c3d785a508ee3d5c6c04f678f9211e43d74ddd9b0615f403083471c620144635811f004a329423c87af0f9203ce28b8f4c80c3360c0c88b7516f235b41e38061181e0fcc6ee8eef13a201ac0378d4300a238946bb80350462044c08f820506920aec652857d08f21ebc40f88050d7a3b4c6c38ecf01e501866b680611ec7044c1a540619ada01841a54e0987de38221b9c47508ee0ef41f78d8080c30f1c0c88e2500c20dcc014802b1aee0fac1c6837906ca011c0228541037237fa7b0c3630cf614ba5b8c41f087b0e5c1b143bb806600821b9c0611a863894102811f194a11e409183c71b0615f410d84130ec61f5c032812f1b020dcc009834903fe35dc70c838d0c06207c5b8836486e7360c2be8e25040a329423c83c703221f9c3d7879b103e20140ff8ed3032e1af46c386e109960dcc1dd883e86e710cc1f7834f077a11f41b98d77006610f4046802086e70dbc1b9837f0a720d942ee85110bd2168235ec6bb0c0e168a030ce25040a047c652812318d6020423c83c71b0606447108d1f004615f40cc86bd05c61f9c3c1879b01fa01840ff46bd878e0d246bb83eb071a00cc21dc363008a111c1bb437588760dd2209c7930afa086c3ee801303fd0b8e2be81990eae1f9a0c8cd831b0a1af42f685f11b0e350c19b82e302260642171cd851b061af42f88d430bda361c19b8191082636146c186bd0be2350c2f68d87066e0b8c60789d11aee0d242bc811f02463294635847901021f9c3d78f610eda20146b68ed3004a10940c980cf0131203e1d480508d7b0b8c60786bd0226203a731c0f100951af61718c0f0d7a203e02883a91dc51dd623c8477194a203c6c046bd88260b8c60789d11aee0d246c18d850af2057408f8123194a31ac23c80810fce1ebc3b68783103e201407e85a30b423b4c35e8e631ada0094212851d0132026c05c82c1050e1dd43d34e638af2303c4e88d7706921ebc40f85a10a2220143f3879b0fba20b43eb83c706d2374420f837f092e3d846a1821d1c0e173400586d1094a0dbc7318d809ec30f1c4e88d770692388468f802303321f9c3cd875703fe00a410c80688827360c6c28579040a38947b08d6c85c7361420982e29c531e5c0ff419189f20642281c7af091f201424b44138bd6360a171cd831b0a15e41718d431ec6104c089834b1ada0d1c02883ad0a06329408682e11b8e38643cc881f091e1ec2281c3470a0523ee79b80428827104c6c282e31a86087c02b88fa937316847148f4c91f708dc31589b88a0711e428144139b0636141718d431ec6047c65284790af2104c6b683470a071ebc40f8e1a88270f1c6c18d8505c6350c7b1811f194a048c635821f00ae08dc209862b11f5104e0408479043e15e45b98b770fba1f9c3d787df105a1e0c3cd881f100a172c2e68f3b1d5a381c2d185a11da61b4417282ff1b02140c35d86bd0a22132c36c83690866217420f84130fe93d8e6c28d830af23d92171cd830af23d9417181131ec60d2c7b342e39b0615e47b282e30696013c7b3cd6d041e347c11081990a3a07fc77d85a085c7360c2bc811f02463294635847905c635b41a387af0f73207c70b42e388f215e41e38e211a3e008c110819905c607fc00687978f361f9a1a6c51d1a3d0d2e1e3805085c702042bc8b7316ee0f1c7108d1f044206640ff87950f2e38643c987510efe207c416834d06963cec75685a30b9a0b8c17286bb0d7a1b643dc885e9ecb08147128d6d1ec63d8602781231ec200946354f638226013a7b0c3471b06047c0918ca518d611e421287af0f9220147a6859d09353d7e7128d6d068e1f9c23c8ca5023e))) (q (q (ReplayFast.packedGroup 6 0x1f3c70a839f1b0200ac1ec87c90faa0dbc219876b0ec21f443cc88150792360c1d683a9004a15e41ec802b04420194093816902c2134424e80990da2003c2e6859b03fd1d5e1ec802b016635b4635800719be10ec3e487d506e23e9c21d87d10f1a014c1028025068e1d5c7d48e21001e360c68f857d0a3a3c3c2ac81aa80c301847ce8c0e9f630ad411a4f9d98d6329404080b31ada001c092843b08f201443e483a91bce3b8c09380fc9d533d747058e04869b145c787406198d6329404080b31ada00940038cdf005604a40398d430eae0f240928d8308f2018441f834c8eaf0d1c7d48e211b061d5c68f47d38a3a15f40cc82030f220d7a3abc1990a3a1d5c3e9835e96e31ac418986e88a070c44087443b804a3aa2059c00716ea2de41e38b71016600b40288053024a0dcc6c0843b072e3744023804503720b7428183f31dde3e740fb4503805a011c02282dd1ba20f1c02981b90a2235dc1ea8349000e337c26c8477040a361470e85031a863eb46c185ab03ee14f42fb81d3043a29527d6cdf51da20e7a21dc02d071a0fb421d437387e2052c77140b3878e001c66f8c0f06e600cc1c68dd106c619ec039805310a6350c10782130a5e14140594fa98426014a1b9cc0f078e2dc41a7800719be2dd45bc8d7706920f64039805100a6350c09282131b0615f47d683971ba20d8c1b985070b1210f21b9c00719be38241b98fa91b013eb61e38053000e337c0398d430426360c1078d1f0afa08146bb802b1b0a3d643ca8e190fb2207c7d68dd10a223ebe2f585a09f5b0dfc7864fab844216527d4c3a71c2a0e7a241c4850906147e28f85250cad140e02982131b0615e42814fa780e6350a7d2c38b06c53e8e1e38e209f3f00b44198db91f3d3e8615d8f9f81d6387a6fac5791be93e76016806b008e05140a48db89f3703d407182ba9e0736e47814f998c4216d27cbc4791f0a1364247cde7091d386e2be8e1a9f2b0f6c3d7485186ee21441bc483380d620cc0364f93872e3e327c8c0f505253e3e0168e9a90670c544194f8d805a37ba7c5c41f073f13641cf4f898112043a7c3c10f0d660baa7c2c12b08f603f27c1c57f03fd3e061f9806a9dcb052477245858b0a0ef27bfc3130d620baa20bcf171c11001e0038417079201427bec1d304693dee26b84949ef30b5c0fb4f77815a19fc0574f7582820fc47714f7387e63bbc72b8ee281cf0fcc07345858b0a160e2c186569ee302b4057867f1c853d662bf81991eb13dbe2bf87dc9ed31f744084dcb869e0f141de477d87ae06b23b6c30f1055105e0038dcb0792048c6358e2d00a6347c1098d430332105c6bb80331d22008c1bf838d1ada10947028e0b06b9105e20b8c0f005a3a4420b8c0f0eda048c63580071c5a347c0118f688edb001c7168d1f0792014c0cc82131a86047c65284791b961f443e487991bce381c3b68d85024e1d461f98ee2882f0d240038e2d1a3e0f2402981990426350c0918c6b0046047c65280811b96044c5ba8b790056086c3ab874f0ea21f4c3c4877d0f2a3ab470381ff1b0236142bb83ef1ed2105c7028d6c882f0d3c1b28363077a147c292841708fe195a7b4c37f072e3aa46b64f6587da01b27aec3831e3d3c361eb8f0c9eaf0e5c022400b80160dc27a5c02d02f204fc09d8f499b72010a798cead19493c7e28d835e9da703c44294ea9884a0d72701c1e51c0538ae1098e249bd31a9c3774de38e361b226eec06b006a0aea6e5c007040a38aa4dcc5850b0610f6214842d0cad0e7e23b8496873703bc6f441ad8a360e0c1af853d0f921f541b840db8722011a059c44706f5018e217843c80bf19dc364404d878a14a4009c39706c9001e00383cb0026017c607804d1eba05046c28d8107aa35dc01c80e700c6085c027406396f22dd402f8c0f000e01347ae8d851dde04fc6c1839d0796004c1a58d6d024e04d465281411b020f546bb803900c631ac06d806d01ce350c10482191cae0e7c14680b5083e02cc40f88231c32389c0ff80051b9502ce6c180070796004c1a58d6d00be303c0268f5d1b0a05046c083d51aee00e40738d4304120e7c70d4063804a145c030c0611b85017e02f8d430436360c0098dc7000e0d2c6b6839f1c36207c4118e191c4e07fc00285171edd017e6c180131b8e001c1ee8d8100be04e465283df1b0a0d2c6b6839f07363d5c41f8d1f004e14740cc87810b4a018c40f88230e9e1e2c713807f010206b41b08c6b050a107c059483f841e013a02fc00707ba36041ef8d8500260d2c6b6839f1b06371c02883ad009e20fc6c386cb0d76017c3c08d1f041e350c301805d0c6227923c0c51d0332169477d81fe809b013400340f3804a26e2009c11f024631ac00383cb073e0e746c18013024e3d740bc876d1b0a1e043be84cf0f32389c0798d6d069e0f1c71282051bba303c0a0813b1b020f546bb803900da039c10c8d430c0607fc2d081970a2200841b48419883202326eec3d910a635da079c02501e5214e1c680330089004e0038013181e013642989d11012350a009c12318d6001c1ce8d83002635b4012804d0eda1df471380f28027001c1ee8d8107be3614089839f073a360c7128205009a1db43c08de7099e20140098ed31a3e085c7a585190b49013602e80068027360c00383d91aee083c6a18603040a0e7c2d085110716) (ReplayFast.packedGroup 6 0x3e0cc81aa800f08040198351001e044c0038cdf16ea2de40cb837f0f2e0ea41d6837706f2046c08b8c6b194a38d404480c90042043c28581db0622067c15d80eb1dad065e100803306a2003c089800719be1dd40de8d6d0f2e0eb41e48d83022e15f465280890042043c0cb82e11012350c10482031c32207c70d48098afa003c089883f1b8e347c10187e1804e1e4470947df804e146c7028e0b06bd1dd6007800719be046c63546b9868e145c3018f0e84031dd460786b918d608041bf800f0226001c66f87df01da045c6528089015a3dc4168804a8f2f3be400747759aee0d240078113000e337c5ba8b79005a014402783a907560f247718f051f72360c10c811b022e1dd46358ca5084602246a180211012065c2be87971f69080660786b918d61f7c68f800f0226001c66f80510696013c1d683c91ada08146c18027022e15f428e8ca506be02243e8810f0f320b8410047df801e044c0038cdf107e3e9a35cc00f000e046c66f420d9f0e0ef20decf63001d018633e81bc801f2dd45bc800f00c208340168051009e0ea41d583c91dc63c147dc84230d72010c28a82168d7303b4007451583e607ac0d780870575108e7cf825b017e387a210cf470f6108360308b751eda35dc3f0820d1b060f247d48e2d00a636146a1420d80c200b400787e1041a36046bb83d506920484652800719be04ac26c847916e62ddc2be87af0fce20143c1849701fa10842118003001203b479383d5069211e42be87af0fbe1f743f387c9100a1f64408878306be12641b884af01fe14542ce86b90d760bfc3fa878910ba171c36b47e1801e1f4c6b6420d81b62de45ba8061001e05441f88ee3029e3e7c6a18d770fc235b41068d83079238b40298d859a3e08144d4c199135128ce0768e1e9353009c754420d801e1f846bb834916f22dd4030815107e23b8c0a78f9f1a863c1410c81270242329423c858d1012083410287898afa1f9c3c1879b1e0d08362c68d6d16f22dd4030800f02a20fc4771814f1f3e350c782802d000e337c02983ab0f120aec075804303e60b5c68f83430a3a08344d4817114651f8600787d3878e018a3c4c02d03b2074c04f8e1e8af7382c0d5451f8412386a23ec3d71edd0b96419828d829e01aa0a3c47f08fa147a042c57d0412168403fc4cf0f610186007800719be303c3e987630ef6201c04280611b020e7c20f80ed015e01fc0448f3080c302143e987630f9601841e48d83078e35b41d683ab001e0b9465280891c6a043c188814701da2dd45bc80af015a107c1b08d1f051a3cdc7aa82ba86c3009c28e83608403080c10081991a8620fc68f40858fa61d944098763100e1dec0078c0f0f1201841e38d6d068e0f246c1800719be2dcc5bb8121194a11e407e80ff010a1f846c083dd09b20e7c25787dd0932108c17f86a50af215ec35d87f510ba1b5a3f0c3c71ada0d1c1e48d830fc235dc1ec80b28fa701841e38d6d068e0f246c183ad181e003c0038cdf1b0a329409080891c6a043c18887d31b0205641ee8477017e02bc20f8e039f7a0e7a3e9c061075a003c6c28ca50112048408782e1181e380c1e48d83078e35b40038cdf00e6013c6a18205107e0e0c68f80270fa536160078d851aee00cc1c88ea69b0b001c66f8c0f001e018417280731a86360426c83dd08f21e241e38d6d068e0f246c183af075200ac0328219044215f46c280110fba20144088499095e1aec3688ed51b0d0b960308c0f05ca0f6470142e580c23efc24f8e0300c211e41e38d6d068e0f246c1857d05ca37f63ec87de85cb018423c800f181e1e241e38d6d068e0f246c18b7316ee15f400887e70f921e0c07e80ff0006020c04282e5070637f27dfc061181e00ac701c7e11aed1e260038cdf0252380c6524061981e003c0308d6d0f1232947dbc12100a1380e090800719be049c0968e35090236023c4c00f000e337c0948fbf1b020f7403980531a8608141078fa91f6e347c6c1801101da009c0cc851d0f121f241af8e0306fe012a7dfc0db1aee001c66f812907b201cc0298d43041e3edc68f8011004e1f247ae4dfd86ba0d7c1b78371084613fc6fe41bd837a390a059c57d0fb90186031800f96ea02cc6b6800f06fe018442883831aed3ee677183151e0905461f881511dc501860598d6d18d6018421283c91b06303c0078347000e337c7dc8d8107ba0e7c23b8fbd900a3eee2be87ae9f730e0c06d8d7680c3303c0038cdf00c235dc7d38033001e0dfc63580b31ada00947d48e2100a6011c6c18d1f040a14740cc8e030f1a1f447a64fb79f5215f46c14fb58afa08240ff4fb38afa07fa40ec12500a101860598d6d0706003e5ba800f1aee20740308f6d872221461f6803310a120760078d7718d602cc6b6800719be1d5c3f08d8080c3303c0078d77016635b40038cdf00c23e9a06dc03306a20e4440e406198d610ec3e8878d0066009471080531a3e08140cc8e0301b5003e0598d6d18d6001c66f8061001e303c1b98d810eaf109421d8f1b073d003e1ec802b016635b4635800719be1d5c1d483ad075e0f246c1842508761f243e787610faa38541b8836f0a7210cc0078d851eda049c032821900e617846a1861b1b0e3e7635d84e309393db60038cdf073e360426484d109a61b847b6849c801f001c66f8757016635b463584250876)) (q (ReplayFast.packedGroup 6 0x3bc47b2c075000d1f765c68b89005a0dcc09a8d8d19ce41847718f051eca0dfc8348ef1000e13741e78477069635d41a380510792364477880070afa1f743d787eb0f9210047088fc9107e349a834d0611dc604d40168b89171a3c147b2837f19ce0dcc6c68113024231cc3ab9067872e35d2830c13519ce0dcc6c683cb07520f9c1f683f300a2001c6bf8d9320c20d2423b906700f2352a833c053040a38841098d271b2215fc2f78fc1103e1fa42d084010a2214741bf83651ae941960508020a0c711dc24c4f0b86a63c2a830c11f09c2339a1c4c3e10712102282fc8071d6a125c1d285a0a0bb18746f5505b869211dc1ea87aea0b312ec17450578726374282ac3d108f23f040088349024e27446bf411d890204722bdc57b06bd414e778800702ba41441bf834b1aea0e047de8d7ea0a3339c1a58d75068e3bc400383d300ee352c0288f07107e013c1d68d911a4e08142be81991c221f443e487990f5e080c23b847905c2363465681390219413e1f1840aa09b11dc7ca434d868e0d32825c3851e193ebe2bc8faea09318741ca83bf1bd5411e5c48b8d0bca305c6f083c3081241248238046a0930f0c2048b89171a179460b812d07ba3784102802900e6352c7838fe70c3a36446938d930af206647d5504784d241126f2cd4b02260f0c6bf900d023e31cc6568081200e363410d8de4a00f0f8c803504580e6352a821c21f1bc917960168f431eca3fc22efc3831e8e35fa0bfc17f1fa50ed62f283b50bbd3d561a8803b1ea93e46645812f19c102a633f80a91f2141061668fcea0370bfc80d503f8176035a81ec8450d2540ee0bc8042a07313dc20550258cc240923e2c2c90cb61a8c19187c50d7d40de3308286a06b0b3c819c6791c8540c638b8fd78cc23f5a817c1f1038140b6351885aa0570c5c37650298df2409e34f86d8a04b39ec7eb50238eb6382a810c7bb10b21b5a100c02304012dde32d8b76a03f1a9436c501d85a219f40dd8294a0371a9425286d8a0330c2c19e501785aa0a4a80ac2d50ce6390a809c21904e93bde33f80ab0f451e06105857f04421e0275cc2db0e4e3ae209ac135023e3bdc028801720230ea40354f65862a3d926f2c12f1d5a3794513500f826a1d42703c1991c0d020e04180b901f940361e18e30a0170ee42f3500989ee101a803c4f1080d40161e18fd08b9f0b4c14745c980f233ba1f4c0390fe2173c40a83a50b910dd61f48374a00700cc023500180563c327ffc02d101e05e40344ffd87720082171c2e308013fee076804a906b172c3cd88349ff30f841c7803306f13fde28285429feb033c26981929fe70ea402940ff88f204a407f4ff1805a377a7f7c02d03ea07b472b80689fdb11540254feb85a20a3a293c08701ba02c2290c5270a42195a2e7c3ed0fe21fa440a87e3095e12ac093843300e20df410c85390b9d368e1e883cf1b4520261e8843b1d7a20223d9c27b05fa1eca7f4c4f71e493f9e1e18e209fa313a47e84f4787320f8468f8f469fcb11e408b80fc904320842d04fe3805a3c147dc8f649f7f10cc7df4fe186ba3c6c24a4fdf8736064a7eec4f508193f6e6f98d6c9e8f0f0c7a34aa5875a101a14cc2c11549036605e883a81a3036414c80d09fb31a7c36a4fd785861a4a7eac3c706c51eb61f083e3087d13fe27f87ac9fa70b6419e4fd187c6101a0abc15705150dbe1ec836e9f9f197c3494fcd89760c643764bf99f9a2fd428b8bf89f9b146c28c8c1e9f971a0416680b90ea53f2630486051a953f1e0e782229f8b145c1c3835e8e9b1a543a64ca5994a035a7e1c68f0d1211b255ac0c500412aa60618020954f1d7431b4a2780560f640324a0980ee35122b8c5711411283e346868b0bb9283628b8519168115c65068a0f0ae2158c5104a0f941a289c2b58ada941b15b42b98567143d28265048a0d154e15a455a4a0d8aca15bc5544a09941a283c2b08a08880b0f9430c84049f8315e41e887ae8963049c21984b09f7f049c2644fbd80663a427d4c477079e1f721b8c02b06e13e9e06380bf00890bb635582ec9f0f011402381d31bfd3dbe1f3802d1e0a3ee41cc8f65808a011c0e98f9a86df00ac1b74f63871a21426e1c4791b853d261cc8dec9e8f0e3c203480d8f062032798c35d1e36125a793c0e506560cc47b88f37010e3d22787c57d0405203e4078f049e0f0f247d44eff87e63c1277cc02d01cd1d663ac828a9daf399c0df4ed58baa3aa60ef85449c37074c0fb4e1380423b2c0ec82ba9c1702e40b280d69bfb0c0c36b4dc7846204fc0374d8588ee1ec26c1c1890679360601c8f649aef1a7c36b4d6d8cca0b1c7524d438d7633ba68fc03306ee11340224cdf8e3a0c5c2eb8238994b39d43494c6b85f20c8a607c5d30dd92de61df8364956302e4552c09501a50bb608282ec94172a945078a0b0a9e2822552cab10ad215745524ab19562154c5544b778e160b243498b759cf60c8a5b9c4771dfd065e1a4819690531354200481186321bba404c4df0bf21002245c4010916167a354c11f0d511fce3d7881f0b45140e2818e348f2f05040c946a98272063a2dcce150929047608e81391c69160e2dc85b30d52160a3c7c3f1028201aa3bac33704ed1d9e3b387f285c71ebc3f44201810211e417141bd841606ae300857d0a321684007878f1051065e78685791bf9) (ReplayFast.packedGroup 6 0x3b8c3a8862b07e2149c70e80791aba35a42fa853d155e277c02081611369149e3158a3300f235a46b28c630bea13740128d9306bd00260168009166e335c67c860f1b220f346648d191a1218ac29e85271a0a3c7c0f58e1d03e63b945578c8d00822b74061907b06160c54545824914a92b760d88add105a419a78fca330876312a293ccf91a1214f43158d9119922cdc01683f102a205b47828fe3008628cc2338c4b0a4e08d268cccf91b2233241e68b37005a0d5c1f98eef1f7241fc7cd81f302da41ec7728d05018632340d88add0fd620a256ec47b100e10ec62580ad0162044c20f84d5092d002600480791ab905b61f88151006a41ea0a7c0271e3d00260a780791b2234646b4853d0bea2d943158add1aca137483c87eb0fd21dec3ea8c17000200241af8d9303e607ac70e8ee5155e32740208f8502da26d26c9c02d1e32010c2318467143215a45654add96ca00b41ab83f102a200d47828fe320f6010c519907f08ce318c293c1df15ba0094511856906bd053e016835707e63bbc7dc807916ca364468c907f20f6030c0a781451aca327421d8c630362149c20f835d0006364a0d8c1b1036e0084840c3ab00a541fe0218f9b20fb09f414086410ca614b40e1507b83e607ac15d4f6b817e0aea786c7d51e193bee2be820b1ed5001628b857d04123bec0028ce69f6b15e46734efb8a3e3bec7da5079879e13742005075861e08d2833c57f20cd41562628746851b0d441468f6c9b530fb482a4b5b9b521a34347837f005a0dec5ad8383174d2d6e347868d06fe00b41bd8381166201e45ad4da99b5241d40168ecb06a241de1c18ba4a0eb0e048398b5900f22cba839c02d06a23b2a838c80b099e164a045c08b022141be08d8425073d41b64e881151b01419e10e85ca9b53419c1e583ed07e20e1c1a383831ab236ac6d486030a2e41ae23b8084a0d30c2c19c506786fe3f8a146c02d1d9500d601a828ca0c30fe469b50558d1a1a3c01c837ca0a70e440789046a0a308a409f8068a08f2aa4025477988761de46e14bbd89aa137c5de504581ca387a06fc3d1079a33ea066c4bb098a11b2043c08701be033281bcd0d09b6341a665cccb0a363e7e0cc857a81d72aa46c08229044a27441f68351005a371c70f8ecb01d63e7c745868d06f92aa60fa8d81045208944e883ed06a23be40168ecb1d160df4346853115513e0e0cc8f82a0530f442fa8400a03f11ec3d74f9588ee15fc7ca4f979f1e03d41724f5d81da387c0fa82e587e200b41724f4f80d60514419414b87e2052c0354f4d83e6010a79fc3f1028201ba79dc01f037d3af631d864b0a65377672b8ddc9d171a3c06482ba9bf70f6c79f4aa9805a2aa46dc4de58cea14ca6e4c0ed1f1d371e06e8e1e8af7009c2bd475985821d620d6c0270359104e10484128f8b1c2c3e24ab185822ac268fc3911a3d36161e78d848efb009c3be4d93822e3e5a2c8c3a50b2106461d2819081ff045c07f4d83859e360a6c8c0271eb936360128f4c87130efc1c4417f861605fa6c3c2c3206d35fe17c902886e30f641b84d7585fe407a6a5c3f31b8d349e09c8f4e99cf37ec1af4cad8cf23b0a639c66f0d35080e2bf8202982f0e0c7864b8d9d7a0d7a5c5c38f08112e26184823a891b12342cf44ad88ee12b25c3c67d0a591f7674585dc8eaf14146e445df871a0d9228ac3d10bea3d7475e840087f3046c3ab40e187f20114070804687f300c4017839b1b72012a0d5cf431fe2045618a823481cf00b4748409b8a7a1d52041c1ab20ce06ac04183991b0d020e5c48c730fba32b4041807500f2045460b8d4b005a3c1c0738d911b26177c2be90550f91020e5c48c73004a1f74656808103560dfc5c38b8b19ce14543eb84790876109408c87c90f9e379c3b58e151b863cec04d8099092e0bf4160808307f2135406b8d8d0ede0e447ba8e551afe305c29f8370971306ac1bf83990722001c6bf83cd1712339c28a8e310246414c3f583c9182e3644016878f0c0220a46c64b8983560e446bf8399000e0e5c6ba80ed00ea01e460b8d4b005a387c78380e71f1e07b46c88d930c4e15241a185170c0214f456b45df83560e5c1c88d751afe00947e28f5d1b2238b469345158f9606ac1bf8b8d1712339c2ef8d75087631cc0728e3102460ea41d583c920a6013c6c88c171c2200b470f8fb90a2a349a2efc39703550dde1f083768357177c5c48b8d0356361c77885e5182e3d1c6f080f109ee012c20682691bc9177e3ee8cad0356361c1e18fd11b1a11ec5c48b8d0bca305c7a38d7f00560f642ef8ce700e6411c6a583e51e0e364c0cb8d9083571f745c68b89208a305c0168f19008a079407880ed19ce3d946398fe300f235d41d48d4b004a014c7108f07040a349c0d58d90a08b177c03a807719ce41446a580f102463c1c0258c731b2207940f88d27004606f27b2c3c700c62de6092834a8bbf177c00387dd070a0e1c6bf8d75078e018c429834b01e204922efc7dd07863bc42ef8d751faa018c2168429024a03c427b804b008a101c34d802f0f5a11c23eec7dd182e418408f8ce71eca0e643ee8c1720c2047c7a38d7f00560f646f08205078641146c88ce71fa2363423b904707ca364c2bc85eb032e416c2ef881f1aea16842888b78a08b1f7460b9061023e339c7839044a0c31f7460b905319ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3fb60728fed1e69426e18685e2a123089c84850998732102284bc27d050206fa84ac6251fb93fee1cc8ffaa0070e3c801509387323f42848c22b0575423e1f285e2a0ef13a4206503989ea102a6adc27d1ab53cfe1c390769a2718e4321868b1a251e5e24383bc8f2315e428b85eb19cd1e3e3c88f828663187481c41419e7e08a427681411e9a1e3c01b83f1073637741988796a11b136c20047bd9cb21ef2845c5170b4d42261ee87ae976f1aec5db508786fe398a842c01900890dee019837aa10713dc78a4f679ece10ea04ec0cf013941fe74b8e9a9f131aec2cf4f718afa3e242f48ce69e4303940ca833104ce3c847b8506787660eb42044f899df63e240074bb78bda2eda831c1f11cc5404e344868b0e95403e765839a9fbf04f47ef4fb58c4a3ed27f5c57d06993f962bc85ef0b413ed627d840c9f6320ac7bf87489f3f08ac37183b49f1307948094f8587620eac2054f2b8d763caa77ec4d920c5385e01680ef1ee536b62bc85eb1c2d36461ea901e833b0d540ce80209acf0e0c6d64d5b859e0aea65ac1e50af7146c2bd434d8c020d3264ec03907da0de464dcd8103be41b2647c123015902d601680688007001c0018adf016920360f5880d1b8530ee76885a695bf0dfc07349df8bde277a40dc4d506bf10ec78d81eb88f2109408c849682c313e477e40b5800605840f580b5005a3dd4078813501ce010c1c881e506be18041a38cb51ab618041a38c9b1ace295428b853d0aeb206c2ba41eb816a0d1c6b48f751aca039c26a8477072240a40f58d5c816b02d47ba80e707220d7c56f8bb989aa11dc5b087eb16c718042004b61868e02ca56fc751024e403c7ba8b6316c2326c3bc8ade816b2d9c5b2802d01e21d448078f7301ce010c0938c9d05ae0b443bc80b518c505860b08bb918763dd409a80e707221f1c3048c8e98770d1c7ba80e70c1e0e446d78db310523e543f44bb998762ee20b0cd9102c13d36347868b0995364661d81351eea18241e68c8f868e32d46474cb78002065a647cd9108f2323c65b4d91868e352e28b8084996b11dc5e2cd1910512b7e3a8813b005a352c078804303ca039c7ba907b1ee60b5c16880b518aa009c0de4ac9843a10862bf81991c5105862108bb90c560dac01680f100862ee470e860f02c21a2c5e0853d09aa2b2456f84f90da62f120b0c02d0c1e0dac70e81611d962efc29e898e83d711f43f541618c1e04d4016834710521fac3e5843b1b22058407781eb1cae3b8c1d48e3118dd2ee601681350ea2049c65a80f1008607947a68b81177132d65908ecd0ef238c45884bb98ea204ec0938d4b005a03c402180e7026a3dcc83d82d105ae325405a877918ad02d609180b488430f345dc860f068e3dd46de81350a7a32d423c821d0afe10825dcceef1a960d5c0168f7501e21d445dd8bb9008604ec58b81e51a763d3628d82071f3d20a61e7882884731c8411c4a199432094c53d40ef81de3d3205ac19508aa02d278fc309067538fe34484709b270c343764d3d8242013a68cc0b30fd532362be82090b452ede2bc85a296b712341ad4aaf82423e22001cb5b00062abc5d98c8d176e323c5af4c8d96be30ec5d94aaf80062d6c5a98d190c122abc03c8c8d1675346603c8b389a271b343a240038006001a665cf9b0085323e10e80048fc31f8477d4c3b9dfe08640024b17a0f641fa002c60300092b761fc8db68293081c004c1990fbd000e5ad828d0012000c0a48ccc94ab11e47e049b5824e1de23bdc2b11f6105263048149136a3c141d4877a949f14742bd41499876182452a862b162e03b407180f5005a203c7828add0762145c7658069149e05240924a4f85760ce471f8ff7149d30ee0018609005a010c61d8aaf136a079478283a900a608146658c8d843a001261dc02d00861824557862b15ba2c5e10c860900092b760f581f3005a3c1403483a90762014c76581af0372030c15d830b0a2e293e527824915092abe3048a55936a3bfa4efc51d1f691dee10b805282db09f414081c2800701e40b6835f00061804076835f0f9a1fac3e583471f8a0094630857d1f510d7e1e683cf1ab5000e300807902da000c3e687eb0fd21f2c7088d171a2606c62be905a80071f343f58eb50ef61f2c28b835f06b6000c012841f13be06c41d48053040a15f470b49df850609f40588b088f9b138420041b19dc6049c7dc802d008607cc0f58ee520f6030c0d880b11fca30ea0b6c3f11e0a05b407a86010f9a074c52a81f68f9b05b478c846708c603b41f88ee3024e3c140a883730f9a2c5c3bc8b088f9b3e6c11781df0c5613845648a190aba2b2a0b6c3f11e0a086401680430c02277c1e68b5902da344c10587cc93bf0fc4782802d0086074c771812706e60d5c52a834303ee0b5c28b89ad08021fac3bd87cb1c223f144ef8c8e935b05dc0b989ac94ab2d440b649df80063f924dac2190009149e0db8fea80130a345ad800882c334f464a847908f9002600487d11c4e1e3440a87ed02c2335c67c860f079a100429384d51a09149e67c8b37005a0fc40a88f050a4e010c0f2816d1992009c28d8207001d149e59b8f9b045e3424253c53d20cd058603c8d46801300b41a380091dc61d4403483cb07e218ac10c816119ae33e46848d050c1e14f478f8e1d03a6277c11a857f062e10842538ade82c3) (ReplayFast.packedGroup 6 0x14f41b58f07068600d40168ef90bd61464112880f00da01a41d483b107e2014c3aa8f1919b61d5402184630a620abc1858549150605dc56247559c3a09a456b453181c6118c0aa8103004214c456b8ac504d605dc5414225805a3be411282290a923e6c56b8263008514561cb85148bcb15fc41a8f828aeb0e542f245159f3601120cec8d9034e237a0cbc39b044a3ffa04dc20b1a5500d60ce8dc9033a3be40cb8515006a3494013819d032e145401a8f071df2026c0f28d8f0a2e38443e8878d001f082c0074515833a00b428a4197a08a048c407825b009d00d60ce80eb1e0e0d5c0168ef90f1e0d0c3f080350aea065c3468b49168a3fc46f085170bd614f412f8ad68aeb3b645a18ecb0a2e277a0cbc0350f1e1f840ce80eb013607940fa82e508460d1c28b8d331a6e17ac29e8f950ae9026e519819c806b1e3c3f0819d01d600b41e885ef146607940fa809b07e200d40a5875500022cfc4198b15168a11e40cb409b8bde0f442bc83470a2e026c27084010fd63ad43e58b5b0165026e6618cc7013611dc65b44239fe23d0c1f38de10452108a3f0c0271bc91e3e0ce8f070fc23fc46f082250452096c3c78b4f169a2ce23c7c20504321e3a3f0c19d1e0e0d1c51981f50fc22d3c5a68cc91a720b9427090af1a751f860ce80eb1df20d5c5198e1d03ea3c1c1a18347005a2aa43f08bb305ca053c4d68db68fc300b4783819d01d60d5c1a18ef914663874554802703ca393c3f090ad17552aa65d48ecb0a36277e29e89848fc307d40ce80eb1e0e0d1c17287e11b5e26b40a747e1804e42b228ac37f1d4d067628a8f8f107e38841d4819d02f23b8a28ac51513be1f8477c8d2493bf0dfc7c68f19155236ac40dc387070634ca3f0c02d0fc2206c41f8e211f1e05e4808481b8a2a313c78385150fc23dd409a89df103600948298007005a39bc58385790bde1d541d48053040a0d32583c1ed03ea00b482882ad05723fbc6ee825b1fe526b67ca87c8903734e462b8d3b103632523f0cadd0a2a3c1c3f0819d1a7233146298025135a324c3c8820500a60ea44da8ee2935b0dcc83047e18a2a0d1c01687e10af217bc0ce89ad18822c1458389b30f9a31524d9d0791f521faa0cec02d1c423e347c783a9075a3b345dd8e2107523c141128f8f1dc602fc7dc802d1d9a083c0f8883f1e0e0d5c0aa8103033a03d458b8639052614b40e349ad804a17bc1e8802d135a0fc401a8f050432036c3aa8f190086118c2288fc50f221f44102881500a63cb41d686d1098d1d56782802d03ca07d412d80531d9a145c41987550a7a2d124d6cf0706ae0d0c01285ef005a2c44021904703ca026c4d980530752145c7828fc504c2389c4d690a68137145c04d8cc2962300941a3802d01ea038c4d9805307523b347e288330f923e545a549b3804a26ca3f0c5151e0e1f8462b8b1316222c8e7108f8f07523c147dc82251f351f8628a8f07005a1f8441f8e211f1a3e3c1d483ad1d9a3b8c7828fb9044a2c8c5ddcf9708c63b72591c0bf022600941ab8c7d162e0fe45dd47e19e0e00b46648b4f169a0fe469d87cd87e200d40a88f028a2b3c1c0168ef9004e1f347ba813513be2b7c28a8b230a3a38443e8878d0f321f8410582191ee2203c0bd8068964736ec6438dbd103632ea4efc02d1bc23bc47f88f4304b640ea28ac5150416277c0034515800e00b43e690511646089428a83511b522aa480780428a2b089401690511eea009c7838e6f03ea098c130825b00a60ea47668ddd0d122eac6898bbd0a292c8e3e68135005a41440138f07101e01b4034811302f60ec4737813b1d9607d40f68fef178202645914bc196262c4415d47cd805a3be43e68bc106fe011c55483871b56359a5e0c7cd1e0e3be45e08ef11fe2086409283730fc2342464383f91b792f060038c831b8e2f02781cf0305c9371e64180270752014c1028fea99071f34783802d1df234246dd8c87029e1f3c70a84e120de07ac6de814b19751f3601687cd06fe011c6418dab9bc2096c7f84c838f9a0e1c0034c81870e0e0c6d547cd8f9a2b766f08ff104b60e6478c47cd8f9a2b745e0cf0504321f8256ec0270752014c4d9c2050f211f36783802d1df22b741128229190215243e681a106ae0d0c6808dab1b8e14f428d8043136609840b88a828f9b2b7411282290342009c5e083d10bea053c71387ed0f99320601683511b52411c7658f9a97833c1c0168ef91fea010c82381e51c9d2b76783802d101e01b46c0811307e22f046408add1a012f060138bc1004e31f41fc90ad1b5d31f668284d5084a11dc7984bc1990631f45e08c4a9bcb082c3c849df804e277a2d9c35507560ee42da8de50b6542c628d809aa15f3e543f49028a15b138428a50ab88b2012a854c7eb0f96053a853c7ed2051411e1c890469783137428a4bbf977e2f0415d4fa18c1642327adc0f109f23d6a6e3cbb117663e6a59ccdc71f412cde59b8b390575019e1d980670221393e664851b1a12393c67c478f8f1e053a7facb39166e3e6a727c5f5013507be3218e4e813b07c477581c71d360a1404e41e983de07a415d409988761f3c70a876b084a1de404081eb024e3fd404c438f8fb21e521bbc033071e0dda852ce1303ba0aea851c69b08e54286353909f8cda1b2283fc77701a53c9e072907f1e4d42761ec83dd1af1)) (q (ReplayFast.packedGroup 6 0x351402e800700ee01e46088523844a338203fc123107d017602e8d6f0a462df45bd8575182201cc67084f700ba35bc1e183950a462df45bd8575182201cc67088b7006635e41a4909d0fc2329c23c8de1040a415c2888e7f0b4a0f946c48d8b0af201fc6fa48b7872a3a4202ecb7d16f601747b78c1083fb2c447f8405d868e0f0c291807319c23bc480687e1022631b4653802508f2020445b843b0ef21f2402c805d1bce1d3c3d7810183fa040245bc52300e63384078837f008a00cc1c18d788f1b0f9476045a5881a16ac6e845a3863a020a291c1171a891276291843c822f1e3408b8fe71a41045e24e8d6f0726425408b449d822e189424e837f1fb9127601a8c11004e1474105857d033238445278ce70f9207943ea90031af215641b8412987ca102a08bc117006a304208bc20b0afa020c35d85a519c2138c08b8ca7078604a47db8c6d0236127440584cf0bfe168a094c41f07863edc6368425169a35ba08bc05701061aec67084e30b1a1b2c07b811708f204a40a98499116e275c40287af0796347c84e45a5a01a3f9c6368d21006a30442d28d6f069638ac089811f1b12329c23c8b4901061aec5a5849b083e2d361c98fd49697202c40287991bce3bec02d8dc2969316946b783951f6916962d2878d9e0e36222d2d00d18da109401a8c111fce3484011836186c21f44267878d0f3214742be820b001e3bec2d28f5903ca08645a48f531b1517661df85d896931aec0414099804a02625a2cb451b4e18346a94b458c0617fc6ab47dba0021f6c2e545eb875a0ea45138fbf06dd172e2f5853d0af20f5c2e54b398bae0c5c3744b25802e011a591c309062a064a573cae515c22a565728ae695232a545708ae515212a5637d87030dea2a5258ec31504752b9e3878ae695cb1c5437f8ae495231bec3798a9095cb1c2c5724b17862a3a2a58ac6f30dfa29fa589c26105ae3c7a588c0f10732012c27b840d04c6074c58880e704652c4618483151fd12c361318e1a96130f243f0442f872610bc78e45d98726402226ec5d903be1372583c43f08d9141e1b283630cf6141c2974add87de179c2f086e10c612b26282843c958b38ec71b83689553076c2858546946f081c56445298582025414544198a52415a051c0c30206028c20c49df8c0a020a25cc06d062a01aa259c4b909660ef23efc3870fbd106e1e1904e818b106c062808c935300e41f6837891b3236403b8b7f1e0e2d4246cc00911b226cc5b589df079238b41dd8f0700a2014c089811f040a26a458c802500122bcc5b78f75084a11e41c08b7b09aa3cc24d4c3bb16122c144d48b0c93bf23645b583f7101e2bfa4d9c123106926b61e38e3091b32dfc715854515e601dc5a8483584fa0a0c7064139890209fc1418138906709f41418c8e905f0f247184821850209f410a81be901f00d400147ef878e1f8608f8050827304e4088409b843a026a3e6c1e71685026e10d8b0080131f3411f83f701360eec03c807716562cbc5768381005a000c7668e2d00a62c9410280088fb316bc29a409b8f9a01e404d87cd005a01dc57647cd8f9a2bcc03a8b268f9b00d45a84791885e3f523c7c20f0a911d56108854983e2425a1ddc28105060d441dd4545805a026a298ce5b106d1376284854480031e446d680011e1a207a0a5cfa90fd620a2033c3e71bf100d677c803500ce3e340a584dd072e2e820a5c0671f1e03c40338f930295002e2bc83d70b9620b441787930fb2002c7d9414b89ba00d40a58f071739052e26e80350afe36a45c883d706922cb40338f8d06fe00b456e8b950bde138420087eb0fd23ea452a8b9902962c7226ec53100ce07c426e8b2300cd14c67c9806689bb425c108907c844b0e5c0734067844a019c32286391e0e108e1e3852f00250896033803516d9063629e85e4810f0e140754067806a00b477c8067010e026c5cf4087805a021c2a4818c832f1fbc200418d810e065c016818c81d7082c07541978a62021a0c6d05105c903ae2be85190c02208420040879df200d46b9806780ce00b4043809b869e3b2a043c03516d5019e01a802d032e03ac7ae80871e0e108c0338d6b069638940728113040a0dfc0038d791af633742f790790fd6201c75a8fe50a223e2c1b34067832e108c78380871eba03ac01a802d1df23a9c1cb8a3306fe019c04d8225196233b46d084e10319089601a81971e0e00b475383971df203ac2118a330136019c1bf80870eaa33bc65984dd0afe08923aac3d7069215e42f78ca10453407c3f48828813738741a18d2b1b3a146404d85eb0a7a08a20c6c3d7069217bc2008a550fd103961a58045014e3f52043c02d20a203947799045031a36e47f78f4b04c2021c22481928a930e5c75342258692089481442298eaa28da112cd910fd1019e0f681f5005a02247728f4f00d20ec403382290042067c32582ea832f00b411290510a92065c0214549805a41445838db885cb0e5c07042259ede0894783803505ca14c469742e5844a00d401685790bd614c47b68d2b198234a41c2834913661f3469642259ede3c1c01a82250a623db46ca8d990afe17d428c8531006a00b46ca8c7519d2082c01185a1037a133c0f287f11e32010c1bf80f520f20b946cb4225844a14c6712834b005a0e5c78c812503ea07b412d8ee500d1089678380351ae2) (ReplayFast.packedGroup 6 0x162c38d87330e622a2451d89c9150a29e42e1816917d9162e56d8a8715b2099c277c55914410ca603d8f070d96189424283c31bc23edc7f3900d1c761da43e086cd158a18fc31e84870b161e042a18849065213bc5fc807d04ce2a142aa8a8289df0f9c7748dde86531a44312825d065213ba424ce3b1346015c0a98e3b10911e061a887809347096c03e484980fa099c40885550ac22a0a408c9cd00b628fa3e0c7691fce3c1c71d86cb0c4a37841e1864b0f821ce4133840b07c2150c03ec07d1022287c2a78a22902315a42ae8ad68f831a9c783869113891da678383c30d9618941f2903880fb15bc2aa8561143901ee03d869106363c1c365862500fa1b3435384ee80fb1f0403d82c90d220c6c78386cb0c4a1bc411f83c307ee196431d8a390836102c206874b07ca0ca4408827500821a4c424876900fa05dc0b889a294733c1c27a86ca93ff1a9436b47c180f60b2478386cb0de208fc1fb82f702ce0c9c3e0876900f914c62988cc90a3633ba03dcf070d9618941e18fb71bc24034047807b0d9a27fc3988f1493ff1a9c18d8f07138b1b2c31284ef89ea1d2a1b3cf9117c10a2e1f3815280f738f4365863f0cb218ec33a866d0cf20d9c52e8a6d00f605dc27a8a6880f70af418d86cb0c4a1bc411f83f714c2209c53784ef05f20c9c3df87c10f4a1da4145807b034e015c4ff815304b6271402d8a3894c30f0c38f841b081629a41f283e70dde0ca440882b1147227143d6805b14c229921b3c3670d9529862518be88f030f841de45318a2e146466043678cea19dc1b386790cda196431286f11fce08fc1e180150a6213d42058a6107ca0f9c0bb8be1197e336c3c08ce48a630af4298450b83b6142c0cf448589de106a106ce3905d60224242820c8b0b0d3c0a38584975716041f78dca97330f147d24b8187263f425bfc7511dfe00b477783150a292df61f98fe296f70e648024b5b8786401a5a7c02b04012d2e025804700623e6a5a4c67b086219447194b3385a240ca58bc1d3162d0ca618b8de8864b06dc80a429786520a5c1924ae58e462ce2570ca4f15c22b945494b158c1217bc6a4437b80660e344298047088e1d5c1bd4b11a0523522548c38d00660122109c4f90425293e3688a9094131bfc58a4001870600022d9c34f0b6521460bd90688f8b0bcc3e2447d869211f2418d07310a115d61038e068a530f0c82e45038112140a24dc66b0a5110862a28f62880b002459943e991b22ec2070c3db07d100565bf8b81002a001c7b780e086631ab41de40e1802a001c1cc80e085cb0f9419841ad949640ac56740e1802a001c1e180e081fb13d420240e1982603f46bd81ad18de10846a380e1002a001c028811305ca017427b87e1080e32a41f280812086363a210c2e500ba11dc00a80071bc208141ec834920ba3f9c6c78d23044210820d6c015000e304c07e8d7b00560f640318e311ae2338c0398d4720ba3f9c6c781ad1a45113608f8ef085cb00547e8800681fb00547a3800681c301cc671401581c235c42268c1300ea338c00a8ed31af500560708d71078e113460980771a8e3884691819900ea338c7188c6f00461fbc654808108f20d2c0898b8116fe0d2401580150efe03f4756812700ba03c417284ed0656064a226c0e11ae200d46a38079044a338a080c44d09a10386070805d0aea338c27680f102021aa465441018aea338c24d8c6f010200941fb880f182628246bd802b070e0f4c1a388310f9211e408c8f671bce04043a74a0981c2036c02e457587ee203c03a8c1281c303843f587cb07ee203c609857510630e1c24d843b18dd03861c383f7101e304c1e9834717022dfc03a8ce3093631bc01280771a8e109426a8477105210ec79885e90f92044c3ea87af107e013c6918205033215fc6c7857b03ca156479c837101c20e446bd457580ea338a24dc49b0aea351a24dc3f7101e126a2bac123107e348c0278199040a0e1c7908cb51fd9148e251805c893701dc609441384360f7409784130f121d8c006806484270cd441841ff89de01720decc97006a2f6202ecb7b037a084c60880351a8a126c6c483c91c5a014c6908205033208742bf81ff0f2a1e2c02e8d791ec638146b7405d8426304401a8d45037a126c6c483c900a608741028e2d1a42017400383d10bfa063224dc213182200d46a2805d000e16344078d6f00f2148a109c05d000e282424d8205037a0174003820f042634846c48f591c32207c28c8fe48937017400381bd07a201d47128053009e33846b783c90226047c09183471b12329c6368a55084a15e423c8f67100a0fec24b43619c5a203a0dec1bd1b1601740038e2d1b1215f41b08d451f4600d40f8883f1ade30441a383d300ea338408f8123194e31b48438f6686c301740038b7d16f601dc03c8c111c2e33820decd8b00ba001c69085751b12126c6b78027101e304403b80751a8a33841b0802700ba001c20f842518da048c79a81e50379126e02e80071a4215d46c48a4f0696304408983d300ee01d46a28ce10fde329c23c8b1109361d2620f8f08893701740038b7d16f6125c24d84d309be1adc04182e5066e186c3718748962315f440588050f32004402d8efa949f00d44ebc2171c4922de82f87ea8fbf06643a745758aea35bc02e80071e0e35141e48053040a06643ef45759e0e))) (q (q (ReplayFast.packedGroup 6 0x295440f8fe4864b016469f839701ca3334078804b1ba23d5c0188e25037203fc0178f090852047403d832508e210fc2618e2303ed0c9627b84ed07e903fe16f81f680f70394666838f00b30394666805917fa3dd402e80e7023a0e646a08007079a03fa02cc0e5199a0d1c02c83c31de24034226811318b6325c0408479023a0e648498d41213a01ec02e80151d5a1dfc2c883a680b3001c1e9805900ba03fe26a80ff064a2ee400a435f88ee1354212843b0f921f3c713905b1c2a1fb424a858f10510c960728ccd16120f2464b8e3106be316a08ec0f100663cf207fc0e5199a0dfc1c08fbd1a81016600380590702106202cc34701ca333407f8b09079238b464b8e311a1e316c013843b0ef202043e480590fbd03fe0728ccd000e0f4c07f87eb0fae005408e8c5b064a134c26f808301b63504015836f0866305c6a48d270dc2325c4da84ca864b10ec3e78e1501ca33340f58401192e2c546938fc8823b03946668e31075e001c1e980ff0fae1d8c06d8d4106e214e427685eb0432088456e8d4881ff039466687cb0876316c718811d0792325c00a847916c103960728007073203fc02e80e5000e3f4407283c3000d03fe0728007078603fa03dc07b090d03fe0ae80e5000e3bc407f8d3f085e04947ea841f069e044c2108bfd1e8e350409684d908ee0f7424b88050ec21f8c82d8a27095e15dc2e28d4907ca03f46f68407077a020c19f80150d96116408386bb071103fe07280071e8e350407f8c5b03f70e0c1fc40ff81ca001c2108f471a822ff409683250eca289c1a483dd08ee0e9c77881131bc2136424f8fb71ff63a9c0768c97002e00bc256841f092e20146f381fb01fd12b605882d1036e4054721846f0c7e10fa192c0e5000e3bc40898de108422ff409684d907ba3854409906f073e12b462d841f08663fec75380ed08de005c19280b0884303940038b5316a23dba118c5d70469065e2c483bc81cb08c469f839702ba01d45fe82311a7e14c42108d41079a0d2c089802d09c22d4c5a88f1916fa3f546e880e5008a352420f8757024a0dcc02e8459073e2a844028e1520b616f40cb453188420e146a0423180ea2ff4118837f070220c46a0423187ee01d45fe83611a1e000c1e480530332081401684e116a62d440a7857b1c4e07943f6804316223bbc77f82311f35143635d8b72890f37b46a4441981b635021c7c2251a7d01ee1ec802b1c5a378403d8d0f040a34fc60b838f1eb101ee20c8d0f072a415c1e28de1040a16942d5840903320f8c03d805d025a13dc66644858056412c3eb87931c5a389468782051eb1064630f801480ab08140c8811300a9102e3d882e30f5e133c3e4859f09220d6a1f0c1b7166507460e8802086cf1ab4373428b868e3e52116c1d30475050e1f98e0e8233046404c413d81e2398c0fa81ed045a050c09e8e8b1c7e36e2116c0f11e9a064c74b8044822f0e647ee407b8afe3eaa037c07b078637841028fb71e0e3f9c8068015045a32fc645857d033211e435d80830c4a121408b806f05160f2c1f283e707c233945f08cdd08fa00ac110876300c90a2e35d9039010501be093836707ce01bc4e8821919ba0d241ea8e28845b3c1c00a807b078637841028fb7045a10bc35d80830c4a328424384f51946102c00083e5195508b61168f07002a01ec1e18fb71fce403421783430d76020c3128485022e04ac26c84f50516274a24cc3990a51121e1f086bb010618945c5441b84421f6a116cf07002a3f9c28b8519085e346a03dc07b045a3c1c7f3842f1ae2146468d407b80f608b41e18051022637841028fb71e0e10bc00a8ca10afa11e46ec8efd09323cac02e84d30106189420d41298ca2192c243407b9e0e3f9c03d842f068501ee03d900d025108b68068fe71e0e08b42988357068601ec094cde10a1a276c0948a5300b62f841f3806e8b17016c5f0453186ae14c2286c3c31f6e3784806850d051609a47fd450d87863edc80684e9006a054a145c3c30816106c145422d8a1a01ec1e18fb71bc240347fd8267006a0e64076909302a608b453a450d80f60f0c7db8de1201a0dfc7e8803502a63fec07682670711142652d805b13c90e2611689ae8653007c0cf86510c9614343cb422d82ce05c44d2412984b63fea03dc3c31f6e37847838fe7201a1b2c312848500f60ca4094805702a63c4c36586251c7608b41c4850908160f941f085430b16099c3998dcd15b1162e4e5805b1479142639c87310a110e2629c86cb1e2638ec11686250712099c39988390b150e2671d805702a61b2c31288110a9a0e22284ca4100b6273a1c4ca3b00b62722116c62504ba096c1c4822d0ed22a142a98a0487130f942058731151e281c2b28a86845b3aa41c48a8a82533c1c789832900f61b2c31283c31bc23f9c094825d04b638ec2848781045a3aa41c4ca030aca2a0a116c62507ca08b4113840b0712151c3988a8c8f031b2c3128e3b0a121da62ac854d1401142678986cb151e2a14502873108160f947548553151504a6194807b1e0e3c4c365862507863f9c71d80350ed20e2428481290a85142631287390e3e09d474e8e1d0a12423a3b4c3c31e0e1b2c31280350ed20f941da871f08150e261f0838908162fe439c8731150d1da67f38f071c761b2c31284851bc20f0c7db900d02a61da42178bf88ed3) (ReplayFast.packedGroup 6 0x16460d08216889b00fc315803f176a113401f8ed90b1a1bc415582a904fe09f410e823513d627b44f489f70b5a16ac4fd89f50cc61a8c2a8854f0d7e27c44fc88550e7a119c22d87a513de269c6b689f2889b00fc316858d0131096601f85e905560aa410e8575046a27a44fe8e190b5a1e7c4fd86f904b10a062c688d9050209f40f281e7168e1dc40df422983e201ea01fc03f0b1a185404cc8d9000d00fe2c8803f07d20f9430c80990bb23cca04ccbc3053e19043fd83bb17520fa411f86530556151c1548649055a0a0c2968b9b0706026459b834100e60c7457f8ff1005a384c49c893f0a9e24ea04cc3e91de2044c15582a9053e0ab4806844d17822c8419d8098807f16442f4803f07ca0f0c1148399080e13dc2e245d987323784329864120ae3c2429781b921551716593807315e5151657b8073165508a630c87510c82194c2a2852d1de20a7c11f88510c920ab41548283005a3fc470982190ff60aac1dd85470c9e1b140fe85c5165608a45d145c58a2e00144c285858ab62622114c6bb063a250201fc3bb0bb2161403b803f101e151409a8f75171e2c6c5cb857d06920f341c28228807f0eec32986410caa2be41e683850b8a14b44d98af715d210c428b842512ba2a6c765803f20fa28540f38aee8b8b0eec57c83490fde173c2f88aea8b0b0eec5d283490b8a161457d83d90bd61fbc2e78b1f0be31444042c479010917ae5c98f3f00091766004840500e62bec2e2c80f0a8a2e4a2c8c59100b2187432086530f1e14bc1f4878f077617a42ec87d30afa17144d985171e7e00246738027168d17662be83bb0b9e171428b8f3f0b7a339c0138b048b9f0e5c6e845c597262d045d18b8f079a0e1426f80ea8b7b145c07945b786920f645a745918c362d422c7c3e50bb1161610d8afa898b131418c80c905d2193421f457b860202e472a40fb81f63c3a2bbc5250b0915c626f84e319d514c62f086e88a5700c4023448189023352277c6b51e15130e1f18408895b0abc0f68340892b1ad4295448f86160c2405a42d383e20b4a242c00316ae2e5403c8b2c85cf04bc40642d39dd6011a106c3ab077216da0cdc18b0e820d0200bc2d30336005c15780f1067106ce17e82e6821b129418290268213225c01040e991220082050c3b1201500f62e18dfc802f066c00b80f1067d005e07682d3002e09f407482b31d9e02a405085cf052618f4339867d00a20eac01e804f036e011c019820c807b00f401081b3009d02a60528124802f03a418584850336042405483ad021a04441d4801700e206141e181dd800e016403c848e815303a418582f1090a07740cd810901520142240c4d909aa334a165c1b700a502a605285cf1d8619f43398185067e02a43a0846300a606dc2b840a9814a173c3788ec30cfa19cc31e86590c7e32b405487431c5a014c0db8481007a0e641c8845100d218ac2a384cb0b760b2c25684951386278c2a989dc895b2b4c50d8569158d12560b4848e8597125442f88450ffe12b41658169094a128e67f8cd500ee2fa2165c2cb09462762165c693059626f42a789be895b12b44e989d50ad226ea256c4ad0d260b2c50980d9142d12b656080d91575128e4e0855313c112566bb86d70db61a944e38a6b0946299a240c469164a011c08880330902213a106c5470419123e02c800700ee2f82243c07700b103a6169819b01d112160cd82d3061203a619c80e91ab50e9e1198f810469028616980a1074d036625480d887bb00544ef800683d33cbc00a419b83d2066c33983dc8337066c33e82d30909106635a865684e316a4296419b83d2066c052883e83bb1a2c1868d5a833709c413581e903ba3bac6f782d3052618e4138826b03d2121c13e902f0336356c196830d07321062138c48703ba07a41078270890f0774132848f00fa19f47618486891f0c2434681df1ab5121e41f81e8890b03b414940e98c7203a414941dd83e207a20eac51103ba075220cc39115523c1c029862707520ebc2f343dd9d8620fa106c20d14150e9e149863f0119083610685510ad6159c512420d841a156c2af8a20841b28742b98ad883d303b42e741dd8ad2158446841d591a6265c2b2898882130b4c1838109074e390a03ec07d1b9a2b6c2778ad882130c1c169827d05d6190c79b81dd05a60c1c17581ef07ba0ce420c820d1c72042431d82931eaa09f432181e90d66192c7bf8fd303aa41940f183b1090a178c2a1448584d6186c7fb81c083bb0b4c18382eb03de18ec149827d07ba0ce432181e90d66192c41581d504ba077413281c120ca0d3c1d584218b6a14b220cc3a71d850836169830705d638e431d820d05250f7607483dc841b38d41d983b7075a08321eec2d3060e0a4c1d3c63b05d50e3e1c78d550bde353a1c7c6090be2367a01bc03700d10c962288379087d07560cd86ce83a307540e840e59d66131a03dc0f11ea101660728ccd16a62d4402c8d3f069638943f789ad0226325c62d808100f62ff4078811d072e3c247ab804b1ba2107c2168429005e00c40dc80ff064a3c5c1d3805d087e0e3c23884f7000d0e9e6e88e25037203fc1e3834f09da0fbc23881f7077a12f4711438f88f23ab426a848e864b016469f83971ba214440728ccd023a35041a4807b17fa1fbc64b8e25040a352419285d9000e0dbc242801486df)) (q (ReplayFast.packedGroup 6 0x1d465f400f9f463c1c00a800f000e0e4c84a8083078e2e0402e834b022637442888de1040a008c2f48fdd010606c428640238d7630ec286400f802a003c0118cbf006a01d45f94023879a0d244d6834b189e044c08f857d192211e43f38023006a2fca011c783010208fc2268ead00ba0e5c09e400f802a003c01a802304060d2c08f8e2507ee00541e3823f089a0d3c784839700f603c42168dd10a0e14bc71d81f504d2096c7ab86450a0a3cdc09e8129077a0fd41da86e30632020c30286bb0a1104f6276813c84070054007803500460f1c11f844d069e3c24031805116f2107c214842d0226080c02e80751652105c672420389aa11dc24b81b183622012011c3cd0692305401189ad06962f2408f8bd9040200a40a6c3971d21008e57a83c7047e11341a78be11e12018c0288b79083e10a42168113082e15f402e839f20b62012007c2590af20f1c11f844d069200d41cb806315ea38946e88bc9040a144401181991fca0dbc40f8823037a38647e0905b0f16080c23a805d001e0b840f28b25169605340884259872e38946e882050a220962169c1f105a637dc02581bf0cfa3b0a325c60f0c020164324cf070029190e25c8234893b374424e8fd48a8312e40aa43798bee16e2002c21b000900ee01d854106f1179677084008b7314f410e85e4801714f410e800a89130e041e885fd004e0d1c2ba8a370f2a1e6471387f106ba1224200459388ee164c35d84d70b7220920e3c033072237ba054ceeb038e02a474d448b87a217bc2458fc08c5b39d47eb40d98cbe03643d486928c4f0b2432f81631562189672f8ea48c470b6c3fd45f18cbe10443fa4315862a3daa2f5c667050d17662088095084d173e24d8e5f0531152633685af1e2614b22a2c4a9060a036481384699002218216ac673202d0ab60828eba852b19cc16a82948197032c55a41658172059414c40d581760352141c0bb0822025421b8e6101a904e609c844d16d504e65a8813905063c1c1f44283850607ae01f81ea82730a0c01f813903d70e6483b4139850604e40048006827304e45a880350f1e0eec4d981eb15f611a45a38b1f0b6e2c3a0f5c641089a195421886530b1a14d479f8b0b08761f3c70a8b3f084a00fc28e8abd07fe07ac58c4283850611345b5800716a23c1c1f482ad07763cfc59f805d079e13540754283807e420c141446987762e92156c44d16a21d540f8907c85070ab45a88035055205640048007007e09fc141839920ce0444778806f024911361148b50884713c48274229845200fc15482ad04fe0a0c1e3800700de014421184f707263f44092840920ce0f9c0ac8110884700fc1c9840c845308a446c858d0ca61904211422984520022140c3c3007e42620c6c3c3213105b65278ae71531026e0c1806a807f05b40c6809b007e082402c418d807e08146f083e882db06340b6858d11b211320c6c09b007e081c5a8409b813605b6776803e81373c1c04d803f07d2082c59f409b807e08142a4403f813600d40c68de1031a00fc04d8ed91ff20a7c32086250ff60aa432786e90c4605b412f826b05022bfc5e18ba90a7a088451e8a590dfe295a140c09b031a00fc76c8ff90c82188c0b68653050211a4297905704421512234c78f01350a0604d826904be063401f8ed90c4a188c3c786530c8214bc82b8a0d053e19043fd89f514a21574526418d850205b404d85e915f60f7c1dd878f174a2d1c110818c889b38b45a3425984b2215c7f24281813605b43c783bb11b2163432986410a5e173c46c83f7141a3f9440f88230faa389c2a28259171e3cfc7088b4284b300ac825416d807e2e1204dc03f05020aa404d82ab046a3fc204dc03f0bb200fc04d816d15e2113415582a904760a042f48b6916ca15e476c8ff916b217ac3ed85cb13ee15ac4168eb50b4105b604d8af1007e2da41ef844d050217a476c85d904b22cf40b685ab212d09665b485e51ff217aa04dc2ab055200fc11d82810c820a7c15685f10136189c12c8bbf0c3e1fec1cc846884b3189c01f8281089a17c404d82ab055208ec14f82590a7a27dc1298a3d03220cea12cc627050217c47fc844d055200fc3278ba90c3e20843748baf16861f3412c4627807e0a0422685f11ff2189c04d82ab055208ec2c68629170a2dbc29e87db13ee15cc1298a570e7a28f2313c2810be23fe422682ab055200fc11d8af9013600fc580853d13ee28b40f38aef02da14442d58aff0b9620b475a8df48be300fc76c45eb96d214f45ac45d981362da41108af088d311a42ec8a2b148e16ac2a78a428bb315442ad8a310b562942234ca45145a295c2d585671499113614f846905561132234c28107320a0414f82ab03ee11a42e2c1b91bc111a601f8281053e0aac76c8ff90c520aa411d82ad20ae1714234873d0bb22efc5cf8bad0a2e0e0c5388249148517665b58b6f070614f4522824914e517165b48b5516ca00045ac4469a0ae0aac154823b053e0ab42348bbf173e2eb428b83830136290a234c46915fe151657b800115f111a603984690a8a17140008b2e88d3190432a82ad201a2d6c27d843f086211a22e2c2ab05520a7c1568aff00e62cda140c03f05020aac14f862b089b38b40fb42818b8a113401f82810c55171601f85c4889b00fc22685c58b8a2d72226c03f089a171646c858d0c55) (ReplayFast.packedGroup 6 0x160e1d58355069e0d4c79d85330b051fd61dc83ab1ca61fec33785b08fcf0a7c32087fa8fc31a9c73c47db8fb6264a3efc8c30e16234a3edc9910e1624ea3ebc99d0aba23523e6c93112a21c2c4a947ad8f5a26644cb870b12791f063dc897f13021c1c4be47bd913e226c383889c8f731ee44cc871313391ee63868709132d1ec63d887030e2a267a3dbc7b70e061c3c4d047b793361be44cc47b192861bec49f47ad8f5a2504383893e8f5b1c54387899c8f531c544bf479f8f3e1c1c387889d031224fa3cfc89f133a062438a89408f2f16cc3538520895f0b5c257479580360112080c3b707620404266478b86aa0d3c3ca88cf0aca15bc4c2878b13211e561aa834f0aaa15642a688d30f1623323c9c5550ab2234a3c7c56f119d1e2e33781f48f13075c2a547879e0e0cfa3c1c987119a15bc4c4478187720ec43bfc68d05660adc34582330bcd1de612d85e08ee3127c21f4769a0820b3405d8e76832f0fc423f81968aef0f142bb476581760b3474286928ebb29ec1248a4a8eab18142fc8d688a0f0ebc283472f88ee135c7f046cf879e4232363c3cf1f411b1630580828d830d3472e85dc8437355410d8c208a2b0abc2a387dc8423405405841f58a66084429641ed8d8207d40f68f370a291b061cb8b4a8d7f0d1c3f346b38b5a1cbc36546ad87ae3bd218ac2dd06291a86353866d0e361b1a0afc2d704da3aba04bc09702be1ef232ac737059e099478f40059a0233ac0028be68ca319bc296464d92021c2c47f464b8cb62ddc349829b1ced18f672d8296884f02e417b8e5481ab104406a87f7084d15ee0b980d68997196c3848692882f059420b8622895f0c241308340882f1cf439f841681230b0404886671cc911ae399862287371cf434d42bb82d2016c5f341b181760a620b2c671153a19b434a82bb0362059453b41b18ce6297c15d89b10ce22a7434a82790cde2ab43368ab9073635b43d0875d1c8206c215dc671153a19b455c846508d5059615d8a490ce6297c13c866f155a2ae433289b1012a0b0414487a10f4e1d74720875b02ca06c60d8844b08d7124455141b19362107c4aa8a9f08d61a1c20880bb107610dc26981b107aa11dc7b484ae82cb39043398a5f058209e431e840f02ca2acc551844b153e1a1c41e857b06d607242a3439b8736049c0b1864b153a115c2228aa3153e132c291464b9cce297c160866b0c4a0a621cdc0b9017a26c42298a9e8577399c52f868906120b6c31186410c7a19c43378a9d0c96284413081d306820aec0fb839b02ba02dc0d085cf1361192e55685650aa62adc76a8ab28c7f05bc14b46378b5e3b9a2e2c17101a116f605d85ce8a5f361c0d081f68a1f092417a83268a130614780449585ae099c19c442b8612097419c4417956e2a8c20683ff000d04c6343829d100210e207cc0f90261103e34281cf0af50ece167833a869b17740ef85e283fb0f141b141ab9552151c1aa8020826f009c2be820b069903ce10b8de081cb3fc40e981aa802303c427b83990a12012c0088e23081a00fc08e864b0b79004627b839901e2012c07984170c6e3ed400881f700620112008c0f3092a18fc1cc80f1009613dc20b840d08e218dc7da8fa70766039439e819506ee186470e872f08d619c47598127007e103c842850903fa41ec29781370d6a171428786570856044c20685e9052607141e180108b8b0e6407885c5009512561cc80f109ee012c20686371f6a11c43978eb3082e11ac01f840f07663d7c284834f20ae3d5c21481d11e6e07dc29784948c7f0e64078804b09ee03cc20681910c6d03961f180e48b7b3cdc02240f389ee0e6406480f30c7e1932079c4f70732103432a861f0c323ed432884450e7a1a8400a900d01e213dc0ca811f0226049c27b8399081a17a40fe8de11e8e0f0c7848011840a101c1e580110b7a32842be80010a2e03cc61f45bd987a32bc2be85bc80231ab42be80111b2e30646a6841388f6104a008c0110f711ab6356800108f20d243c4805904363052356c34908f21e2402c821b18151a861cc8b5a8ca30e6427b80c901e2194232ac0c909ee0e64078804b0d36194623984150c9b1eb41e184068c9713dc1d982af05520acc158819302c20c3431b864b0c7e1054851464b887e1eb4266463788d63ac4238452f860e0c447f445098d1e38fa1d9c3b315490c560e983148a032b2c566870b14f5079e0f390b088eb2b4c56a870b150110b615282a102b1025e04b8288882f0b7416f8470828f051c5d5440b8036011a170c38305c10ed636086c31e150dbe230893086bf11dc35d8f7a864b19e414942e18afa082435c40c181820c92098c2fd10b604c43c387b68363198c35085010c6d020623b9088801f06c4003803517e602040d88007006a2fcc1e9800f078e346c1e4801501e2047440d85170c9615f41a3820300ba13b412c84790d52324212cc3470815080e26a847705c5003e0d88007006a3c1c5f9801507a615f412c805d01b634741a4800f1a360e0410187af08f232443f08080840706c400387c90876080a12cc03517e606c400382591a3a047404042599e0e005401a8bf30362001c1b5800f1a360e041af820380ea313c7188cbe83630f0c01a8f071bc2424c1cc8f4717e60054102805d0a52425468e83d90afa11dc692808306921ec42678bb68103))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3449d893706da112c49a48e191c22684382898091c31c4437c898290af1c4438b899c8f2f1e5c4ce8717130104ce02b813290ab267c37c899c9073020c3cb870b0df23f344cf48218106250449f86f30e12250c7e689368437086c110821d17fd1fde476825711f91fd602d8bfe8fc334fc18e8cda8f3b234416b893c8f2f1c2c388897e8f1f21fc385886e8d2f0c5c7be44e9929a3a7446240d589d203542d690808b67174c2a1453185461e720b2c35506a2265474e88d681cb0d541a8893b1d3a230a06ac4e906a20d5478380e501aa059429885430ba6151c0f280830d2e26744cf86f90b6624fa34bc35106aa3c1c07284e901aa059429885430a8e0abc15185d30d1a079401f80830ae6216c2d9869708c623ea34bca0908ea268438889428b670abc151801b1cde0d02298c1e50106006c4c888391325059606a84e901ca020c0b289910fb6264c46786f31d1226520b2c35506a205942a1452186aa0d444c28e9d119905961aa83511d3a174c46988d50de6235a06ac4e91e0e020c1aa835101aa150c74e85471daa174c73482a3055e394c3fd81650a420d041aa83511d3a006c73745219282230c49c89430ad61bdc4988461126d0596733801f0386020c1a7852102ca262c48082451a22069c48b416581061c4437c8983131a11842b581648a43235437c88d681ab399c27480e5069e007c48880d50b5a16a474681c111c2233c0d18d1a81ab399c07289110106264c3338521132a1bdc4bc846508ae112c43d895f01aa25b2290c0e513263c1c2908eb91275148673389110cce020c1a7801d057a1c444bc846508ae21ec058895f1d4a02543d38c5d0eb60c740d8844b12d913a60728f0701060ee41aa834f07620d443cb85210c1a17cc5aa8d5509d21fd415182db0d2e151c78585dd12761a9c387899289d3020c29080e506aa0d4429887ad0f621f842c18e9d03aa13a449c4583932215844c245319e0e0d3c04185210c1a17cc6aa851501ca0d541a8853105460b5c2a3878f132114561dc835507620d4428a45319e0e0cea290c0e51e0e0d541a8898f1d3a151c15182af0fea0754274833b1279039607285830b66148404180e50b0616cc2f585391e0e0ee41d885310c1a1554424893f0fba1f9e16b833a8f2706e40fb4531810603943cb85830b6617ac29c8f070b1a0d3c4c38997127a156c16b894f0a621e4c46c8399172514c604183b907560d3c1d885b5133206e43798ebd03ee266c15781d30a611e5e1dc83b1141e20823c9c5af11c619d47858b130d5623f40fc89288bd71e4c3fb89968b671fd42d982db127a1564461458381ca020c2f586891cce1f9c3fa85b30d2e160c3cb88550ab21c3c46685af11a921563cb898711a216bc2af8999129e1c44230897c8f2f15342a988d08bd7039427485218a9e15344cb44e986363c1c04184e90a4116ce16f87f48a430d3c1a989970f5a262430687b10b5e2d545ab879689d30c6c2c68083069e0d4c34887150e2e1bfc3d6898712fa266c2d7868b0d4e16cc29082a911b22e4c27482e881cb020c00f803f12aa269407285eb041a0714746867910ae269c42a854f0dfe26344d6c68b0d4e3c2a42ac955134a17ac1068e8d10ae269c42a8f07010626bc4d6862e935f18541278848934f24fc46fc54f1271215e2f589a50a723c1c05088568bd708540724585895a242415e85ea81432c4c74480a0895b262c2a8895281cb26944aa8f07095a161430a80e490ab23942a788de81cb21241a780e51d46215447b854f11fd161678389a512aa12b4041862f0b0a153c4d3893f135b0eac1a780530b5a267437c899f0bae23fc1248d3e934f3c1c41145859e0e020c4c485851272208e16b8e808b0b0eac385898b0b5a014a2b8c5710b0a252a2b8c551104512b678389a512aa020c16f81f70ae218540088399109212b44d3831d1272154449849a7869e0d44674853d19e115c616f81f7055e2c3434d86710c7619647a08e670a72020c00d83b1003a0d4431780a105d226bc4d889b5121e15c41088879134e26b426280708ae30d3c07884650ae225da4dac34f0aa224244da887101e211942b88948936b007406782111dfe26b24d8c9450aa225724d7c69b0ce20eac7338083076e0d3c00d83b1003a0104230844f00da084426489af136226b44ad89650e2215c449989b382f601424d8c3ab069e245c48687110ae201440bd8906935f0eac1a7888110ee1c442b8805102f621ba4d6c34f012a31dc62e80771795269e487895d10f225ac06ac2c101a926964aa89a50b5a269c2a9855d0abe262c4c4894b1cce116c487895d057e199c227846712d6035443c49a7919a15442a788c511a6116c46388d508c2124446549a592aa3c1c1a7801f041a07044d289a7119a153c4698e67118206a468d49a7869e154c2ae89891cce394c48782db034624e41268d10934b237c2a988bc9347025462840d5812a03524aac5ab2101216e4a889530de6255a42bcde10c5d215610e821a909f19344764849869e0d446aa853d1a991f7e3ef88d4907b0d3c1a88d6b0a7a35ca41cc5730e1225344bc883188c6010a416c355069e007c76b866f0a6520ae23380429047153c4a8482186a20d542a1834f17222e8429e85f3131d204e00f8e6718e606fa408c555133d1e2e3c5880d932e263c3fbc55d11a1) (ReplayFast.packedGroup 6 0x9160588c7308c2083442a863b0d3508364ab898d06b2259a06ac0830e2202c41aa835111c223d426282f512d21a1c06a8c731cce1a6c74e8977121a19c44bc8279057a256c0e783591292119c43b80bb1fb5035604187a902662382038c651014a020c388807111c21ea447a88ad01aa04ce099897702c7097c0b14133919616cc2a9897881ab0bd4041871101620d541a88c731cce1a6c74e8977121a19c44bc8279057a256c34281cf06b22524233824510ed01c632880a506aa0d440998071040a058c106845701aa399c74e8465084e167400a442792ba23dc4578985121e21e417a8685039e09e415e82459ada02e46f940d58ca20354052416398e620b2099c0a501061c3c1aa83530f6e23f4459845708960bd44b0896f0d0e04cc4c38c730cde23442328e45058a072c122887d1252058c13d84271c9504ce041870f01620d64084c461129d01c632880a50162007c00d801d08c201c4444889104be04241ac8457112501c632880a508c204cc038425f8b5612b2038c01b03f2011c00d83b100e202c46398457049a162c47b835911e109364578359115507e600d83b100e223bc2c588a882671944052846100363a7a07bc35506a213a2052c0830e162274052892b1efe19a2052c0f7010619a418d87ad0e1604cc3c7824d058a0af43ef8915014a149c47285d903f2213a126c083107209ec18d88b50f5a1e1412688e504be006c1d8860b80d608da126c0830cd21e5c81584b712e202f418d835106aa176c3ed860b05ee1eb42ec87df039a09343a987bf02ce0c7a3c2c797030e22d418d801b07621e1241cc797030e22d4334831b0f5a006c1d885d70f0b213c038858a826709ec18d80830e161e5c334860b01ee22d417b87ad058e02e4099875304c707242e985d70fb6073c42741c98392020c3d6835506a2152c3ed81cf039a213c3ef831704c5182e04187ad06aa0d4434286870fb625c42e9854b096e0abc376413381061c2c07b88b50172058c16382f70cd20c6c3d687850f7e0c7c11f860b0bae40ac11b849f0265182e18d8249109d03de04186690f2e0c6c3d6870b06a20c640be88390c1612ec2628c0f0bae24ac4b887db1586213c6e2827b039e215c43f82c701761d4c3da902d01ee11140a9485781060c6c3d687970cd212ec18c80bf088a056242ac31920b11fe64c3835912c119fe1a783530cfe10c23fac8e11286250437b89368fc309044a1870112791ea63d489990e3226023d4c70f0e2225f23d3c67913591d6622c886e821f0edc00e810f0c16042a334c8550e161bfc4d046518226271a326c569131512b61aa834f0ca1090612087190e06260a172c2e50f5225f2172c7190e2e265a120c99b0e0a25f20f4c1e5081503ce23080cf88ca1e52058c0b105ca033c4e989408163033c05840d580363922067c34f01aa07a2058c9d30162271c172808301e6090425680cf041e0d3c3f040cf90ae26040c380cf110112b64ce835506a206e474e898b0a9e1f6a120c083133a1bfc4d0834f05ca1eb447384ad0bb2193412081f11a7d176618b85d704c7098c7be44ad81aa0d541a7801f03822e1c0df40f38756014c041899d0dfe268442b898105ca1eb400d83b1095a09a407983170bae074c7e6806b047503ce04182e50f5a12b4134899d0dfe268442b8981069e006c1d8864d01e605f403688b904921fd2079c26901aa0d3c222824917fe333c03a80f31a9d12b6041899d0dfe268442b898105ca1eb406a80cf1102061c22284ad0c9a162c45c8319099302fc25d8158895b097c2eb8628888b006c1d8806b00da175c7e640cf819e2732058c9c713a6420405890150162245c222869b01aa12b44c5834f003a19c44b284c91102176410880950a3231e2264c35506a2119c74e89530aa2264a222c91701aa12b44c5866911aa069c2228083076e0d3c1d884651302114c26b84e31a5a33040bc84c8888b0d3c1a988810bb21114338843112e6023c05d87588bb322041a7801d12ca08444d144ad86aa0d3c4ea40b181aa0d541a786510342007c4c58e67122e070c33480b11302115c4b284651102126c3d387f9089617644b940b181060d541a887190e0a26644d0869b1d3a09a431d867113262b9448080b108ce12b2058c965122e0d3c00e8881016202541248c5c93ab19bc29a49d381aa1b2a2c5c1670b15273e4cb899b0de626624e6c01b0085272e13389c293930ee41d883092135271e1d58050938b239438388e2937b0eac029826b067d173e05c85ce8c1712ec37542e587560b94305826b00a516ce1aa83510b65182e06a82e50c16006c4de8f291e3d26fe04183ab00a23aac36589ae937b0d541a885310a8e0b9406a86290c160ee400d83b10bce0c34794833a8c170d541a88e9d014209b431442e5875626fc172851584ce014a172c08301aa0d3c4de860b137e006c2ff85f31b4a145417289c39fa6010a172c3ab05c9270633a8782937f03541a78b45137b03541a786cb03d22662311c66f0c45182e2ff860b1b3926ee46a89530ad6262a3c1c1d50f0520361aa835105460b5c2a3880c936b061402149af935e26d44c186f3130126d637e8709134126be4ce899f0dee25fa04dc01b0762026a4d2c2d90091024605c80908bab0d541a885d51b9d06760ce81a3034a243a4aac94101060d443d6893d1cd2)) (q (ReplayFast.packedGroup 6 0x20c3848937014a21bc084891b04f60b340248943013608fc340815d114e02e417e810f03920bf405c827b059a1a0414e875b01ad043e3d685bb0bae174c42787db00b63f1a084c04900e206cc4a140a5810602443848071126e01244a18181030e043c6ea80a48137020c0488709009201c404d8943126e04240d9c4ed0dd5042604180910e1201c404d89370092250c3d6868102ba0d4448d827b0212208426281810bae174c49a886f109e1f6c05d82cd05f6073c3af410980e2026c48d808301221c2449b815d114e02940c3810910dd035e16680d6821302e416686811cd602e417e827b009201c44a180830f5a39540e485d70ba6213c20787da814b01c4453891b0d46020c3848937111e06cc3da849312661d6417e827b009201c44a180830f5a098c7e5409b81060244384801b07621944052809b135e1f0444a817b00d639cc47a8059048e3a24465409b8d020124041834f030606240c5888511421ef4446886505fa042404d827b059a02e42dd85d31116226402d81cf0446090c123854f1112221c44b82458b56072e0dc8342814b01241db801d0396060c0c4810b014a22820e5c0831efe26ba084cd9309e218ba04dc30d0136062c00d85d7047603e60e9804281230124038893f133e0c3404883b300e224fc04882cf04fa01244cf830d0d16020c4e38189030a072c3e04091810601c449f8049133e245404887c1003603e4744804281f301c449f83ab030a0142052c30d1ba502460ae81830316062445a887f01222272024c0a500e2020c02486f3127e1b4408489cf135e03e44de4133859e0c1c19e40f981061bcc1db801d02ba060c0c58189116a042c43f889d017203e4736892a81f31a7c07c84a912e2124c22089628093020c05286d1135e01c41d58941009206240284049810602943688109139e01c44a08133059e26bc0248403076e0ec427e8449203213420e5c26d11f501260e5896500e2250409982cf010602943688109139e00fc4d780b110b60d644c5867d039a360c024818b0679012600d801d015e407402441cb8da2020c05281cb135d07361dc83b705660c1c2774133814a020c36889af026625940e5c4550337006c22c8044826704cc48b80711282020c05286d10212273c4d781cd0336072a0e6c133132602943eb41cb80e2250404180a50da204244e789af05ae09b40fb81a1067e05740c1818b1172173c440419b87720ec415182af033609b40e983410bce13dc317419b855e0a8c00f801b03c609940cd8042826702944ce80830da226bc1aa801b06a23a7446a85731062254a084c6fb0dea2672052c6d101060424052813308ae09140e68299122e02c41a8844b08c211944b9895311020d64160898b1cd2072c4c941cd88ae09f40e6429981061bd4052813308ae091405883511226112c230846512de253c43e87f9058239a40e5898e848b259437a8960826704cc37a86f712f904ce4cc8701130102960418133014a119c230845b1102113c4c08e6712ca25cc48b84a101760254160883b1006138c83f40a582c604cc05289528267058c01f81090da2020c37b813312ee115c0e6846502c6243c230845712ba21e4160894b089625ac122852103970db414141338d3e020c37b86830162198c0e5846708c2116c43b844f1cce256c4b481331219072e04186f70212006c0e580cf12b6117c338825f87360122122c01b03ca01220e5c69f01061bdc34180b106b2072c4a441cd8d120ee41db801d08ca19cc78586b5060e360c05782d4839702c41ac866308ca399c22588711212251c099c41104f2146c2898aa70935042636880710162020c4a087f50dea115c49e893301ab058c230893906b224c2038c0b101060c6c03886d10df21fd433487b708c2115c0b1895312ca0d644c540718636035403881090266102a0bac7ad039a072c3ed85d5109d04ce4ce80830f9a0d541a88e9d0263156c3ed410980e203544ce82c90d02020c3cb831b0f5a26842d98463089211543ed888112e6259405d841102e2035c3b78e41086e20ec24f853f0dd624b413d82f31ca90356038835101aa31cc734816311aa264c2ac899881ab01c405880831316035408487a881ab01c44c580b101aa2604084c46112a60d6422b896481ab01c44d085b313261a14733891704f20af4052895308b6259406a869b089e119c31d897311022b9405d817512020a6417a81cf1be103564c5855311a902964c580b106fe0d644b286710d3626ea038c0830e221944052807101aa23843d48b390c761a6c09940d580e2194405280b108ae035408484610baa083422583170bae2ce47e686ed0c761a74358849f08ca1a6c122824d05ee097c463895f10e62564098891e84bf0d64466898510f225ac4928131858a073405d836d04f604c2122c8c5128a252c4388947123a253416281cd0cca02ec343841104f60bcc27f410981aa020c38780b10ff2042206ac0830e1e0d541a9835118e619bc734846502c61edc4b088d110fa263c2258e450cca0b1434281cd12de24a405d827b05e639543d08ea51cce244a038c651014a020c058807101aa115c122825f0f6e11840b1820c84bf020c38780b107720ec41a88fcd08c2097c73481630bc1097e12f894f118a252c2e985531299097e3fc85d304be0d64213c8cd0abe261212fc9b112bd) (ReplayFast.packedGroup 6 0x8e42aa854d04c6072422d805312ba21e41dc834f0762007412d82110bc223dc14a85c1121e025463d426386a20d5474e83b907560d3c1d88989068616d412d85e1107908e604d835106aa3a740f881e50462088c02080b10de20ee41d5834f132621ec11c85831322097e1a182cd0b6a099c49d825d82e2192a11cc09b06a20d5474e81f103ca08c4111899301620ee41d581c90b6214842cb81cd069e367423083ff12f108c62ab856d0ac626440e48520844725342aa854d12a207244a541f589f63e120f4c01b1056011a045c0bf0115078e00d8e511399077e2e089948387165c6dd409b8386026c00d80470086118c22e81d59196124446341cd89ea3e120e1c3ab1c42026c0488355069e006c1a881c3039a186c3108543068626142ae855f131220ac4a541cd813602440e183b907560d3c0e681d5068607243c585b483ab261c2ac8984839b026c04883b906aa0d3c1d883510a8e150c0ef85e304ea1c9c3c18f070685070e1dc835507620d442b485530ad615940e181d5131e151c2a181df0bc61c9c13a41c386aa006c1a8861b0a862534415899081370d541a888d50386262c2a98565132626642a1861b0135070e0e1899d07720eac1aa834f0cde07340fa852d1f32204a0e6c1c3133a07263378355069e14ca0e1c8d5038607340e483510c363fdc0f141cd8092268446a81cd0b66078e2ae8992839b23540e4c56f1331070e32688d4836720d479341a9862e08c20d2c30d0399067626987e083031ca422241758c221d5209bc387026d04263818108821b1bdc0864163877e2e020afc66d08d500ee1f5803a82670c3411c40918d6e0242084c5e91529033e2d28e24814b1a24689409b8122006c04d8071128201244d0830d138e06244e1409b812201c44a08049134208fc09c809b1332020c1dc83ab13021ee4052826104ba16d47c283ff0c46239c46a801f131607042cc81a51a7102960488071128201244d0823f0272026c041809113021ee41dc83b10bc202f40528998817b0d541a88e9c814b02441a88e691316159446a409b861a1a2c00f801b04ca09b42e981e30036332a048c0bd0106026c0528091137a1f02052c0cf08c6042405e8091014a0cfa084c0830092026c08480bd01220c3419e81330106026c383880d017904ce05e80830092026c084830d012204cc1a082a305ae0d541a885eb0a8e2642099c083013602f40248109061a02441dc83ab003604cc4e585b48267020c04d89970bfe0052067c09b017a024402480830036033c084830d02660d0416b89a48267026c0678133132e254405e80b101060ee41d583b106a207a44698267081227142da859b190104ce06780bd0122020c024809b02120c340388707129e0cf42b9879c8213267c383899a819f026c05e80910092020c1aa83510816057c74e899f10b6156c4ca409b8136118406740d7833a233446081a91179033e067809b812202f416d80830092035c04d830d0679035e05e80910092035c0848983082e04c622d810f8922259a084c01b02be011c00d882a81af02f4048801b06fe035c084815f008d04260b1803f0d1202f4048804901620ee41db820d123219c409984ee81af0dfc05e809102c6012405880d7083e0d64106815f0b66109a06bc37f017a02440b180490162035c22f820d12ba057c2d988c70aa6257a06bc0bd0122012406b828506fe058c16d80b1003e0d4431d8671041a0c34757815f0dd209ac30e81c3118e067440d40d786fe02f400d825e817b01c405e808301ae24dc386893d030221bc0848173021d035e05e80710212241c1b7807101aa112c49a8457126602c41ac893918e625544618465057e0a0c43740d588ae24cc06a80b0817b01c449f8083012201244a187ad0e1224dc05e813101ae1f32098c40309f902f60388083127e1c2449b8109120e0b0c33382790092250c24f84b7097624d445380bd0366246c351813110de05d43e6822310760722111c071127e0b0c3fe8e591d4a072622a893282eb01c449f8279058606cc48d80bd0d02020c0e488030f6605d42ad80e4839302f40588383087106ce05e8071127e1a0404187ad0092250c1aa83530d6239145b88b390ba6213c3ed8301039e0a74400854f107624e433d8932826301c40248943010624fc3848937096e24d425d88a7017a127c084890705861a043d6827908b224cc41d87fd100617c43d985b30a761f6a084ce6700e2020c3d680491286042433e85b3134e1f6a084c68b04fa3c2c3d6893f0b661f6c4d3834f1d7a06ec2ae87de81af16cc09840918122399c038809101ae020c08489370e1a24f40c0815d021d06060b189390162117c499835908ce24c2087c90701061c3449e8163127202c4437810f12660d64498844f126a146c2de410f82c624e4338845b0d3624c42b588c2821301c406b8091089624d408484571266061c437866502ba399c48382c10c4a06c2084c0d700e2024422b89330926223a06bc0d700920edc1a983b106a20424158830d0616260c45d84cd087e148c4ba41098212024416d833a8213006c84089c704ce26d204dc99b0e1a260a048c0830136024406b87c104d6420206bc189138d029600d826d0085024604d808301221c24024807106aa0d3c3d68943126e029441088550ba6185c31d87db0a5a237a052c0710122))) (q (q (ReplayFast.packedGroup 6 0xc2408741cb821a006c04d80050da201141aa83511d3a0ee41d885e70c56072c7168dfe8397026c00d810d008a06a6157810e82cb15c4290894d0ace2642087c3ab0a120142086c351008202443a0873d05ae00141aa8e9d007e026c00d83b1021a01b403584b903a62c5c08781a91322059443d41a981360b5c048873d0e82010400d83b1021a12e401f806d00d62c5c236810f000a1bc40d4887f12e2128405d81cb10b239047ec853d0871072e0b9876f0af60344160808f0cfe24520d4c09b05ae024439e87410082006c1d8810d097200fc036806b162e2c34087800503a61bc40b28875094206a44208fd70a9e21ac0dd88788353024437888591aea3f6443685bb20e9059604886f1059a132c420884b10b21d6c2bd829b1aee16ec11a410f81221bc44bf887712d2196c166869310961d6c81f815d067104361a78351008202443a0873d05ae001434f86f106aa3a7401f809b021a25e44bf88770cb60b34349884110b204c447a81d3061208ec2dd86131aee0c142a788ad12ee2c5c719846c821b0d4402080910e7a001434f86f106aa3a741a9810d132221ec0b982cd0996210442588590eb615ec81f80b7053625b43b886d8821b0104048873d05ae001434f86f1007e026c08781a9021a04c445a88ff04722c5c2dd816512e106a602080910e7a21fc0b981a9075606840e582cb1229072e42f877310ba396424d82c112c640fc221897083530104048873d10fe217c3b980d1011e0b5c248828f12c6245422182c1207e25c2087c2d7035205cc08741a981221bc41aa834f0352217c4228fd70a9e21ac43c81bb0cfa14ca0d4c69f01221bc40868867026221a411c8b170b7621d40b2c4a10da904c62e38dfc821f1a7c04886f106a60d4416684cb1082212c42c875b0af640fc05b829b0db235dc24f85bb0b8e10fc47981d31711001604881e5000a1cf43a0872b133e260c0b281310352010444182cd0996212c3ad903f12ea110c08741a98ab6255a098c1e502ca05cc0988882800b02441aa83511d3a079400281a90e461ca413480410396039449f855b1261072e0bb897912fe156c4a441a983ca250c0b2817702e2260c441873b133e04c62ad804112ad0016098809106aa0d4474e803f03ca026c0d4894302ca07cc0e98265008200140e581d30122026c27c8ea10325072e0f2816507560d3c1a88ccf19a214f466c80530c26335c28b81cb131900161a78351007e07940b281d304ca01041bf826b17c201dc67a853d1a06184c002426b87720edc1aa835309f206540c98747055a1a2434a841884cb006c4ab804507720edc1aa83530aa2156c4c6899f0cde1a2432b8f9b061e1ad20f9c1e502ca0ee400d83b11206179c124826512ae0114424838703e5099648180910de2010444182c704ca143c4cf87bf089e1dcc81f89748353024437887230e523a3c0d4804104d624fc43789370cb60b34349884b0eb640fc70589350462229a135c0910de209944bf88ff10fe092417a82c7064e1efc3b9903f1c1625c411888b484cb024437882c90cb61a4c4268e710a1e192c43441a99d1e0244394872306aa0d4474e809b0036011404886f1035209944c8893b11f225e4164850f1cf6132a132c2650ab624fa132c55b12fe23fc1fd824903e703c466941a981221bc449888ef12a2092417a82c90cb60c9c81e87be8263024401f809b00360ec403681d304ca04c413581a90762006c035806d03ca0d440b289571f0e01140f98315162e25d4073836d166109ae0f2826b128605944ab817713061cec2ad899e84d70ec400d806b00da00fc3458729062a09a2098c09b04ca0ec400d806d03a606a4098426984d205c40b9893684d321bc0bb88768263010404886f11286220c0b882c702621cec224899f12ea098e32d8262826302443a38131130509961d8801b00da01ac04886f1007e079416b873d0e821cac58b898302ca267c4ba865b0ab6255c0208883059a05cc131c0bb1949097e0e9907484bb006c1d8830b061212e445d82bb1205096e32182368473074c58e423180e20d4c1a880c9087e13ac82a42238c8601b2038c07101222502108c0910092268204dc3ab0136084413480528423026c0f283b907560d541a783511d3a097410881f10462088c02082391326160c4c8887b0e0e097a11cc23f07720eac1aa834f0aaa15344ce887f131202441a185330de216d432c867b0cfa099c4b1891504b624fa108c09b03e20ee41d5809b039216c412e823900a60d441aa8e9d03ca08c4111846708b608fc133801d04220a541328263131509962a685170a3621ec4af8911012a315a131c0910de221e44ae8939121e199412dc171058e096a12ec23906a20d5404d8e9d07720eac1d8898f04ba265c0e485b1130e145c28d81f11a6a14f476d877900a507261dc83ab06aa0d3c0e4866f0372108212ec99901221bc41a8835501363a744c783b907560d3c2ad854f129e261c0f8825c84730d441aa809b1d3a0ee41d5834f01621bc40f882391332263c13189970ab6153c4a7898704bb01041a1887d0b6a0b34133825d1279098e1a8835501363a7411c898f133207c405886f1047e00740e489870aa2198c4a7804108b621f44b0908104ce084449e829502e20b1c489825b812a18f211cc09b03e20d441aa8e9d03ca0eac11882230082) (ReplayFast.packedGroup 6 0x6c0368111131e265c4cd81cf0d3e171c18181311706217c095818b030621f47e588b282570b5c19c411185ae0414125812b0b821554604805b022222d2095c24b132a170c604805b116204460c1833880830104186807103961c9426986e50dc60c4c00e83b7063204441d8801b00da001404d8093025e04ac47688fd120223fc45288eb02ce18043e2412b86a21f1c082801d076e04441a783450436064c02d8c05181230045eb857f070204ac23d82e30b8217bc4c9893b13221f144934193820a22cc4588555116904be04983b1003601b40e68c991ac6300c6af812f032622920e5c68b00820aa41aa8353061a01c436f8657000a1d32020c00507720d541d8835101a2010205bc0b712fa0fec4a740b787fa0ffc4a44041820a00140208091016e1cb439381cb03df23f447f855511f1072e08280051f0a0b5c1d8801b00da026c0b981750396016c459809b0756214402841cb800a026c4c783b1003601b41a8821d0a7a30020c9c221043a300a0bac3ab0326358c617807300b605d46814193982a0eac03b807500b633640bac9b3116505ce1d8801b00da026c1d5824b02ca25e42e08d63181201d402d8cd9136622b20b2c24b07fe358c1108c02820b0d541a8878881a33a742f040b7800a0124049c7f70492092c49e404981360162020c3b1003601b4002809b1332240402480710082024c0fa89011332092c1dc83b1017a17844c985c11ac5024e1ff84f9130101064a080710de200144cc824b01360d442c588b90126073466983fd07fe254c4c084490e4a12ec0208973133a056444080bb0ac20ad4082898b1cba264a049c17102ee2204264898080932404002899904960ec400d806d01360b5c024872d1f0a26041ff8c0300b622e419c83ab1365012616b8901000a266412583b101360ee41d58083068201244ce80bd18e617844c985b10dda05d42e084231ac5012604189990d221f04328879e800b001405b8165000a024c4b9804901a226741aa83511d3a264c04d80bb02e601c44a086f1020a24042eb80bb020a1a5c480410582e20b3434281cf0492143c29b87bf0c6a211408241739d120122068c72303250126002809312e602dc01f835506a6268402486f101a2250417c8173133a1a24230845b08ce1a544c089651102195c25080bb0d3a20ec23486d882e725044d080490de21a44164874708aa118c4b28881208202ec0b88e7681a300144d08049012625cc05b87410e7a26044ce80d102cb010444040d1894201243788173059a40fc05d876f0eee390442684350c660412049c0b7000a026c228844f0892110c440899d130225940b982cd02ca245c16881cb135e020c820874710961d6c70580d11172024c428889e8397001405b84511102113c4ce82cd08862594224898103261bc439590410462212c81188b883273a240384165933a0b344c0809501a21ddc4268fcf206226bc7448940816f00144a9835506a23a744c9803f01360eac1d880b7080e26041fd816506da25cc34781ca82cb0d445d381f2816f00144a9835506a23a744c9801b008a11942ad899c800b024400284f5016d056e04a876482af0b0c0ab8fd6822b0d4c1a880c9087d04364cf84a112fd0416166869281ef199c32d8914816f00141d583b11d250016048835506a23a7401f809b07720edc1a983b1000a1b4408680f70082059408a815d09f21d1c0c9819505be116c34a844f0cae131c35a8311020a056c05b825f047608e46bf885f0ee61ffc41d8873058e40fa0adc01b076207bc0ad81d300d908e649b8491126504561a880f700820434002809106aa3a7404d82390e76112422a8263022a099449a41158d3e0244378835506a23a7417c817102ce21ec43f88670592196c349884110b204c46bb88690b76074c08a426581221bc40f280e5127e21bc499865b0eca023c04a8907203a269a131c0910de20994131893f10de1da4499426385f2098c1358b7710fd098e04886f112c621cc164826284d7104417c80910de20b1c05d903f0ede1ddc42c8e41109a35dc21b90410a7a2642132c0910de221d44b88935058e192a11cc16506a203dc020810d000a1b4404883551d3a00fc04d83b9076e0d4c1d8874704d20b7c22d8695089e195c26386b5047208ec12fc9690922256211dc2690d3e024437884a1126e25e443b82f9058e40fc3b78859026235dc47a85bb04bd08e61a7801b0762128c676806d000638b45864165821a0014368809101360a9c15b868903ee1d1c27c834f1c5a18ac242878081ef0d541a88e9d03ca026c1d580f7054e0adc34481f702ca06de0dc805281ef00fc1aa83511d3a001408681e50136006c1d8823901ee06dc2dd85c711de1e5418a860a836f006c0228005021a026c01f835506a23a7411c893105f202443788d7710ba396436883b90756006c1d882dd036e08ec03685e711de30246b1805b00ea22a466c817900a108ee4318e7101221bc401f83151152059c14b41b783ca03dc127824911b623bc58681a1037206dc2c24239869e006c02281f307060e140e58d4f01e224ec6758167049222c418a88f883e7006c1a88045076207cc1c380f11ab233d40398fe3184907ce1a783511b2a353403c80f119d1072e00d8045069e0e0c1c2853d1a9e367c0788b7d19d601cc60d410d821a006c04d80450396)) (q (ReplayFast.packedGroup 6 0x4cc16b83ab00a626fc298821503ed043e1d5851480db0eac28a806c820b03d40ef899a81eb170c2e3898e80db0414002813305ae006c1d88f1f067601b41858e8d132e26444cf88ff116a16fc125812e8143038c1aa83511d3a012437880a1000a0124071817304da1bc420f80f50b5218a207ac03f000a26b47a0826d05ae1bc41db801f06a60ec400e8351067603d4158830b021e071400b87a3015e3aac2668b068327006c779410f821e00120b9c0051e8209b4378801f0cea19e474480f5038a043e2d689be81eb09b4378882281c7012400280e311ae04cc0f180f51196234438981e911a503d6353868b06aa0d4c01f85d30cae233c33a866d119a153c46940e3800a012407181e31195038e37e815f11a5026e0b984a511450126024808280e3060c020c041000901261a88355000a1cdc39080910a861ccc0c180418cea03da002c01b000a011c021804908c611740ea80050036011c021846708ba118c038804101361d1c2d980e312c615744af40e38136012407184910325038e002801b0086011c2338463009212444bf409b800a006c021804708a203d40788463009201c4378804101361cac071849112d2260c2a290691159038e002801b0086011c231845100e2010439580e3002e119c22e80490de2026c4ad895912c6259c48584a11fae210442c902705e2043a0c9c041000a006c021804708c6119c03887470b6615744bc4049800a006c021804708c6001400d804301e22604024894102ee001446a82530036010c023809b069e333c22e80ed12ca10946214049800a006c021809b05b2064c19c898100e2010439589a10092001446a809b076e006c1d8830909720c2c48084cd1172091c0d2c05b1809064e03880050036010c04d832f021d01c6002801b0086010404d807104220b640788eae82e7127c25081151191012624f84a5094222e408a897280830104002809b06aa006c1a8804900c2010c08881a90a8d059647f893f0b1622d2088c5eb119e263c2b7899081ef0d541a785331c5a14b2048c3b900360ec400e8351069a06ac2ee406180c22344129893c80c3095412b88c2808307a4002c09b07720ec4002804103a6044404880f700c20c2484081b902ca02f439385dd046905961aa83510257059474e812a82cb0d541a8899702b73a740b94061800a0444048816501ee01842c681a50082074c04d83b907560d541a783530762014c0dc81cf017a04c43ee85dd04661b740018b6b1d9104c600d83b104b503de1d5805300c2163404d821680c300141dc83ab026216c42da80f705a2018207bc1a501360164088800507720eac09885b1039203dc0db8099008202443a2831702ca1bc40e9835506a6006c1d38f7d038608c436e86570cf6064c12b886f120e24fc49a815b126504c6098809b042e42020dbc1310082074c04d8f7882630eac0db8005022202440e6816507720eac2d881a50082074c04d83b10262073c05e82df0fba072c11941cf81220d541a887450bb6060a0b2c6890d161d12098c35506a2373c0e9834f046e000c0e58da51b3a04c416f8164826317f409841cd877200141d585b1034a01040e9809b069e0b5c0e68b8900062e740e541cd85ae0ee400283ab0b62069402081d301360ec45078e9503970fa41a7801b076201ac0018e571aa617246ce41c383a60ee400d83b1074e3df45078314834b044404880050399064e4cb896f10fa244c0ad8960830704ac0b24173825606944c741658396263a095c1930b050446002899906a20d5402081110bb6264c04d816504ae250475c812a8223010400283b1077204440e9835506a205ca0b2c111000a01040e983b906aa0ec41a8816502e7151c2ee416586a20d5402085db13260c5c04d8139000a0ec41dc8111141e26640e9816500e212bc16b8ddd0465059609c835506a61b7432b8695025504c6001838f1aa50446020835506a2373c4c98005133204440e4812a822301041aa83511b9e264c00281311331010600283b9076201042f18105022207240c183b9000a0eac08881c90b620ec402085e3020a026c0b2809302e6266c4ca890303e626320b9c00500820ec41dc85e3020a04440e4816501260eac2d8809b069e05cc0e1898f130e171c6aa85171ad1070e04d800507620ee402085e3020a04440e483ab0b62059404981730422170c6b48601039a358a0b9c8fd11f223dc2df81ee82cb0ee41d585b104220ec42f1801b00da026c39f8f8502ca05cc47e88f511f223dc2df83ff038505ce7c283b1003601b404d8173131e171c0ba416587620ee42f1899b1306059448141118082084400283b10772178c082809b07561d143a181110b62060c0e7899b132a240c4c6824b03e717040f741cf8762006c03681cf11fa23e447b84f90b7e165c61b8d6900e634220e7c1cf131e261412585c303df165c6b441cf8326072e4cb81a58a9e261a0c9c54d0aaa26220c5c07519b1060e4cc8993026315344c54111800a0ec41dc80410bc604140888999132604ae2aa899c8223010400287430de20ec41dc85e3020a006c036809b02220aa415781a5061619f40f7812b133620444ca412b820a04ac4c788b10496170c097c05b181104ae34f82d70262217472c812b132e14bc489412b84960162088c6f107620ee42f1810503de0ec41dc85e3020a) (ReplayFast.packedGroup 6 0x18405e81d30bba04c205cc005010602641d58053002e02e43598f850126035e00283ab00a61acc1a78015000e01641ff8e21001e152428c89868173001404a86ab01c618ec05b8177013726ac05c83230f7e21143498fd70cba03dc4874095816e020c04c80050756014c00b835506a238dc31b86cd104e196433680950492035c30c8543013623fc47b854f11f1026e0418099002e001441380b71c6e1b3432c866d012a035c30c83f704a608fc4d581770eda02e4349884b102e139c04d80d983a604c204ac9ab02ee02543b680e3064e1efc4228693017102564d580d9012a1efa06cc3270a1e0be44814095935621143b9869312c6245443f80950b89035e0418099002e209c1aa83510492094c06b85d51d3a22fa06bc0830132005c00283ab00a6209c11f80b70d9a1964336862b0b7626ac31b817707720ec42f3876d01c6035c05cc915017224aa06bc6931082216406b854f132a27fc49340d7931a27fc49240c192c6257c2a7895c816f020c04c80b701ad026600283ab00a616342d6810f1f0a026205bc083002e03047c2874b000e119c05b40c182ee00141d5805300a21acc06080d90172245206cc6ab01c605dc1648b750201030600283ab00a61acc35580e30d3a05dc1aa835300360ec41a8892b120a24bc1648fd71082037442c8e9d0db2127c25080c11241035e0bb80050756014400b801b07621b3433680d7122a02e449582ed0eda01ac0b2811f1c7902e615e899f18d61eec42c8d752036127c08680b91169035e32c817705921a4c4268e7101ae038c19140d7859205dc00283ab00a201c4349884d1ce2143c1aa835105da1db406c88a51d3a05ac12988be807b0d541a8803d0dae23a42dd85bf1b9e2442024c017000a034402480d6821f005c00290130769041600286750cda19e448789150ac2244a080c07101eb3f5c349865f1215038e17c82f3125d037617c8841109a216473886d9064e094c04d40d980360ec41a983b7099a030416486931082213442c8e7101ba0364287890281b30b2417c84a101b21b6c4af85c711e1037628788f281b3128406c86db1162171c45240d785ca24dc49f8713127903460ce8241126d02e608a8970815f093c12b88e28157127c08a80a7926a12844a1409b8136235a00bc3ab002e0142024c66d1359005e00b8049000a1e1c36540178156001400b86f10e721ccc4ad897f1dee19dc0368071121a023c43b82c11fae19844218e59051101c6053807081570eac05c80ab1c5e273400280490756014c055867701a2134c0578f8506aa006c1d8835105ae099c24a80d708560abc25c89c911fa152c082817481af001406b870101061ccc02483ab00a602bc1aa835104ce125415982a9055e27241da854b042e06e40c140d7800a01241d58053017202ac33b80d109a602bc7c28e2f139a0ffc12e849481a31c8472340af800a1cdc4de40ab8756014c2698049000a005c05780ab0e6e1ccc7c2896112c60ffc068830b092a15bc46340d18da2134c1db83b101a102e62698049002e00141db83b11d0601c448580af0da202ac37887370e663e144b0896307fe3f5c42088590172034645584cd02d2129467f40b985da247c6ba849f094204544ac40ab802e020c4de80aa815f0124002801712ce1c8404189bd0f0e034438986a112c502ae380896080e319dc0364049800a05ec0c2818902ba005c024807112fa256c43b88ad1dee19dc03680b9121a023c16080d30eee213405786c90d4e02ac4c140af8de21ccc7eb897e8157005c4ad80830df625fc22d819280e301240c28005015601c404187010dfa057c4cb4071803600141aa83510e66010c74e80708157005c00280ab04fa3bdc33c89ad12cd02ae002817b030a057400b80ab0de21c843998919015e18b44cf40ab800a005c05580d192c2266c353805e8157020c38980aa815f259c45d88830cee01b405c82c10f5502ae00b80050156057c4cf40ab8d4e017c84f89628093001439b80830312005c02486770cea19b44ad895d12c61bf44b38e890ad2231a024c0050e6e020c01f8189002e26b4024806d12b6259c37e89631e8207a2036c34f06a610c2024c03f000a26b439b83b1003605ec03581850312005c00f8e7d0d9616a402481c50086001439b82d704da3a02024c3b70762133400f80ab206a19544ad88ab12ce23740e088f1094a09b412181a4802f01240f2801b00da001400b8cad0085005e002806d1d06107c00e80af01ba005a036c3ab00a201b402481e5000a0eac06b87370e660344489809510fa0b640c28053085623f412381390141035e06b80e3030a26f2071c0e30091035e02481e50036010c16c818502fe0cf4186810101e903461aa834f0de21cdc3998913132e19ac0ab81a101ae069c068898681eb0c3418482af0762006c035810f00da0d541a888fd116627244cd897d1f0a05a42a580f5206e0aea087c04903ca078a071c1e51399035e0f2801f037e0d541a780d70cea14d42d489130346238a068c6750fb102861aa835302221e0c34680910cea3932036c06d009209542f4813903ca001405089c11359028603680490bd20794050809186aa0d440488542814317a4088406d809207940f4404987720d541d8835100921bc407180a100da043c13080d0821f27243f3406d8de201b40878691000a)))) (q (q (q (ReplayFast.packedGroup 6 0x23e00287510792050c08380508113002c77f802d07ee02247c3837f19b6052465f408986c2336a005c08919ba0164672860904120e140054089802a016404480df19ca33742fe8e2d1c4a08142dc8cbe81130fdc04780df079238b402982050126334467d8ce9198615fc10e834703320224714409380b2024c04a809719b615d43cd857f08f21afa04bc5750f3215fc1a48c8b06e612246c28cec812b33c41c08148812738b465f4091804e079a047c80f19dd022623c847719160dcc67b407183ae3972036cf6106c901861bb8ff920ae2d343ab84471521016e2be81991c221f443e487990f5e03ec3a740499aa2000c6024041800a0224557810b0a06056421680bf018e3ddc14880ac807b00140ed81e10041007e0028f1106620ba200ec3bf072603f200bc29f0552005a00dc477146d005e09c823f0681001600b805b007e00f40418049000a007400d846108aa258c37f89671bb6337c0c089ad115623c433a858b09da3a1c2e980c08037012400d8eb7003a005c02d803d01060124002801f12c61bfc4b38ddb19be060403888ab11e2023c237401f8336012200ec41f002e00f405880830092018403684650082007410686ff12a20d644c4401d80c20014024806d08ca005c02d803f003e006c00e8ddb19be26b432c86790122254445488ef03f2242416482f70492061c04b80e88123012402d8181000a337c6ed841f007a02c40368041002e0d6412688f7011f03c42c54071807a0124002835306a21a9c74c406d8f2a018600b804908c211242318061058e0b2443f4061802e016c01e808300920014030806d0cea01c44c4887912d609e40b886ff036226343b78ddb19be22bc47b85b3081e2612036c01700b600f4041800506aa0d3c03686ff04e22622038c6750cf2243a036c05b007e00144d680f71319018600b805b007e00f4041800506aa006c1a880431d3a01b403086ff0a9e26543d3891080c3001448a806105a2023c192406d807a02c428d801700e2153c4b8806d10fd01c600b896d10f601b60b885bc80c3005c02d803f007a001448a897110fe19e40b880bb135a034c4cf875b05f21f0c73e88e5049e0c7a00bc05b002e00f402480d5000a0d541a780610cea09c2030c93f134e24e42b480e480b7005c036893d000a016c036899700e200f40418017003600741a886ff133626b414f82ab027206ac11f8061015e1e4c0c1407186aa0d44320867502b60282036c05b007a020c00b800506aa0d4430687b1027226b405086750255016e0798048807b001402487350e6201b401e86790a720d541a785eb030606ec299403d80e201b402480050e3e1cd401e8555133500f600280490e6a00f400b8061047e0ec41dc871f00da14e42ee80d9012500f601e809100b60be403882c90092001439a86f1012a24a404c9025064d02660b7816711360bb4459409580e21554036409180e201b402480050e6a024201ec05b05f201c403685390092001439887350de21a9404c8913012a00f204cc355069e20dc3df81830f4a19d429981a11b0d02564318e71106e02462aa891280e301b402d8049000a1c7c39887350de2265c4cf82570b7e0be40388915012224ac3529021106d024602480050e6201b439a853906aa0d4c13f86ab0122195c33a818280e30124002871f0e62267c0368735132e16fc02d82570de20d541a9827d0cf201c449586ab0cae024615982ea80e30be435286d710c639c419082c710fe32b431f889c80db0124002871f0e621cd40368091132101b602480050e3e1cd40368091131d01b602d8049000a1c7c39a8355069e15842b780910a42233c33a853304ae07c402c405b809200143988735002e24f449f85550ade0392024c00500920eac0288cad00a60f844e64049802e01241d58053000a016c4a186a70c6e24e4036893f012a1b2c38e8070812b005c02480050756014c02d894300da24fc3538637127216b4038c561127901b6353866d1bc5016e00b804900b6246c49b83ab00a600141db83b10da202642d680d101060254361874b10be2184422881700e2131c053806c81331b4400b804900b6246c4838937000a0edc1d886cb0de2025442f8861108a205c03884c7014e026c31d806d013101c637880170092241c00d8fd7127e113c229804480db005c49b80050756014c02886b31f0a24f41ff80ab00da01c4718826919fd02ae1a78d9b0de2005c49b8933084a139c63f80ed04d1026e00286cb0de2005c366866d01333f5c49f40958d4a0bfc368901b0db202ac453405b802e24dc00283ab00a2006c1d886ab05da1db403588a711da05a402d8be1023e0bba024c0050756014c0288095121a0af402480830132026c359897f0cc21a4c421884d1cb239c405b892305da1db445688f502ce143a05bc2bd106e0a1c11f85908137012404180991f0a25f400a8601000d012600283ab00a61bc473e804912fa095c09c4095800a0eac02980950de21c1438b87191cfa266c8508996812b05dc002808301320254353871b0e3a38dc3668f85020a0af404d80b705e60c8c00387bf07fe211407a8996816f00141d5805301061a9c31b871d0e3624ac49485611249026e002871d002e0c4c7d8409582ee001405b80950c761aac071809b0172001404180990756014c00b83b907621acc7c280d7047e) (ReplayFast.packedGroup 6 0xf240288e2d01e2017404184f90bfa13544bd8077003600b4087806901861d720adc05d1ae635f463884d508ee0e040744069865e05ec7be806882b301d45ff415781a6029a059c0b300b103ae0758d10829715f40a54147870a0e1c6a640a7807a13e4078807b072e3d5c842803101fe029a094c07717c5030e5918f7c816702cc00a408b81e213e4109818f032a0cbc79b88fb0116030c83d40b3828e001c0948157000e01dc02e81470252302c14684770c120f3c56f88290fd602cc1a48d6a82af01e403b805b051a2f8a0a4c477079e0d241c28bc4828f001c0a1c05d0c1211dc1a383cf1a95029e2398471082a029a087c02d0086043c0c38a18825300f4003812901f60f1c1cb806d0ca6191401b87ef01e201ec7ab8f5f014200bc0fb8ebf02c2020a094c0d301f500f61e38fa50bbe38947a2803d06f5043e2478508806f0e5c6e88f091c4a0d2c0168f191eae06e46ff8f870142028c01b403d837200f2070ce5d00e214aa05ac3c50bbe0dec5cc408d811a0f14378800502121bb409480b5055e0a841fa8e2d03ee3d1206ec45708c23f52046c05d000e023403c83c9011a184411f84db004e1bc4002805b01ba1b4c07083ed0252043c567412986ce1b9c357809681c303743698027011a184426d86f1000a13f437881ad043e2f8206ec027011a0374070410f9936043a070c005016f01dc5f6408d89b6009c378800509fa050c0708035011a0cfc05b8a7a811b001402d8cd9011a1b3c1bf8c9c81c3136c37880e10da604a20a1c0270de200140a18035028d050e2fc80e19e0e062c604408d87da00e436983cf09b61fa404680e10fc6086429c8dd709620df2094cacf1b263a1c0a18128804f01740138006811b0fb401c85f909b60f6c36987f10fd2038440a87e30a7237ec1be83a50119009e0a486f1000a02d401385f909b61b4c0a48acf005a03c44db83c9105e039c028805308c21154021817d0312149c5718abf13ce2a4c3138a62816b1bb481580b4804f001c0028157004e35ca0abce2d1a490526003805d02920f3c716815700ee302c1a3801b80362fca0abcf0700b105267838005182a136c03b83c91aaa30245848e31193e0b9c63241478d8a17cc3068d6282871bb437382a10c761fea0a0c5f7094d04fe1038378821f0fb4087413b8c363e7a09bc209082504ce2768fde8263016c67a412f81e211c2053c0a7087d04ae2708480800b38b400241298a0204a4568871514fd04a6387870d0e0e29f2092c47514122b4437c8a7c823f047c128824f048628fa08fc11f145e092451a411f84ae092c51441198dc213cc3a54109949e05b457081090e0e2a5a087c039135211241be408d886612aa002c007000a0f240468e3101c6002e146805700f2002a071c03500b10376146805a807715040354005800a3c1c019839100763802047c50b06f900167838005000e016403b8c0c80bf363478d8088804f009c28d8387171a1b1a01ec38d10a63d1401d8dfe800b38b4003811901c60dac02d810f1dde0fcc016806b09720f240478051013e032c0768a3303ee0b7c16b82a502aa001425e84bf096a11b4051803d01ba020c02f80b709ca11d45048a7c823300d40874115872e10a40fe41118b56004a087c0e31e0e0772086c22b065609ca071ce2d01c5042e26b847701d310940128f3081c7038c1e48e310119038e78380e9020a001c02c858d11b20f341e4805102262c241c2860f15ea2f6423c87490bca1354071805c81d30414003838500b203a45f94105890e001a080c0a103ed03ee03c805a81ef34540398cc481eb317c0398c46811b0f24046809e81e704a404b40e98292302a072c483012d02361f9802d1dfe3b8c028822f020e04947ba813b0652008420e808c81c7051c00940df855e39743ee40dd8b02184c2ee403d807a06aa009c3c50025036601a8bfa816b04fc05a40d7823e20fa06acf07190d02ee05d835a81a738941cb807b03723742068c4e100b5032e1e4881c818f2f6c0a08cb88183046419b8082817f11f43f540bd8366065205dceb50afa123405940b987de11fc2c48096816f168c02c40b19dc63c147dc877b02a902a615180a8815f161c21e40ad97ea00d4688407d805601f2002c005032d02ae00286bc8153001485240a7800a032a050c00503a1027e0028142813b0014259409b800a382204bc0050779024e002809e811700140d74021800a008203ec2210afe1ab202dccdd0016024c02d80971e0e3e8c1e387d316f200142be834907a618041c2841b0406339402e8e09072e141a02dc0970126002c783805b0136388441f820f07520eb41d7812119b60b4c1bf811303e20d2400483f71652311403e857d084a00943e887c90f9e389c26787d50ed61fb41b8809d0a7214442458ce501160f747c480828137336c04b8093013304dc007405b812e024c005802b07a6322c66d838100b620fc10780950a2211e42be860104b1016e1a48381001e009c105805a812f1924049408b8c3617842ee82770fba089c7bf833301160cb204ac1f10151002e0058be08127002c1fb81dc8117022c47d4089884a125a03eccdb08763112005c035000a002c1f9802d1dfe1d4404483c71c4a0d2c049808f020e040c10b83bd1ffa370426e85d1036a010c1b4845f00f9024e044834b024a1f4c044c08900b1)) (q (ReplayFast.packedGroup 6 0x6402e83870c020d1c0a54019803200bc146802987ee08fc0018028805f0fdc010c23f000603ea00cc01b00120fdc01080190006010c6a88ccf007600dc23b800907ee000c6678d4d028e0d2401e40198c02071c02e8035005e006402d8031069211dc1c2803d9a3241e200cc05d107e044c01a802f041e07c483180d700fe39bc1bf80191dd606fc33e82931d7e3d6c26a84010fd6201c2868082806f0a340ac4031806a002401b805a804300241fb8031007a333c01d812b00ea2ffc1468147004100f60188035007900c6300805d023a00240a48d6a805f00241e783d3183900a603c802880370fdc00d800301b6016c03c8058805300240944021801203aa00dc01b0042036c41f820f047e00d4014807f1a7a016c169809506fe144403a8601181a01a40de402981b620fc107802900b601d4089803505a60dfc0178bc88053083c71081f1047e04e401a849f0012035c09e80f109da39bc1bf8edf003200a40188eeb1d2e06fc5a48f2504de19f416a8127019a0864026852d00fa3c4c024807709be0492024c3d300ca01243b1402f89c210ec0748e27073a1fb45b140218132006e017803501b6006c027805a803700d410781f1047e04e4004807f027a03c42768e6f0c02006c1bf802900623a5c792826f024e0864026806d1816020c26f8020805f00d411f8009005e036c02d80d1011601d40568087183100f6004803d19b500be07884ed011a38c4091802e811b002463380f109da1aa401a80db011600240078c0b1ad632841a48b4e811700241e683d3183101c603c80b6809f002401ec075181500de03a8c18805f3b7c05e4009806e01c41fb802f000600240278005007a016c03c8b6716fe301a01bc02f007a0fdc017800300b601e4038802f011600dc600408b87ee00bc001805b0696044c7128205072e3c246e8841f0a2213841e68601070a22dc200407180ea0fdc0178003007a016a036c61b0ee900be7d1802f07ee013c0028015072e3744288879116f2389410283c700a2044c1fb8229009e0014283806d0136191428281ed0276022a017c11d009e0fdc1148005078e38940288fa3040a044c1cb814d1cc604f46e8806d005e144403886451b7204ec00a83f70117020c1ee802300b9013e0278035006d013e1fb808b009e000a045c3f703ba013e783804f0116016c1fb800304521fbc1e38fa3072e141c09e806d07ea03ca045c3f702ba0774270804f011601d47d18c2b186e03641e680868117013c7d18075181a00541e884e1010e2fca027c38d1ba20dec7ea40498f960d1c28b8601017501060908fb7009e0eb4020403b87ee0f4c1e78048807300e41f689d10076032404780aa80fb186c19b8119014a1dd408682730d32074c099909080ef031c0608bd480d30f342be847904b10136591823c808b00e41f689d11b0241b425c8145020602a2021c3f70c0a02ca019c5790442082c0cc8e29001a1652013c38b1faa37441e3837501722b22009c3f1005a0f241b981511e0a014406582351efa387c0ec80928007000c76980270006004c31581111c49009e0098027000a000c078839709f200cc37083ef01a6374402280e10a0e38ec19a86991d8e179a019c013004e055c001402187a601943b3840080070164001804d005a004c01f80211c5a03bc5b68f730c550086003804d0006008400283c900a200cc6b98f751b4635ac09f8d1a8043013409a802d002603c402180270c5613e477787511dfe085c0fb8f79009e1a640918ec71e26067c01080c5014611b2001c04d000e000c1b08005079220bc02881131eea047407387c706fe056c02e84d508ee03a4034404d823a0134003807718150136003804d000a38b403e8077018501f603b8090809b0134003807d01fe0e1c21d87d100ee133c28f8c2880fb01dc5e4404d9c620ebc1d480130c561dfc02640338066360203dc53d070601f2026c013004e00fc091808a808b0114025803103ed009e31880050c5d006e31c864708623f0a009c01b0026028400280b48037004c050801b01b6009a009c059014e089405080a7009a02842c6800711b2001400d86f1014e0f140788397002604540fe85251eae01ec018869b1ef207dc15382a1137208b408f85af0212023404e8577098204ba053c00700ee028400d80271eea00141e48e31182a30345e48c0b07022022050c0f900b20054003801b0c22029c03b80a0814f001c00d86f10d96184426f86bb159a13b40a140a18142039c7ba837f00ba1b3c3f58eb50d763232050c11d0c22306426f86bb079a028420087eb1d6a3232050c11d070a3062042c4cf2115014e7dd881f1919006e041801b010a13cc069805301410216041801b000e3dd408e8085000a38b424380c300b2302c048c60f181a30540488bf2810b016400d8f75000e0474053810509e603c43548c0b181a021407fc015004a0b82042c60f079a0d245e88bc70a2e0212061c385070e3062050c0f1072e01ec7af8dd10142030a029c3c900a638b40788013072e01ec7af85af014203fc76281f681f3034c4eb40c381fe07dc71d8ec4814f03c427988331c62048c76f808b809e022c10b401b823a006a019c033046e2744836817901f1006e02c80b31c5a006c0538082803702cc0028819000e0f2402881131c62006c0ad406998d2313c1a48a368037) (ReplayFast.packedGroup 6 0x30e2038c00317d9002e001800a80cb000c60640638006302a02ec00317c1016e0018c2280a7000c610404f8006309a026c003180901260018be8807b000c60e403b800630c201cc003186900de0018c008067000c60c403180062f92015c003185900a60018c36804f000c5fb402180062c0a007c003160100360018aec801300fc1f3818c8007001c0068fe7001e000c02d805c8007008400a8009025a11dc019800280433c1c00640038006003600680588007001c004800316f60084015811b1fce37840138f07040a005402e802900ea020a010c0071fce01bc0018b7b0062321406a8c591bc23bc4013851d040a0082018c0070012000c5bd8399212a00c408d8fe71bc23d1c78382051db60e0c6d88db500ea36ca018c425004a046c1fc8dbf1e0e00c46de402b80de31c2014c51120ae14646984021822601d4644400d80e600260018007002233940068015000e3bc41cc8b7b1bc2000c10a8f07001200840679057169a13d406e8eab0b5616bc22c8f5f0096040415086ed0212020a004c0291e0e001c6f0821500223d1c1ab8009009100a600380111e8e3372010c00d000e37840088f47000633a46778cf1042a3c1c6608043199d0036003800d005214446f0820500223d1c010800119b900a60038399001a14446e880110a2e00a2006c00700220e645bd8f4700060f0c01c802709ea3f7420385e90796003401b8d0720d63362006c0071de2044c6f08205068e0e8c1a4800d074233a42d08cf7005633445a6881f104a087c20f87610fca385403285cd094a125a01cc0071de2044c6f08205007200dc1a48cf719fa17b401140399de2044c6f082051a0e01d468640378af2001c6f082051f5e207c3f2904d19ee08842e5402f8c3e045a015c00319f500a60148cf0804f0e6484a4021800e415c003801119b5006e0c88006800700a400180198b1e001a009c57d0fe5000e00d802902c6000c014803b00361014013813100560f641a483c70172001401c8397009a018c24e8c8b004208040094003809e00a41cb801b01b6001401b83c70f2202e401e8073089a00bc24e80190005013e01b801b00520f1c039844d005e013201bc029003600dc1df83930c3a130a026c39701360d8c05c80ae806f00a47b28029003600141cb8fa3078e141c04d401fa0e23e7200dc01b1eca00a200dc029000e00741c983e520ae2d34824801b1e66378422c804b0372085a00dc01f0776013200cc073006e006c00c4029805201060088006805301c4014804f008201fc6778f4700a500a602780290083010402dcb7b000d013e027805780de001a020c071000e0f0c02783e507323bc46f08f471bf203f47fd81131cfa08142f48245002a015c027804107860f94203806f00fe0204042805b19ee145c1c18aaa810b04dc64540818106017c66a407f80e60162027c04f00e33d24002403180620d7202ac6bb0bfe01c402a85a680fb13d43c6404f809e001c03e807f1aa600440398cee80ff01e4027807d00fe001c029c399002233a4667834907b20f0c5bd80fd0c0633b467984771a86014a03fc00707320f0c5bd80fd00fe01cc6a6407f9de2044c1a4807f00e6354203fc57d08ee020404188051e5501f624c8006809f001c24c804f00fa318c0088073189501f61e18ef11bc20814089839900222dec07e8deb0bd201f40398c4900be313203ec08318c2017e28b8022809f001c03c8499009e3bc408983c3073200445bd80fd00be33e4682807f1a15017e0398d5d03f63592027c00700f2126403e84251bc20814778811307860f941cc801116f603f420384d3010a017c67b804f19f9017e012851707061ae41d2805e810b020c6688cd500ff0e0c085407d884a37841028ef102260f0c1cc80fd1bd617a404186bb1f3a0214405407b8afa3eec40f859e80f33d1c003404f8a2e164a018cf1b1f3900a60188028803f00141f283c1009e160436080df003d01de35d872e80eb17fc01140718d7617fc2cf404d8b0200141f2804f141e013482b405b80b6005200dc5b7003501b67688f9c80b71aec02d404999a232f40248cce80d30f8c791405b83fe020a019c3df006501461eb8140808b011404f404f8c2a0012026c3c501c90126015877c808b0f04002403180e600c2021c3d7027d000e00180f6807b000c07a40078006001a01dc003166900e60018d00806f000c6b040318006353a017c00316bd00a60018cea8043000c623401b8006326200cc0031ab1004e0018cc48017000c61740098bee01ea001c0090016038c03c83f7006a000c00c858d11b2001459d805b07da0f240288013008a02c2005c009005e0fdc00c80051e0e000c0388c0880130fdc004823f0006002c00c8e2d0042036c1fb8009047e000c2fe802900f200bc5ee801b17d100861fb8021001300a41fb8019000a0024783800300620d84009828d028e0fdc001812b20521fac3f487cb029e0a2c68b403187ee0064783800300520f440178bdf09c20e1c2fa84010fd61f2c0a78e2d17e100a60148035006201e41fb8029006a000c00c80050012004c14685f51aa2051c6a6882908ee02fa014c029005e00640048f0717fd00c61fb8003005e00642c688d9000a002402d8b2d17c6004c1e480310072011402840319c5a0062017c4871e0e006200dc387215220a200cc0150036))) (q (q (ReplayFast.packedGroup 5 0x20c00a85ff0a2e1aec0068007085e03b41cc804b16f63d1c77880a1031a1b2c0898205048a2aac0118383009d003e009800500220034003842f001e0f0c806808501da2dec365833f1f6e054c1c4401380ae0032008c011000e13d41cc801b081900460038001078613d43c6808e801b001c5bd800c801f005c04e400d801a004401e807900660f541a4800f000e0f0c03e805b0016027435d8477000e0f940c680a10bd20814009401180f2003c0088093009e0e0c21d87d1099e002c01d8517000e0f0c03e80550071004623b8011011a0f540058095000e0f0c03e80990d76002c04a83470a2e17fc03d4011800e0f0c00584250022027c00c837f08760fe43e780311c2a211c1af802a8033002c04f8425000e0f0c29480fd006e00ac35d860706be202c2678c8c8023009400383c3001600441cc80fd070610941fc808700ee026a00bc6bb00b5003e028800d0016003c04080010129003e007805300020272007c007073211dc1e18f471de2003c0898089100a0a2c1a38477005202441ea8fba801b00340288007001a0e4c049801d00720064024811b00163f5429490570076107c02685110412007a006c00d000e005c03080910016000404f400d801a005e00383e520ae144400e800b031a3bc405085e9022608140418023002900360068f08801f134c0178406801b107c0038ef10226004423b800b07aa0d2400680711c0600a2006c00b00020052004c3e7012d000e0f5800307ca0a02001c03f1e2a0aa432786ef09ee13d40048003001e003401086d3007e04e400b831d004d00be0038011000e0f941f38043005e014602c807e805f001c1f3805109b2021c017800707ce136404d800707ca0f9c26c800100e1016600580010075014602184d7000e0f9c27180110091010e1f180068017010c047800580863d24002800a80873c1c050800700b23d1c10a808b00860192013c5fb15250006050800100a2083c013800700220172028c059000e00041ca8dd10a220d5c05082051e8e37d440f87e50022018c028806880c70144018400180c6028410280071e8e00040324027800e0e546e885111faa107c0038ef1022602841028b7b00da009c02c90950105009e0038ef1022602841028df5103e209470c8e15073e15d401340698b1a16ec1e1823f1de23d1c08980690066013c7ea841f1f5902866f0800680db01b45db400380062bf204fc003185102760018c1e8137000c5f5409980062f5204ac00317a1024e0018bce8123000c615408f80063052046c0031799022e0018bf2810f000c5f7408580062f8a040c00317a501fe0018c3280eb000c60440738006) (ReplayFast.packedGroup 2 0x260048000803b019c000401b9ede000200cc0450001005e25c8000802b3fc400040139dde0002008c0050c51003e0168000801b01ac000400b87ce0002002c03500030044002800b001a001c217806f00022dec77880a100e601d4029807f02260814306805e8017002c00a4005801e001400383e50022)) (q (ReplayFast.packedGroup 1 0x5c009807d003a3f4415c8155020e0012000c00b001e00541cc800103a60062002c009000a17440084019801e011a002c00b0032000600282230001) (ReplayFast.packedGroup 0 0x1c02083c30016000c778800f002a00041cc801b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28756 : (runProg 6 (evenMask 217) (s28756,get4 s28756 0) p28756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h46 h52 h68 h70 h85 h94 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5367,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2032 u38 38),Z7109,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u52 Z2871 52)⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z7269,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z643 u5 5),Z4416,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1570 27),Z6162,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),Z7465,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3272⟩,⟨⟨Z810,Z4668,Z810,Z810⟩,⟨Z1819,(R (R Z6524 u30 30) u94 94),Z1819,Z1819⟩,⟨(R u101 Z2729 101),(R (R Z7707 u30 30) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3447⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3811,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 Z1164 21),Z5405,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 Z2122 46),Z7135,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z2900⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨(R u91 Z1379 91),Z5769,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R Z7343 u30 30) u94 94),Z2388,Z2388⟩,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z702 70),Z4484,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1628 u30 30),Z6282,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2574,(R (R Z7517 u30 30) u94 94),Z2574,Z2574⟩,Z3294⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨(R u37 Z1882 37),Z6564,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2776 u38 38),Z7760,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3858,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1203,Z5539,Z1203,Z1203⟩,⟨(R u108 Z2250 108),Z7188,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z548 91),Z4264,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),Z5820,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2425,Z7401,Z2425,Z2425⟩,Z3186⟩,⟨⟨Z759,Z4548,Z759,Z759⟩,⟨Z1657,Z6362,Z1657,Z1657⟩,⟨Z2639,(R (R Z7634 u30 30) u94 94),Z2639,Z2639⟩,Z3310⟩,⟨⟨(R Z932 u66 66),Z5205,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1934 101),Z6704,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2813,Z3617⟩⟩,⟨⟨⟨Z317,Z3885,Z317,Z317⟩,⟨Z1232,Z5635,Z1232,Z1232⟩,⟨(R u108 Z2266 108),Z7233,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z596 68),Z4352,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,⟨(R u46 Z2450 46),(R (R Z7439 u30 30) u94 94),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3245⟩,⟨⟨(R u8 Z782 8),Z4608,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1737 u38 38),Z6474,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2658 52),Z7664,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3382⟩,⟨⟨(R u91 Z982 91),Z5304,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1985 101),(R (R Z7071 u30 30) u94 94),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2855,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1099 21),Z5376,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2060 u72 72),Z7116,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z2875⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u30 30),Z5742,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u46 Z2330 46),Z7292,(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z656,Z4432,Z656,Z656⟩,⟨(R u91 Z1584 91),Z6186,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z7486,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3276⟩,⟨⟨Z819,Z4684,Z819,Z819⟩,⟨Z1845,(R (R Z6530 u30 30) u94 94),Z1845,Z1845⟩,⟨(R u101 Z2740 101),(R (R Z7724 u30 30) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1182,Z5420,Z1182,Z1182⟩,⟨(R u108 Z2145 108),Z7142,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z2907 u116 116)⟩,⟨⟨Z501,Z4216,Z501,Z501⟩,⟨(R u91 Z1383 91),Z5776,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,(R (R Z7350 u30 30) u94 94),Z2401,Z2401⟩,(R u121 Z3136 121)⟩,⟨⟨Z726,Z4500,Z726,Z726⟩,⟨(R Z1632 u30 30),(R (R Z6308 u30 30) u94 94),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2586,Z7522,Z2586,Z2586⟩,Z3298⟩,⟨⟨Z901,Z4960,Z901,Z901⟩,⟨(R u101 Z1889 101),Z6590,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,Z7771,Z2790,Z2790⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3862,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u8 Z1209 8),Z5550,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2254 108),Z7197,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z557 91),Z4284,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5843,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2430,Z7408,Z2430,Z2430⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6372,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2645 u116 116),(R (R Z7641 u30 30) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3314⟩,⟨⟨Z936,Z5262,Z936,Z936⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z7042 u30 30) u94 94),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2827,Z3632⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4068,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1240,Z5690,Z1240,Z1240⟩,⟨(R u108 Z2270 108),(R (R Z7239 u30 30) u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z604 108),Z4372,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6102,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u108 Z2466 108),Z7444,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3259⟩,⟨⟨(R u8 Z786 8),Z4624,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1763 u66 66),Z6486,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u52 Z2662 52),Z7685,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3395⟩,⟨⟨Z1016,Z5313,Z1016,Z1016⟩,⟨(R u101 Z1995 101),Z7077,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2859,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z5381,Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R (R Z7123 u30 30) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2879⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨(R Z1355 u94 94),Z5748,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u46 Z2341 46),(R (R Z7309 u30 30) u94 94),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3052⟩,⟨⟨(R Z670 u69 69),Z4452,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1591 91),Z6222,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z7502,Z2541,Z2541⟩,Z3280⟩,⟨⟨(R Z827 u72 72),Z4700,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6536,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2758,(R (R Z7731 u30 30) u94 94),Z2758,Z2758⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1194,Z5428,Z1194,Z1194⟩,⟨(R Z2168 u110 110),Z7164,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R Z2911 u116 116)⟩,⟨⟨(R Z509 u66 66),Z4236,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1388 91),Z5780,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z7357,Z2407,Z2407⟩,(R u121 Z3144 121)⟩,⟨⟨Z747,Z4516,Z747,Z747⟩,⟨Z1649,Z6316,Z1649,Z1649⟩,⟨(R Z2590 u116 116),Z7529,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3302⟩,⟨⟨Z911,Z5020,Z911,Z911⟩,⟨(R u101 Z1894 101),Z6618,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,Z7789,Z2800,Z2800⟩,Z3578⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3868,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R u8 Z1217 8),Z5574,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2258 108),Z7205,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4300,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1422 91),Z5850,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z7425,Z2434,Z2434⟩,Z3211⟩,⟨⟨Z770,Z4580,Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6450 u30 30) u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),Z7647,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3321⟩,⟨⟨(R u91 Z964 91),Z5266,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z7050,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2836,Z3639⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4084,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1250 u72 72),Z5711,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2274 108),(R (R Z7246 u30 30) u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4388,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨Z2470,Z7451,Z2470,Z2470⟩,Z3264⟩,⟨⟨(R u8 Z794 8),Z4640,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1788,(R (R Z6500 u30 30) u94 94),Z1788,Z1788⟩,⟨(R u52 Z2666 52),(R (R Z7694 u30 30) u94 94),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3433⟩,⟨⟨(R u68 Z1027 68),Z5330,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1999 101),Z7083,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2863,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5399,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z7128,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2893⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨(R u27 Z1365 27),Z5752,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7335,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u46 Z678 46),Z4468,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1598 91),(R (R Z6250 u30 30) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2554 52),Z7509,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3284⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4716,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6552,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2766,Z7738,Z2766,Z2766⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u85 85),Z5529,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2195 u44 44),Z7172,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z518 27),Z4248,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z5788,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2416,Z7391,Z2416,Z2416⟩,(R u46 Z3166 46)⟩,⟨⟨Z754,Z4532,Z754,Z754⟩,⟨(R Z1653 u94 94),Z6340,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2594,Z7543,Z2594,Z2594⟩,Z3306⟩,⟨⟨Z922,Z5111,Z922,Z922⟩,⟨(R u101 Z1899 101),Z6678,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,Z7810,Z2805,Z2805⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3880,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1223,Z5580,Z1223,Z1223⟩,⟨(R u108 Z2262 108),Z7213,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z2946⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4320,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1426 91),Z5854,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2439 46),Z7432,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3234⟩,⟨⟨Z775,Z4592,Z775,Z775⟩,⟨Z1726,Z6458,Z1726,Z1726⟩,⟨(R u52 Z2654 52),Z7652,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3331⟩,⟨⟨(R u91 Z973 91),Z5300,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),(R (R Z7057 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2845,Z3645⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4100,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5732,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7254,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u121 Z2979 121)⟩,⟨⟨Z621,Z4404,Z621,Z621⟩,⟨(R u27 Z1560 27),Z6134,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2480 108),Z7458,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3268⟩,⟨⟨Z804,Z4656,Z804,Z804⟩,⟨Z1814,(R (R Z6504 u30 30) u94 94),Z1814,Z1814⟩,⟨(R u37 Z2703 37),(R (R Z7700 u30 30) u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3441⟩,⟨⟨(R u21 Z1044 21),Z5337,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u8 Z2020 8),Z7092,(R u8 Z2020 8),(R u8 Z2020 8)⟩,Z2867,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5368,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2054,Z7110,Z2054,Z2054⟩,(R u52 Z2872 52)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5738,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z7284,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z645,Z4420,Z645,Z645⟩,⟨(R u27 Z1571 27),Z6166,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2503 57),Z7466,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3273⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨(R u52 Z1821 52),(R (R Z6525 u30 30) u94 94),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2732 101),(R (R Z7709 u30 30) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1173,Z5408,Z1173,Z1173⟩,⟨(R u46 Z2134 46),Z7136,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z2901⟩,⟨⟨Z492,Z4192,Z492,Z492⟩,⟨(R u91 Z1380 91),Z5773,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R Z7344 u30 30) u94 94),Z2389,Z2389⟩,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z708 70),Z4488,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1629 u30 30),Z6284,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2577,(R (R Z7519 u30 30) u94 94),Z2577,Z2577⟩,Z3295⟩,⟨⟨Z894,Z4930,Z894,Z894⟩,⟨(R u37 Z1883 37),Z6566,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2777 u38 38),Z7761,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3859,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u8 Z1204 8),Z5545,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2251 108),Z7190,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),Z5829,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2426,Z7402,Z2426,Z2426⟩,Z3195⟩,⟨⟨Z760,Z4552,Z760,Z760⟩,⟨(R Z1658 u94 94),Z6366,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2641 u116 116),(R (R Z7635 u30 30) u94 94),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3311⟩,⟨⟨(R Z933 u66 66),Z5207,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z6706,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,Z2815,Z3618⟩⟩,⟨⟨⟨Z319,Z3886,Z319,Z319⟩,⟨Z1234,Z5649,Z1234,Z1234⟩,⟨(R u108 Z2267 108),Z7235,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4356,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u21 Z1461 21),Z5870,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2451 46),(R (R Z7441 u30 30) u94 94),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3246⟩,⟨⟨Z783,Z4612,Z783,Z783⟩,⟨(R Z1760 u66 66),Z6476,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u52 Z2659 52),Z7665,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3384⟩,⟨⟨Z985,Z5306,Z985,Z985⟩,⟨(R u101 Z1986 101),Z7072,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2856,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1102 21),Z5377,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2061 u72 72),(R (R Z7118 u30 30) u94 94),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u52 Z2876 52)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1331,Z5743,Z1331,Z1331⟩,⟨(R u46 Z2332 46),(R (R Z7296 u30 30) u94 94),(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z666 u69 69),Z4436,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z6190 u30 30) u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z7487,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩,⟨⟨Z822,Z4688,Z822,Z822⟩,⟨(R u108 Z1846 108),(R (R Z6531 u30 30) u94 94),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2748 u85 85),(R (R Z7725 u30 30) u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,Z5421,Z1183,Z1183⟩,⟨(R u108 Z2147 108),Z7143,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z2908 u116 116)⟩,⟨⟨Z504,Z4220,Z504,Z504⟩,⟨(R u91 Z1384 91),Z5777,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,(R (R Z7351 u30 30) u94 94),Z2403,Z2403⟩,(R u121 Z3138 121)⟩,⟨⟨Z728,Z4504,Z728,Z728⟩,⟨Z1640,Z6310,Z1640,Z1640⟩,⟨Z2587,Z7523,Z2587,Z2587⟩,Z3299⟩,⟨⟨Z906,Z4988,Z906,Z906⟩,⟨(R u101 Z1890 101),Z6592,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,Z7773,Z2792,Z2792⟩,Z3572⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3863,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u8 Z1211 8),Z5568,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2255 108),Z7199,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),Z4288,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5847,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,Z7409,Z2431,Z2431⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6384,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R (R Z7642 u30 30) u94 94),Z2646,Z2646⟩,Z3315⟩,⟨⟨(R u27 Z941 27),Z5263,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1958,Z7043,Z1958,Z1958⟩,Z2829,Z3633⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4072,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1242,Z5691,Z1242,Z1242⟩,⟨(R u108 Z2271 108),(R (R Z7240 u30 30) u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z605 68),Z4376,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6106,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u108 Z2467 108),Z7445,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3260⟩,⟨⟨Z787,Z4628,Z787,Z787⟩,⟨Z1765,(R (R Z6494 u30 30) u94 94),Z1765,Z1765⟩,⟨(R u52 Z2663 52),(R (R Z7688 u30 30) u94 94),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3417⟩,⟨⟨(R u68 Z1018 68),Z5327,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1996 101),Z7079,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u52 Z2860 52),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1137 70),Z5383,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2086,(R (R Z7125 u30 30) u94 94),Z2086,Z2086⟩,Z2887⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨(R Z1356 u94 94),Z5749,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u46 Z2348 46),Z7312,(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R Z3075 u44 44)⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨(R u91 Z1592 91),Z6224,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2544 52),Z7503,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3281⟩,⟨⟨(R Z828 u72 72),Z4704,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u108 Z1855 108),Z6538,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2760,(R (R Z7732 u30 30) u94 94),Z2760,Z2760⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3824,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1195 u85 85),Z5458,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,Z7165,Z2170,Z2170⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z510 u66 66),Z4240,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1389 91),Z5782,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2411,Z7359,Z2411,Z2411⟩,(R u121 Z3149 121)⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨Z1650,Z6318,Z1650,Z1650⟩,⟨(R Z2591 u116 116),Z7531,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3303⟩,⟨⟨Z914,Z5042,Z914,Z914⟩,⟨(R u101 Z1895 101),Z6620,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,Z7794,Z2802,Z2802⟩,Z3579⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3875,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R u8 Z1218 8),Z5575,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2259 108),Z7207,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z588 u44 44),Z4304,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1423 91),Z5851,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z7426,Z2435,Z2435⟩,Z3219⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6452 u30 30) u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),Z7649,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3323⟩,⟨⟨(R u91 Z967 91),Z5292,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1962 37),Z7051,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2837,Z3641⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4088,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1251 u72 72),Z5712,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2275 108),(R (R Z7247 u30 30) u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z610 108),Z4392,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1554 27),(R (R Z6126 u30 30) u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z7452,Z2471,Z2471⟩,Z3265⟩,⟨⟨(R u8 Z795 8),Z4644,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1791,(R (R Z6501 u30 30) u94 94),Z1791,Z1791⟩,⟨(R u52 Z2667 52),(R (R Z7695 u30 30) u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3434⟩,⟨⟨(R u68 Z1029 68),Z5331,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z2000 101),(R (R Z7084 u30 30) u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u52 Z2864 52),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1151 21),Z5402,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2106 121),Z7129,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2894⟩,⟨⟨Z484,Z4176,Z484,Z484⟩,⟨(R u27 Z1372 27),Z5755,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7338,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u46 Z684 46),Z4472,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1606,Z6254,Z1606,Z1606⟩,⟨(R u52 Z2557 52),(R (R Z7512 u30 30) u94 94),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3291⟩,⟨⟨(R u65 Z859 65),Z4720,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1878 37),Z6558,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2768,Z7743,Z2768,Z2768⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z5536,Z1199,Z1199⟩,⟨(R u108 Z2201 108),Z7176,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z5799,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z7395,Z2418,Z2418⟩,(R u46 Z3172 46)⟩,⟨⟨Z755,Z4536,Z755,Z755⟩,⟨(R Z1654 u94 94),Z6344,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2598 52),Z7558,(R u52 Z2598 52),(R u52 Z2598 52)⟩,Z3307⟩,⟨⟨Z924,Z5201,Z924,Z924⟩,⟨(R u101 Z1901 101),Z6680,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7815,Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3881,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1228,Z5582,Z1228,Z1228⟩,⟨(R u108 Z2263 108),(R (R Z7227 u30 30) u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z592,Z4332,Z592,Z592⟩,⟨(R u91 Z1427 91),Z5857,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R (R Z7434 u30 30) u94 94),Z2443,Z2443⟩,Z3236⟩,⟨⟨Z776,Z4596,Z776,Z776⟩,⟨(R Z1733 u38 38),Z6460,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2655 52),Z7655,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3337⟩,⟨⟨(R u91 Z977 91),Z5301,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7067,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850,Z3649⟩⟩,⟨⟨⟨(R u8 (R Z377 u6 6) 8),Z4104,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5734,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z7255,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z637,Z4407,Z637,Z637⟩,⟨(R u27 Z1564 27),Z6138,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2481,Z7459,Z2481,Z2481⟩,Z3269⟩,⟨⟨Z806,Z4659,Z806,Z806⟩,⟨Z1815,(R (R Z6514 u30 30) u94 94),Z1815,Z1815⟩,⟨(R u37 Z2706 37),(R (R Z7702 u30 30) u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3443⟩,⟨⟨(R u21 Z1057 21),Z5338,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u8 Z2029 8),Z7093,(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2868,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z5369,Z1095,Z1095⟩,⟨Z2058,Z7113,Z2058,Z2058⟩,Z2873⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1307,Z5739,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z7285,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z647,Z4424,Z647,Z647⟩,⟨(R u27 Z1572 27),Z6178,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7480,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3274⟩,⟨⟨Z815,Z4676,Z815,Z815⟩,⟨(R u52 Z1824 52),(R (R Z6526 u30 30) u94 94),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2734 101),(R (R Z7710 u30 30) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5409,Z1180,Z1180⟩,⟨(R u46 Z2135 46),Z7137,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z2905⟩,⟨⟨Z497,Z4200,Z497,Z497⟩,⟨(R u91 Z1381 91),Z5774,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R (R Z7345 u30 30) u94 94),Z2392,Z2392⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4492,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1630 u30 30),Z6294,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2584,(R (R Z7520 u30 30) u94 94),Z2584,Z2584⟩,Z3296⟩,⟨⟨Z896,Z4935,Z896,Z896⟩,⟨(R u37 Z1885 37),Z6570,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),Z7766,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3860,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1206,Z5546,Z1206,Z1206⟩,⟨(R u108 Z2252 108),(R (R Z7191 u30 30) u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z554 91),Z4276,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z5838,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z7403,Z2427,Z2427⟩,(R Z3205 u110 110)⟩,⟨⟨Z761,Z4556,Z761,Z761⟩,⟨Z1659,Z6368,Z1659,Z1659⟩,⟨(R Z2642 u116 116),(R (R Z7638 u30 30) u94 94),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3312⟩,⟨⟨(R Z934 u66 66),Z5255,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1937 101),Z6708,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2821,Z3619⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4052,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1236,Z5684,Z1236,Z1236⟩,⟨(R u108 Z2268 108),Z7236,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z602 68),Z4360,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u21 Z1467 21),Z5871,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2455,(R (R Z7442 u30 30) u94 94),Z2455,Z2455⟩,Z3247⟩,⟨⟨Z784,Z4616,Z784,Z784⟩,⟨(R Z1761 u66 66),Z6482,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u52 Z2660 52),Z7679,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3386⟩,⟨⟨Z989,Z5308,Z989,Z989⟩,⟨(R u101 Z1987 101),Z7073,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2857,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,Z5378,Z1108,Z1108⟩,⟨(R Z2062 u72 72),(R (R Z7119 u30 30) u94 94),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u52 Z2877 52)⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨Z1347,Z5744,Z1347,Z1347⟩,⟨(R u46 Z2335 46),Z7304,(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z668 u69 69),Z4444,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1586 91),Z6198,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),Z7488,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3278⟩,⟨⟨(R Z824 u72 72),Z4692,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u68 Z1848 68),(R (R Z6532 u30 30) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R (R Z7726 u30 30) u94 94),Z2753,Z2753⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3820,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1184,Z5426,Z1184,Z1184⟩,⟨(R u108 Z2157 108),Z7144,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2909⟩,⟨⟨(R Z506 u66 66),Z4228,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1385 91),Z5778,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R (R Z7352 u30 30) u94 94),Z2404,Z2404⟩,(R u121 Z3142 121)⟩,⟨⟨Z733,Z4508,Z733,Z733⟩,⟨Z1641,Z6312,Z1641,Z1641⟩,⟨(R Z2588 u116 116),Z7526,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3300⟩,⟨⟨Z908,Z5006,Z908,Z908⟩,⟨(R u101 Z1891 101),Z6594,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,Z7774,Z2794,Z2794⟩,Z3574⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3864,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1212,Z5572,Z1212,Z1212⟩,⟨(R u108 Z2256 108),Z7201,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨(R u27 Z1404 27),Z5848,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,(R (R Z7423 u30 30) u94 94),Z2432,Z2432⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z766,Z4572,Z766,Z766⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6390,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2648 52),Z7643,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3316⟩,⟨⟨(R u27 Z945 27),Z5264,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),Z7044,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2830,Z3635⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4076,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1245,Z5695,Z1245,Z1245⟩,⟨(R u108 Z2272 108),(R (R Z7243 u30 30) u94 94),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4380,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1496 u94 94),Z6110,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 Z2468 108),Z7448,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3262⟩,⟨⟨(R u8 Z788 8),Z4632,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1773,(R (R Z6496 u30 30) u94 94),Z1773,Z1773⟩,⟨(R u52 Z2664 52),(R (R Z7689 u30 30) u94 94),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3420⟩,⟨⟨(R u68 Z1021 68),Z5328,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1997 101),Z7080,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2861,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1140 70),Z5384,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u121 Z2093 121),(R (R Z7126 u30 30) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2888⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1357,Z5750,Z1357,Z1357⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7317,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,(R u108 Z3090 108)⟩,⟨⟨Z672,Z4460,Z672,Z672⟩,⟨(R u91 Z1596 91),Z6240,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,Z7504,Z2547,Z2547⟩,Z3282⟩,⟨⟨(R Z829 u72 72),Z4708,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u68 Z1857 68),Z6540,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2762,Z7733,Z2762,Z2762⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u85 85),Z5460,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2193 u44 44),Z7166,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z511 u66 66),Z4244,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1390 91),Z5783,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z7389,Z2412,Z2412⟩,Z3155⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨Z1651,Z6320,Z1651,Z1651⟩,⟨Z2592,Z7536,Z2592,Z2592⟩,Z3304⟩,⟨⟨Z916,Z5047,Z916,Z916⟩,⟨(R u101 Z1896 101),Z6622,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,Z7796,Z2803,Z2803⟩,Z3593⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3876,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u8 Z1220 8),Z5577,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2260 108),Z7210,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4308,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1424 91),Z5852,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2437 46),Z7429,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3232⟩,⟨⟨Z773,Z4587,Z773,Z773⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6454,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2652 52),Z7650,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3326⟩,⟨⟨(R u91 Z970 91),Z5295,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),Z7052,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2839,Z3642⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4092,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1252 u72 72),Z5715,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2276,Z7248,Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4396,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1558 27),(R (R Z6128 u30 30) u94 94),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2478 108),Z7453,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3266⟩,⟨⟨Z796,Z4648,Z796,Z796⟩,⟨Z1812,(R (R Z6502 u30 30) u94 94),Z1812,Z1812⟩,⟨(R u52 Z2670 52),(R (R Z7696 u30 30) u94 94),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3437⟩,⟨⟨(R u68 Z1032 68),Z5334,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2009,Z7085,Z2009,Z2009⟩,(R u52 Z2865 52),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1152 21),Z5403,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2109 121),Z7132,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2895⟩,⟨⟨Z485,Z4180,Z485,Z485⟩,⟨(R u27 Z1377 27),Z5760,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7340,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3105⟩,⟨⟨Z698,Z4476,Z698,Z698⟩,⟨Z1626,Z6256,Z1626,Z1626⟩,⟨Z2560,(R (R Z7513 u30 30) u94 94),Z2560,Z2560⟩,Z3292⟩,⟨⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),Z6560,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z7745,Z2771,Z2771⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3841,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1200 u85 85),Z5537,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z7179,Z2214,Z2214⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z531 27),Z4256,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z5803,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,Z7399,Z2421,Z2421⟩,(R u46 Z3175 46)⟩,⟨⟨Z757,Z4540,Z757,Z757⟩,⟨(R Z1655 u94 94),Z6354,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2600 52),Z7564,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3308⟩,⟨⟨Z927,Z5202,Z927,Z927⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6688,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2807,Z7846,Z2807,Z2807⟩,Z3615⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3882,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1229,Z5595,Z1229,Z1229⟩,⟨(R u108 Z2264 108),Z7228,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z593 68),Z4336,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1428 91),Z5863,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,(R (R Z7435 u30 30) u94 94),Z2444,Z2444⟩,Z3239⟩,⟨⟨Z777,Z4600,Z777,Z777⟩,⟨(R Z1734 u38 38),Z6462,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),Z7657,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3339⟩,⟨⟨(R u91 Z979 91),Z5302,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z7068,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2853,Z3661⟩⟩,⟨⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z4108,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5735,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z7262,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z640 u5 5),Z4408,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1565 27),Z6150,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u110 110),Z7460,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3270⟩,⟨⟨Z807,Z4660,Z807,Z807⟩,⟨Z1817,(R (R Z6516 u30 30) u94 94),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7703 u30 30) u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3445⟩,⟨⟨(R u21 Z1060 21),Z5339,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u8 Z2030 8),(R (R Z7107 u30 30) u94 94),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2869,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3743,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1096 21),Z5370,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2059 u72 72),Z7115,(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z2874⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),Z5740,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2325 u110 110),Z7290,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z648,Z4428,Z648,Z648⟩,⟨(R u91 Z1580 91),Z6180,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z7481,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3275⟩,⟨⟨Z816,Z4680,Z816,Z816⟩,⟨(R u52 Z1830 52),(R (R Z6529 u30 30) u94 94),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2738 101),(R (R Z7711 u30 30) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5412,Z1181,Z1181⟩,⟨(R Z2141 u44 44),Z7140,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z2906 u116 116)⟩,⟨⟨Z498,Z4212,Z498,Z498⟩,⟨(R u91 Z1382 91),Z5775,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,(R (R Z7348 u30 30) u94 94),Z2398,Z2398⟩,(R u121 Z3132 121)⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨Z1631,(R (R Z6306 u30 30) u94 94),Z1631,Z1631⟩,⟨Z2585,(R (R Z7521 u30 30) u94 94),Z2585,Z2585⟩,Z3297⟩,⟨⟨Z898,Z4938,Z898,Z898⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6572,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2779 u38 38),Z7767,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3569⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3861,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u8 Z1207 8),Z5548,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2253 108),Z7194,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z5842,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2429,Z7406,Z2429,Z2429⟩,(R Z3206 u94 94)⟩,⟨⟨Z763,Z4560,Z763,Z763⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6370,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2644 u116 116),(R (R Z7640 u30 30) u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3313⟩,⟨⟨(R Z935 u66 66),Z5256,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7037,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2824,Z3620⟩⟩,⟨⟨⟨Z346,Z4056,Z346,Z346⟩,⟨Z1238,Z5685,Z1238,Z1238⟩,⟨(R u108 Z2269 108),(R (R Z7238 u30 30) u94 94),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z603,Z4364,Z603,Z603⟩,⟨(R Z1470 u30 30),Z5872,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2460 u44 44),(R (R Z7443 u30 30) u94 94),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3258⟩,⟨⟨(R u8 Z785 8),Z4620,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1762 u66 66),Z6484,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u52 Z2661 52),Z7680,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3390⟩,⟨⟨(R u52 Z1002 52),Z5309,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1988 101),Z7074,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2858,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1133 70),Z5379,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2063 u72 72),(R (R Z7120 u30 30) u94 94),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u52 Z2878 52)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R Z1354 u94 94),Z5747,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u46 Z2339 46),Z7308,(R u46 Z2339 46),(R u46 Z2339 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z669 u69 69),Z4448,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1590 91),Z6202,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R (R Z7501 u30 30) u94 94),Z2537,Z2537⟩,Z3279⟩,⟨⟨(R Z825 u72 72),Z4696,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u68 Z1851 68),Z6534,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2755,(R (R Z7730 u30 30) u94 94),Z2755,Z2755⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3821,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1193,Z5427,Z1193,Z1193⟩,⟨(R u108 Z2158 108),Z7150,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z2910 u116 116)⟩,⟨⟨(R Z507 u66 66),Z4232,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1387 91),Z5779,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z7353,Z2406,Z2406⟩,(R u121 Z3143 121)⟩,⟨⟨Z739,Z4512,Z739,Z739⟩,⟨Z1642,Z6314,Z1642,Z1642⟩,⟨(R Z2589 u116 116),Z7528,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3301⟩,⟨⟨Z910,Z5010,Z910,Z910⟩,⟨(R u101 Z1892 101),Z6598,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7788,Z2797,Z2797⟩,Z3575⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3866,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R u8 Z1215 8),Z5573,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2257 108),(R (R Z7204 u30 30) u94 94),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨(R u91 Z1421 91),Z5849,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,Z7424,Z2433,Z2433⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z768,Z4576,Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6392,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),Z7644,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3317⟩,⟨⟨(R u27 Z954 27),Z5265,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z7048,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2831,Z3637⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4080,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1248 u72 72),Z5706,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2273 108),(R (R Z7245 u30 30) u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z608 68),Z4384,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6114,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2469,Z7450,Z2469,Z2469⟩,Z3263⟩,⟨⟨(R u8 Z791 8),Z4636,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1787,(R (R Z6498 u30 30) u94 94),Z1787,Z1787⟩,⟨(R u52 Z2665 52),(R (R Z7692 u30 30) u94 94),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3432⟩,⟨⟨Z1026,Z5329,Z1026,Z1026⟩,⟨(R u101 Z1998 101),Z7081,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2862,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5390,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u121 Z2096 121),(R (R Z7127 u30 30) u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2889⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨(R u27 Z1363 27),Z5751,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7332 u30 30) u94 94),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u46 Z675 46),Z4464,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1597 91),Z6246,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2553 52),Z7507,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3283⟩,⟨⟨Z830,Z4712,Z830,Z830⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6550,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2764,Z7736,Z2764,Z2764⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u85 85),Z5494,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2194 u44 44),Z7170,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z512,Z4247,Z512,Z512⟩,⟨(R u91 Z1391 91),Z5785,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z7390,Z2414,Z2414⟩,Z3158⟩,⟨⟨Z753,Z4528,Z753,Z753⟩,⟨Z1652,Z6338,Z1652,Z1652⟩,⟨(R Z2593 u116 116),Z7541,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3305⟩,⟨⟨Z920,Z5053,Z920,Z920⟩,⟨(R u101 Z1898 101),Z6624,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z7809,Z2804,Z2804⟩,Z3595⟩⟩,⟨⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u8 Z1221 8),Z5578,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2261 108),Z7212,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4312,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1425 91),Z5853,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2438 46),Z7431,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3233⟩,⟨⟨Z774,Z4588,Z774,Z774⟩,⟨Z1712,Z6456,Z1712,Z1712⟩,⟨(R u52 Z2653 52),Z7651,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3327⟩,⟨⟨(R u91 Z971 91),Z5296,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z7056,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2841,Z3644⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4096,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1253 u72 72),Z5716,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7249,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u121 Z2978 121)⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨(R u27 Z1559 27),Z6130,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2479 108),Z7456,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3267⟩,⟨⟨(R u8 Z797 8),Z4652,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1813,(R (R Z6503 u30 30) u94 94),Z1813,Z1813⟩,⟨Z2700,(R (R Z7697 u30 30) u94 94),Z2700,Z2700⟩,Z3439⟩,⟨⟨(R Z1037 u116 116),Z5335,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2011,Z7090,Z2011,Z2011⟩,(R u52 Z2866 52),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z5404,Z1158,Z1158⟩,⟨Z2117,Z7134,Z2117,Z2117⟩,Z2899⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨(R u91 Z1378 91),Z5767,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,Z7341,Z2382,Z2382⟩,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z699 70),Z4480,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R Z1627 u30 30),Z6262,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2573,(R (R Z7514 u30 30) u94 94),Z2573,Z2573⟩,Z3293⟩,⟨⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z6562,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2774 u38 38),Z7746,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3854,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1201,Z5538,Z1201,Z1201⟩,⟨Z2222,Z7186,Z2222,Z2222⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z544 91),Z4260,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z5813,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2424,(R (R Z7400 u30 30) u94 94),Z2424,Z2424⟩,(R Z3180 u30 30)⟩,⟨⟨Z758,Z4544,Z758,Z758⟩,⟨(R Z1656 u94 94),(R (R Z6358 u30 30) u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u52 Z2604 52),(R (R Z7633 u30 30) u94 94),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3309⟩,⟨⟨(R Z930 u66 66),Z5203,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1932 101),Z6702,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2811,Z7848,Z2811,Z2811⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3883,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1231,Z5616,Z1231,Z1231⟩,⟨(R u108 Z2265 108),Z7230,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z595 108),Z4348,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1429 91),Z5865,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2449 46),(R (R Z7436 u30 30) u94 94),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3241⟩,⟨⟨Z780,Z4604,Z780,Z780⟩,⟨(R Z1735 u38 38),Z6464,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),Z7662,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3341⟩,⟨⟨(R u91 Z980 91),Z5303,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z7070,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2854,Z3663⟩⟩,⟨⟨⟨Z406,Z4112,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5736,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z7267,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z642 u5 5),Z4412,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1566 27),Z6158,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z7463,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3271⟩,⟨⟨Z809,Z4664,Z809,Z809⟩,⟨Z1818,(R (R Z6522 u30 30) u94 94),Z1818,Z1818⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7704 u30 30) u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3446⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5360,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u8 Z2031 8),Z7108,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u52 Z2870 52),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28756 ok28756)
