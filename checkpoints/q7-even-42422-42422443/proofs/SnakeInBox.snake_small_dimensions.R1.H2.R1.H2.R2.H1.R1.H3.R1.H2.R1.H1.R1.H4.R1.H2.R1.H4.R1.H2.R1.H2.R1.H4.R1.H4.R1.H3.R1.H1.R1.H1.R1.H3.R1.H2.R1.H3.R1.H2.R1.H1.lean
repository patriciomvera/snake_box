import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 11879653543) (lf 126457259802696) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1153052358504087662) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8560280145480326545468) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812294652502150) (lf 3457383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452239) (lf 1026930673720262728) (lf 16040452239) (lf 16040452239)) (node (lf 1835214) (lf 9445732839631948070920) (lf 1835214) (lf 1835214)) (lf 70926084202605)) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 891811142040076302) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8781343811501069385742) (lf 68725987057693) (lf 68725987057693)) (lf 9445854497302812360888)) (node (node (lf 34636696870927) (lf 1135030264486920288) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 1044938475629772860) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162520133) (lf 140747421515796) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590897))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 8190993954647226564616) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 8707854102468317904964) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524526761) (lf 1135043453861691504) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 8559955859918876213260) (lf 64327135043605) (lf 64327135043605)) (lf 2056437)) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 882803943187972116) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 8117459183229922230286) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2072701)) (node (node (lf 12953313437) (lf 94568200896536) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 13288529990) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 107762474844186) (lf 15906709733) (lf 15906709733)) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 1548461) (lf 9298167905236374257692) (lf 1548461) (lf 1548461)) (node (lf 876623) (lf 7305703361494888349704) (lf 876623) (lf 876623)) (node (lf 13429788193594314408036) (lf 9445723866517553774662) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1112492471180820488) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 15944730714125) (lf 954870335466537012) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 882803943590625306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 9445777878926756741134) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527069)) (node (node (lf 12148121769) (lf 138549740404776) (lf 12148121769) (lf 12148121769)) (node (lf 106115691421873) (lf 15570231400) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 103365904662576) (lf 131407143297191) (lf 131407143297191)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994319) (lf 8486529186987256873000) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 8191246156226359771144) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 140753327095916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 14362894422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 319511) (lf 1112519958971924488) (lf 319511) (lf 319511)) (node (lf 6376087579) (lf 5682263785514463297550) (lf 6376087579) (lf 6376087579)) (lf 16443416757)) (node (node (lf 121506572230805) (lf 1035935129564659776) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187765) (lf 11811577904) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321437) (lf 8117414150532183326740) (lf 15101321437) (lf 15101321437)) (lf 9445881521099734106334)) (node (node (lf 11745435815) (lf 136351119769646) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1044956067815817308) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 8560280138883256778800) (lf 66528037642341) (lf 66528037642341)) (lf 3227925)))) (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 139651399532616) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 5682227753418909384712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835670185) (lf 8707908141265799938108) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 221195) (lf 3195245) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 9371981927318366765128) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9445804897225986129928) (lf 14698586323) (lf 14698586323)) (lf 70926084202545)) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 9530433550) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 8191147080333092323342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523849851)) (node (node (lf 10671579279) (lf 1117018065000661092) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401697964) (lf 1112497972765573188) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418583777378) (lf 8560289130689348747284) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889525313))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124076) (lf 16912449648) (lf 128655344124076) (lf 128655344124076)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958123) (lf 8781695121958818873412) (lf 1958123) (lf 1958123))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544936) (lf 135800021213210) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785941) (lf 84671790792716) (lf 121510330785941) (lf 121510330785941)) (lf 2056439)) (node (node (lf 85232590957989897477251082) (lf 954870334661230632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9150449853405299277976) (lf 12013699092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690034775) (lf 129751902421006) (lf 53332690034775) (lf 53332690034775)) (lf 70926889361469)) (node (node (lf 15101075615) (lf 105563585773596) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 999907975236206643) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 9445624763136495632410) (lf 134706081079493) (lf 134706081079493)) (lf 1157564759124410560))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 15906349229) (lf 9298275991627431346204) (lf 15906349229) (lf 15906349229)) (node (lf 1695939) (lf 8781442887394336833544) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314358828) (lf 127558113624156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 9127780360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631495) (lf 108861046964236) (lf 122609976631495) (lf 122609976631495)) (lf 7852564565)) (node (node (lf 51129237069837) (lf 1144021519816441908) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 12013748250) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 6936669407425293664276) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131228)) (node (node (lf 15369412781) (lf 109962706092076) (lf 15369412781) (lf 15369412781)) (node (lf 106115557171377) (lf 15838666860) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 8560172052492199690288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243183) (lf 9150620980841263448104) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 127552476479496) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567638062) (lf 8781650099156684619868) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957683957892) (lf 1597552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1112496869495832588) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 8117234003248553295886) (lf 14832853147) (lf 14832853147)) (lf 974935)) (node (node (lf 10537312397) (lf 1144021520621748288) (lf 10537312397) (lf 10537312397)) (node (lf 103916399665309) (lf 990888681219186736) (lf 103916399665309) (lf 103916399665309)) (node (lf 17248821469) (lf 107762072190996) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054)) (node (node (lf 15503581351) (lf 12080513076) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 1153042459476590643) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 8117450201319434911804) (lf 66527500738601) (lf 66527500738601)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 138552693194836) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093634) (lf 7305541231908302716936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020815994978472) (lf 8117459212916736180292) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1206988891270258698) (lf 3342701) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416605737) (lf 9298167936022699835476) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 78074720927756) (lf 14698569875) (lf 14698569875)) (lf 70926084153393)) (node (node (lf 10268893333) (lf 107212853608476) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 1044933529370951694) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 103363622961166) (lf 139103322218715) (lf 139103322218715)) (lf 17114833147)) (node (node (lf 14966579351) (lf 1117019164512288870) (lf 14966579351) (lf 14966579351)) (node (lf 9298023808193998979228) (lf 16577495108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 9445804903823055896596) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 139654889193596) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147913) (lf 8781316786604770230280) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712109) (lf 120959567364166) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 105564995961000) (lf 2023475) (lf 105564995961000) (lf 105564995961000)) (node (lf 134705007206549) (lf 96766418878476) (lf 134705007206549) (lf 134705007206549)) (lf 2056419)) (node (node (lf 120409073885339) (lf 107213658914856) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 1044916484390150164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 8560280120191559106574) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768237)) (node (node (lf 15101075609) (lf 138548935098396) (lf 15101075609) (lf 15101075609)) (node (lf 17114325179) (lf 14765416540) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 129752707727386) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 810740299420041256) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 8117414143935113560072) (lf 1925315) (lf 1925315)) (node (lf 130307833233580) (lf 127558247841886) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 83417800140907063963435012) (lf 13087604776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622741) (lf 1112510063367127048) (lf 12416622741) (lf 12416622741)) (node (lf 1108003719927611542) (lf 129751768203276) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 1112510064575086618) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 8559982885914686996500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9335178535360133824700)) (node (node (lf 125355869667460) (lf 11543642156) (lf 125355869667460) (lf 125355869667460)) (node (lf 17248559293) (lf 15972884590) (lf 17248559293) (lf 17248559293)) (node (lf 66527500755045) (lf 108863462883376) (lf 66527500755045) (lf 66527500755045)) (lf 3260685))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221927) (lf 9371846803936382615596) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 8191345235418162102280) (lf 13893165199) (lf 13893165199)) (node (lf 140203773255855) (lf 9445804943405474496604) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838675991) (lf 17047249022) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 12013633548) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 9445399576558056931342) (lf 14698569883) (lf 14698569883)) (lf 2023639)) (node (node (lf 14832345229) (lf 116561319690324) (lf 14832345229) (lf 14832345229)) (node (lf 139100906021021) (lf 12617932860) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 108861583835156) (lf 6913040483) (lf 6913040483)) (lf 70927023841377)) (node (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 1062977062656868403) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129453998121) (lf 8707755018878469062716) (lf 62129453998121) (lf 62129453998121)) (lf 3277083)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489704943750) (lf 5460875831733246869512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 127556503011396) (lf 8255283307) (lf 8255283307))) (node (node (lf 11544002701) (lf 3285391) (lf 11544002701) (lf 11544002701)) (node (lf 11216124826914795126824) (lf 9150621013826612281444) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51132995624981) (lf 6936642381429482881036) (lf 51132995624981) (lf 51132995624981)) (lf 811091)) (node (node (lf 12416393365) (lf 878300893987373086) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 1153057303823384590) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 107761669537806) (lf 139103322218653) (lf 139103322218653)) (lf 17114816747)) (node (node (lf 122606218076303) (lf 139651063988336) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1112518863486812228) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 103364428267546) (lf 15906676963) (lf 15906676963)) (lf 141304359002337))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 1450157) (lf 864776897878818844) (lf 1450157) (lf 1450157)) (node (lf 15638012041) (lf 8191047997842755108872) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930661) (lf 130855172161606) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 666607515064238088) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 7231970430594467725324) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1859763)) (node (node (lf 981886983952629915) (lf 1135014320024813612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 1062930883168067604) (lf 16845873339) (lf 16845873339)) (node (lf 69825364418591) (lf 8560289127390813863950) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 123158188507292) (lf 116559507521576) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 14899142750) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 8707854079378573721626) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 15906349229) (lf 8486403086197690269736) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 8781496930589865377800) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 13087752250) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154581) (lf 1112511162878771208) (lf 16443154581) (lf 16443154581)) (node (lf 6376104027) (lf 8707854071681992327180) (lf 6376104027) (lf 6376104027)) (lf 16980549845)) (node (node (lf 12684861595) (lf 954870336271843392) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 846773490995847216) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 8191147083631627206676) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 2751782947) (lf 102266258800686) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595545776) (lf 17180917879) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129454243881) (lf 129754184122416) (lf 62129454243881) (lf 62129454243881)) (lf 3211535))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 9298113881832055013440) (lf 11745419407) (lf 11745419407)) (node (lf 15101190345) (lf 9445723832432693313544) (lf 15101190345) (lf 15101190345)) (lf 1144045712696787118)) (node (node (lf 10268893319) (lf 878307490654584856) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 1112516660705427468) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 84671925010446) (lf 68725987057755) (lf 68725987057755)) (lf 13872528070710259515448)) (node (node (lf 121508719730837) (lf 117660831318102) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 990895284127760444) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 122055723565076) (lf 15772475619) (lf 15772475619)) (lf 70927023808577)) (node (node (lf 57728185999369) (lf 136352327729216) (lf 57728185999369) (lf 57728185999369)) (node (lf 954873085387358340) (lf 1153049056546455603) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835916005) (lf 127555966140476) (lf 136904835916005) (lf 136904835916005)) (lf 3391779))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 13422690376) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 1153057310265835630) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608430249) (lf 8707854098070271393852) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812294652502148) (lf 3309929) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 9150611991234194735176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1835208) (lf 8707908112678497615880) (lf 1835208) (lf 1835208)) (lf 62129856946225)) (node (node (lf 14429708439) (lf 878288799225069596) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1112497969141694478) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9445426598155821203470) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284664)) (node (node (lf 52228882915343) (lf 1144037463741677664) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 1112516663926652988) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930430971973) (lf 8560280123490093989908) (lf 59930430971973) (lf 59930430971973)) (lf 70926889590881))) (node (node (node (lf 1409359877) (lf 3309885) (lf 1409359877) (lf 1409359877)) (node (lf 12550791341) (lf 15435956326) (lf 12550791341) (lf 12550791341)) (node (lf 57729259970569) (lf 8559928836122088685576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941739) (lf 9445723865418042146884) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783085) (lf 1144050653250650224) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 6493947545257412608012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007267)) (node (node (lf 50029859676187) (lf 878300894658461736) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 1112496870032703508) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703452) (lf 120955809267726) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889607277)) (node (node (lf 15100797085) (lf 116558433779736) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 16577511494) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644037) (lf 108861986488346) (lf 134705812644037) (lf 134705812644037)) (lf 141304224555201))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1006706695) (lf 1006706695)) (node (lf 1417357) (lf 9371954881531346681884) (lf 1417357) (lf 1417357)) (node (lf 647179) (lf 96766150443016) (lf 647179) (lf 647179)) (node (lf 13429734148749317144620) (lf 9445732873716808532038) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 891787497708085256) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 8117450174931155845132) (lf 52232641372183) (lf 52232641372183)) (lf 8121131061)) (node (node (lf 33537051025429) (lf 107214464221236) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1112496870435356698) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 8781713106670514438158) (lf 123710025195679) (lf 123710025195679)) (lf 139104664527037)) (node (node (lf 15369347241) (lf 139649252048936) (lf 15369347241) (lf 15369347241)) (node (lf 12953575613) (lf 16577790056) (lf 12953575613) (lf 12953575613)) (node (lf 9076870068535266394310) (lf 7305793455477668479024) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 1026913081534218280) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 8560181037701221892104) (lf 7449731087) (lf 7449731087)) (node (lf 61030076833839) (lf 140753461313646) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822122132367603810436) (lf 15033983072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 806222408020246540) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 6493920524759159963662) (lf 14967087323) (lf 14967087323)) (lf 991351)) (node (node (lf 103914386186381) (lf 107215269527616) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 12013928496) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 8560136008302017871892) (lf 15101321437) (lf 15101321437)) (lf 9445881521099734106302)) (node (node (lf 11342766215) (lf 138550143057966) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 1112516666074136668) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 8707854091473201627184) (lf 62129454227529) (lf 62129454227529)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3375413) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 126458065109076) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 6493884492663606050824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425576) (lf 8781695117560772362300) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1117002666804641864) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 6493893502061884063756) (lf 14295916691) (lf 14295916691)) (lf 70926084186217)) (node (node (lf 13745439023113) (lf 954870333855924252) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 16577052686) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 8707655914397899292686) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615707)) (node (node (lf 12819095707) (lf 1135032463510175844) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401697948) (lf 13153894451) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568226422340206660) (lf 8781695095570539806740) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 70926889394241))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 15704998060) (lf 17046683760) (lf 15704998060) (lf 15704998060)) (node (lf 110514274869385) (lf 8117233999950018412552) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925347) (lf 9445777908613570691140) (lf 1925347) (lf 1925347))) (node (node (lf 113260302033030) (lf 3375481) (lf 113260302033030) (lf 113260302033030)) (node (lf 864788446912544936) (lf 135801497608240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 117112149942421) (lf 8117261023746805940236) (lf 117112149942421) (lf 117112149942421)) (lf 2023651)) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 9933086740) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 130851414065166) (lf 69825498701915) (lf 69825498701915)) (lf 68726792364093)) (node (node (lf 12953297049) (lf 116558702215196) (lf 12953297049) (lf 12953297049)) (node (lf 17114341567) (lf 1044943972181000243) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 120956614574106) (lf 16443613413) (lf 16443613413)) (lf 1157564759124213952))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 756691606333358110) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 7231970428395444469768) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 129757136912476) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46731190542357) (lf 10469531676) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741530132) (lf 16577003528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122609976533143) (lf 120955675049996) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533)) (node (node (lf 51131384569883) (lf 878307492936286266) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 10335739930) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 7231817312605183361044) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131196)) (node (node (lf 15369412741) (lf 116559775957036) (lf 15369412741) (lf 15369412741)) (node (lf 12953559225) (lf 16577822828) (lf 12953559225) (lf 12953559225)) (node (lf 9076870067985174806694) (lf 8707746005082144538672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178765))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702671) (lf 1116985074618597416) (lf 11879702671) (lf 11879702671)) (node (lf 1695887) (lf 129751499767816) (lf 1695887) (lf 1695887)) (node (lf 110621361578709332299202606) (lf 8707908158857985982556) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957885309060) (lf 16644595832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 891811141905858572) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 8559955861018387841038) (lf 14967070931) (lf 14967070931)) (lf 2040055)) (node (node (lf 12684861589) (lf 109964249923656) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021045) (lf 1112519961656279088) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843421) (lf 8117450179329202356244) (lf 1843421) (lf 1843421)) (lf 2105473)) (node (node (lf 15503515783) (lf 136351522422836) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910847266882) (lf 1153057309057876060) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 57731139051561) (lf 9445615774628938547260) (lf 57731139051561) (lf 57731139051561)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 126458199326806) (lf 12416524425) (lf 12416524425)) (node (lf 7896134315035445444742) (lf 76974940848136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 8707755023276515573828) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695672361) (lf 9298276022413756923988) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 8117206980551277395980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958563)) (node (node (lf 84122774184073) (lf 1116999920441557020) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 1112516660839645198) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 8117414147233648443406) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019)) (node (node (lf 12819095695) (lf 1135033563021803622) (lf 12819095695) (lf 12819095695)) (node (lf 4362592315) (lf 1044942877702815812) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 96767358402586) (lf 128108474425541) (lf 128108474425541)) (lf 70926084087873))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 8486258964412544385052) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012101) (lf 9445399573259522048008) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478821) (lf 122059079008326) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944616) (lf 135804450734131) (lf 105564995944616) (lf 105564995944616)) (node (lf 134704470204565) (lf 8117360102938608271372) (lf 134704470204565) (lf 134704470204565)) (lf 2056403)) (node (node (lf 120409073901723) (lf 1116999921246863400) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 1044933529773604884) (lf 12819341499) (lf 12819341499)) (node (lf 69825364451415) (lf 8707854072781503954958) (lf 69825364451415) (lf 69825364451415)) (lf 139105067180253)) (node (node (lf 105563720745112) (lf 139648446742556) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819226783) (lf 16577691740) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 130852219371546) (lf 1892455) (lf 1892455)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 837761897184313384) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 8191201120230085984264) (lf 1925339) (lf 1925339)) (node (lf 138554371817644) (lf 129757271130206) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443187381) (lf 999873890375589896) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568553853078) (lf 130851279847436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 51131384569869) (lf 1135014320964337722) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 1044919782925033498) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 7231916391796985692180) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872510601273245884)) (node (node (lf 125356406538372) (lf 136350985551916) (lf 125356406538372) (lf 125356406538372)) (node (lf 12953526449) (lf 16577839214) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498665) (lf 120958090969136) (lf 57731273498665) (lf 57731273498665)) (lf 3293453))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015240155279) (lf 1116987273641852972) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 8560280116893024223240) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696983758) (lf 8781713156148537688168) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5838725143) (lf 878287699444989976) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 16577036300) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 6493947546356924235790) (lf 16846119067) (lf 16846119067)) (lf 2039929)) (node (node (lf 14832607389) (lf 1117009268907638868) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138605) (lf 12617441340) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806307) (lf 8117459186528457113620) (lf 6778806307) (lf 6778806307)) (lf 70927023841345)) (node (node (lf 57727112241161) (lf 116561118134336) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 1062977063395098728) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 8781541995173441486908) (lf 66527500509225) (lf 66527500509225)) (lf 3326235)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 139653010145376) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (node (lf 13355992209000642732130) (lf 129755526299716) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 94568470126724) (lf 3309935) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333678124) (lf 1117018059967430756) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 46734814781461) (lf 7231790286609372577804) (lf 46734814781461) (lf 46734814781461)) (lf 811059)) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 693635709898276884) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 8117450176030667472910) (lf 139103053717661) (lf 139103053717661)) (lf 17114816731)) (node (node (lf 122606218043535) (lf 1135043458626453624) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 1112519962998456388) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 8117414153830718210074) (lf 15369789637) (lf 15369789637)) (lf 141304359002305))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 12685025453) (lf 9298113862040845713436) (lf 12685025453) (lf 12685025453)) (node (lf 1044945627757707400) (lf 8781343808202534502408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662957) (lf 140750776959046) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 693629112828510216) (lf 417827) (lf 417827)) (node (lf 1098995421161226388) (lf 103363488743436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1728691)) (node (node (lf 981886983818403986) (lf 107214061568046) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 1062930883906732052) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 8707863079980758712334) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533)) (node (node (lf 123158188507288) (lf 126455112319016) (lf 123158188507288) (lf 123158188507288)) (node (lf 70922862567473) (lf 16577708126) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777123) (lf 9445723842328297963546) (lf 131407277777123) (lf 131407277777123)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 900812291967615016) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 107761266884616) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 130857453863016) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1112516660436992008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869907) (lf 9445723834631716569100) (lf 6241869907) (lf 6241869907)) (lf 16980549813)) (node (node (lf 14832345243) (lf 963877535526600768) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919687708) (lf 882803945067020336) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 70925010329693) (lf 8560081965106489327636) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711701987074490430)) (node (node (lf 3154452519) (lf 105564793733166) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 17181892736) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 130853695766576) (lf 66527500755017) (lf 66527500755017)) (lf 3244303))) (node (node (node (lf 900803497552822404) (lf 3539301) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 9371972915721065496640) (lf 16040452263) (lf 16040452263)) (node (lf 15034073288) (lf 8560289124092278980616) (lf 15034073288) (lf 15034073288)) (lf 1144045712428351662)) (node (node (lf 14429659287) (lf 954870333587488792) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1153057303689166860) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 8117261024846317568014) (lf 68725718605909) (lf 68725718605909)) (lf 13872496543863466164280)) (node (node (lf 8117414155484147122316) (lf 1135024766928781398) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472877) (lf 1112510066856788028) (lf 139101174472877) (lf 139101174472877)) (node (lf 1053968771944571074) (lf 127553281785876) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 70927023743073)) (node (node (lf 10920940896786848227366) (lf 138551351017536) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1026930679425286276) (lf 1153049059969204328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 129754989428796) (lf 128108608659657) (lf 128108608659657)) (lf 3457315))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 136352864600136) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768226848834) (lf 5239505895649074839560) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 8781641074365243818044) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 131404458745999) (lf 1035937872975020104) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 8781695088973470040072) (lf 5839167571) (lf 5839167571)) (lf 70926084202601)) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 9529876494) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 96766553096206) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1121531563521933496)) (node (node (lf 10551960982613777399830) (lf 1035953271707844708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905906333) (lf 1071960077420576828) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918533) (lf 8707854076080038838292) (lf 64328745918533) (lf 64328745918533)) (lf 70926889590849))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 12483674284) (lf 136354877866086) (lf 12483674284) (lf 12483674284)) (node (lf 1477220814650114056) (lf 8707502788712033533960) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943843) (lf 8560289157077627813956) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783081) (lf 1144052852273938544) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879316) (lf 6936669403027247153164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007251)) (node (node (lf 85231410240267290920763402) (lf 878304193193394216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622825) (lf 891794094777851924) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232471708) (lf 122055320911886) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889492573)) (node (node (lf 12953313433) (lf 126454038577176) (lf 12953313433) (lf 12953313433)) (node (lf 12953575611) (lf 990900775847247923) (lf 12953575611) (lf 12953575611)) (node (lf 16443580645) (lf 8117459189826991996954) (lf 16443580645) (lf 16443580645)) (lf 141303956119745))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 1941677) (lf 1116978477548830748) (lf 1941677) (lf 1941677)) (node (lf 876635) (lf 8117360100739585015816) (lf 876635) (lf 876635)) (node (lf 13429788193594314407980) (lf 8781695123058330501190) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1220629) (lf 3178881) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9127223304) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8560172032700990390284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566549)) (node (node (lf 51129237069845) (lf 1116999922052169780) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 891797393312735258) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 9445804900524521013262) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965)) (node (node (lf 15369412777) (lf 98967589650476) (lf 15369412777) (lf 15369412777)) (node (lf 12953575601) (lf 15838576691) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394278) (lf 107763951239216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 9150611973642008690728) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695943) (lf 120955406614536) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567834702) (lf 8560289170271767347292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230220957885309074) (lf 15302418532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 1112467182681440268) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 6936642382528994508814) (lf 14832853203) (lf 14832853203)) (lf 1040503)) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 11812134960) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821471) (lf 8707709960891962720276) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 15503532199) (lf 116560312827956) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 1062970470351863900) (lf 1859779) (lf 1859779)) (node (lf 62129454227497) (lf 8781713125362212110384) (lf 62129454227497) (lf 62129454227497)) (lf 3375385)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 14227996756) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 6936606350433440595976) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 8781713131959281877052) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622125) (lf 1144024264971518024) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 7231763265011608305676) (lf 14698602707) (lf 14698602707)) (lf 62129722695729)) (node (node (lf 31337759285257) (lf 963877533110681628) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 990890333842407438) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 8781442890692871716878) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615675)) (node (node (lf 14966579355) (lf 1144039662764933220) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401632412) (lf 13154803780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604255219359170628) (lf 9445777882225291624468) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 70926621089889))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 15704998062) (lf 138555109113976) (lf 15704998062) (lf 15704998062)) (node (lf 15638012103) (lf 8191020976244990836744) (lf 15638012103) (lf 15638012103)) (node (lf 2056427) (lf 8781713136357328388164) (lf 2056427) (lf 2056427))) (node (node (lf 113261375774854) (lf 3408249) (lf 113261375774854) (lf 113261375774854)) (node (lf 97318457409704) (lf 135802302988339) (lf 97318457409704) (lf 97318457409704)) (node (lf 134705007206597) (lf 7231916387398939181068) (lf 134705007206597) (lf 134705007206597)) (lf 2023635)) (node (node (lf 85232590957989897410068490) (lf 1026927928699289640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751533025091634) (lf 16577101844) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701911) (lf 140747018862606) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419772)) (node (node (lf 15100780697) (lf 10469900316) (lf 15100780697) (lf 15100780697)) (node (lf 12819325103) (lf 1112516664597741638) (lf 12819325103) (lf 12819325103)) (node (lf 15906676933) (lf 122056126218266) (lf 15906676933) (lf 15906676933)) (lf 1157564758855778496))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 12685025453) (lf 774711502401011752) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 7305757404690416893960) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 130856648556636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685090997) (lf 990866690986631176) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553951430) (lf 122055186694156) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852433461)) (node (node (lf 33537050976269) (lf 954870335869190202) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 16577151002) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 84672327663636) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345000124)) (node (node (lf 98967590600836) (lf 117659287601196) (lf 98967590600836) (lf 98967590600836)) (node (lf 141300197728441) (lf 15972810803) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 8781532981377116962864) (lf 1908841) (lf 1908841)) (lf 3195149))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040468655) (lf 1144006672785473576) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 130851011411976) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485231) (lf 8781695135152958406748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 16912449603) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1112497969007476748) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 8707529813608332689422) (lf 16846151899) (lf 16846151899)) (lf 2089207)) (node (node (lf 14832345237) (lf 1135017070347386952) (lf 14832345237) (lf 14832345237)) (node (lf 103916399599773) (lf 891816085010481203) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 8560172037099036901396) (lf 17248821469) (lf 17248821469)) (lf 70927023841401)) (node (node (lf 1035923583082487942) (lf 138550545711156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953868501719538221060) (lf 1112516666208354398) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642313) (lf 108864268189756) (lf 66528037642313) (lf 66528037642313)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 139652339056726) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 8117197971152999383048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 120959433146436) (lf 7449976939) (lf 7449976939))) (node (node (lf 10470137988) (lf 3211631) (lf 10470137988) (lf 10470137988)) (node (lf 62126769446957) (lf 1144037459111051360) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (lf 958547)) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 1112518859862933518) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 8560136005003482988558) (lf 139103322218709) (lf 139103322218709)) (lf 16980599003)) (node (node (lf 14966579343) (lf 136352529055856) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 1112516664463523908) (lf 4362592303) (lf 4362592303)) (node (lf 15638241507) (lf 8117360110635189665818) (lf 15638241507) (lf 15638241507)) (lf 116061638510497148122693696))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 756690506821730332) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 84671522357256) (lf 13490495625) (lf 13490495625)) (node (lf 59930565189677) (lf 127556637229126) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 806222407751811080) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 8560081960708442816524) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056371)) (node (node (lf 837756402579759250) (lf 1135014319756378152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559963) (lf 1044916485397217300) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 8781641049076476379150) (lf 52232909938719) (lf 52232909938719)) (lf 139105067180221)) (node (node (lf 123155906789528) (lf 109961766567966) (lf 123155906789528) (lf 123155906789528)) (node (lf 17114325167) (lf 14898937907) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 140747824168986) (lf 61029942616135) (lf 61029942616135)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 864783494948585512) (lf 130304007577741) (lf 130304007577741)) (node (lf 128657491869890) (lf 8560136001704948105224) (lf 128657491869890) (lf 128657491869890)) (node (lf 1135037413930598572) (lf 130856782774366) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840616371454885892) (lf 13087653934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685058197) (lf 999897532694511624) (lf 12685058197) (lf 12685058197)) (node (lf 9076798001593970114710) (lf 140746884644876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 10537361557) (lf 1144021520219095098) (lf 10537361557) (lf 10537361557)) (node (lf 35738221912093) (lf 1112516661644951578) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 96766955749396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 125356406571140) (lf 138550008840236) (lf 125356406571140) (lf 125356406571140)) (node (lf 17248559289) (lf 17180917811) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642343) (lf 122057602613296) (lf 66528037642343) (lf 66528037642343)) (lf 3326221))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458762415) (lf 1144008871808729132) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 8707854069482969071624) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712696983726) (lf 9445804950002544263272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 1112510063635562508) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 6936669404126758780942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872528070710259515496)) (node (node (lf 103914386137229) (lf 1135023667417153620) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138589) (lf 16577429564) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 9445624759837960749076) (lf 15504023779) (lf 15504023779)) (lf 70927023808625)) (node (node (lf 31339370061833) (lf 123158187999296) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 1071984266676387944) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 120958896275516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440927)))) (node (node (node (node (lf 106662426886276) (lf 3522871) (lf 106662426886276) (lf 106662426886276)) (node (lf 128104984289417) (lf 15301738596) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 6936615357632695353352) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 130855037943876) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 1117019159479058534) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 51132995510293) (lf 81373255860236) (lf 51132995510293) (lf 51132995510293)) (lf 111830139851395718072385586)) (node (node (lf 12416393353) (lf 107212987826206) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 792714901700608020) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520916) (lf 8560172033800502018062) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114816699)) (node (node (lf 122608365592719) (lf 1144050657881211000) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 13288128563) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 8560136011600552755226) (lf 134706081112293) (lf 134706081112293)) (lf 141304358772929))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 11879686285) (lf 9371900838335818137628) (lf 11879686285) (lf 11879686285)) (node (lf 647235) (lf 9445426594857286320136) (lf 647235) (lf 647235)) (node (lf 68727060930605) (lf 8191345269503022563398) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 792708304630841352) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 8117414146134136815628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056518695862450)) (node (node (lf 981886983952621714) (lf 878304193998700596) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 792718200235491354) (lf 12819325083) (lf 12819325083)) (node (lf 105784551419033653416149022) (lf 8707908115977032499214) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653501)) (node (node (lf 123158188490904) (lf 11275206696) (lf 123158188490904) (lf 123158188490904)) (node (lf 11806208975238779568176) (lf 15570108467) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131407277777095) (lf 8560289133987883630618) (lf 131407277777095) (lf 131407277777095)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9150485872852442087464) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8117450172732132589576) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 140753058660456) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 1112518859460280328) (lf 466983) (lf 466983)) (node (lf 8255152219) (lf 8560289126291302236172) (lf 8255152219) (lf 8255152219)) (lf 16443547861)) (node (node (lf 86322065875085) (lf 1008913531800387648) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714830349899919622172) (lf 1112496871911751728) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1585337444088922204) (lf 7231970434992514236436) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358985967)) (node (node (lf 6912548903) (lf 116559910174766) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1044956066809086003) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 140749300564016) (lf 66527500754985) (lf 66527500754985)) (lf 3293455))) (node (node (node (lf 900812293645844612) (lf 3359079) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819226767) (lf 1116998268758130752) (lf 12819226767) (lf 12819226767)) (node (lf 15034073288) (lf 8707863076682223829000) (lf 15034073288) (lf 15034073288)) (lf 9372022478413690945710)) (node (node (lf 10671546515) (lf 107212585173016) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1112485874513608718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 8559982882616152113166) (lf 51133398294557) (lf 51133398294557)) (lf 141303956185273)) (node (node (lf 1302559) (lf 123158389456992) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 1044938474622779443) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 70927023743041)) (node (node (lf 10920940896786378440712) (lf 139650862661696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670170696942895236) (lf 1153049056546578536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659625) (lf 130854501072956) (lf 128108608659625) (lf 128108608659625)) (lf 3375401))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 97318121824393) (lf 138551887888456) (lf 97318121824393) (lf 97318121824393)) (node (lf 98530627489893313900199942) (lf 5460866824533992112136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 8560289152679581302844) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 8781505959783715618958) (lf 9150620998433449492552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 9445777875628221857800) (lf 14430150867) (lf 14430150867)) (lf 62129856913457)) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 12013649934) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 8117360104038119899150) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315186360)) (node (node (lf 10671579287) (lf 125357412712548) (lf 10671579287) (lf 10671579287)) (node (lf 7084401006900703232156) (lf 1112519962461585468) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076773038304280644) (lf 9445723839029763080212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70926889525345))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 15704899756) (lf 16643981424) (lf 15704899756) (lf 15704899756)) (node (lf 13490512069) (lf 6936642379230459625480) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 8707908145663846449220) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044522893318) (lf 3506547) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751766697) (lf 135798813253640) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330785989) (lf 7231817308207136849932) (lf 121510330785989) (lf 121510330785989)) (lf 2007219)) (node (node (lf 85232590831888008332066826) (lf 878307491728326696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 9932529684) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 127552879132686) (lf 1826911) (lf 1826911)) (lf 70926889492541)) (node (node (lf 15100797081) (lf 92369446043676) (lf 15100797081) (lf 15100797081)) (node (lf 12953575599) (lf 1112510067527876678) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 8560181047596826542106) (lf 15638241477) (lf 15638241477)) (lf 1157564759124410592))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 12684992653) (lf 1144000075715706908) (lf 12684992653) (lf 12684992653)) (node (lf 12175328519692063621130) (lf 8191147077034557440008) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788191944845590572) (lf 122060555403356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46730922074131) (lf 3211649) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716799950966136882) (lf 12013600776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104419007622332438) (lf 9445615748240659480588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566517)) (node (node (lf 33537051025421) (lf 1135014320561684532) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 10335182874) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 6493947549655459119124) (lf 140202833862815) (lf 140202833862815)) (lf 139104127525053)) (node (node (lf 15369314437) (lf 105564659515436) (lf 15369314437) (lf 15369314437)) (node (lf 17248559295) (lf 15839158380) (lf 17248559295) (lf 17248559295)) (node (lf 9076843046387410583718) (lf 8117450194722365145136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 1035920280788975656) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 122054918258696) (lf 1827023) (lf 1827023)) (node (lf 110620845065368920025317422) (lf 8707863122861712195676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 15436636262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 1112485874379390988) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 81373390077966) (lf 16846135515) (lf 16846135515)) (lf 974951)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 16577331248) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 8781496937186935144468) (lf 1843423) (lf 1843423)) (lf 9445881518900173848766)) (node (node (lf 11745419399) (lf 126455917625396) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1112518865097424988) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 107764756545596) (lf 66527500738633) (lf 66527500738633)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 136353669906516) (lf 11879653513) (lf 11879653513)) (node (lf 127008023044231) (lf 7231754255613330292744) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129196200) (lf 108864805060676) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1206988890263601156) (lf 3309933) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622121) (lf 8412724220483030745172) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 7305550241306580729868) (lf 14430134419) (lf 14430134419)) (lf 70926084186161)) (node (node (lf 1261038683667218452) (lf 1008913529384468508) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825541145) (lf 1112510063769780238) (lf 3825541145) (lf 3825541145)) (node (lf 123709890978005) (lf 7305757407988951777294) (lf 123709890978005) (lf 123709890978005)) (lf 8523833403)) (node (node (lf 10671546511) (lf 126456924340326) (lf 10671546511) (lf 10671546511)) (node (lf 9298010295745849426076) (lf 13154312260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777348) (lf 8781713109969049321492) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 70926621089857))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8559955857719852957704) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 9445795923012080205892) (lf 1941613) (lf 1941613))) (node (node (lf 113261375897743) (lf 3424633) (lf 113261375897743) (lf 113261375897743)) (node (lf 105564995961004) (lf 135802974158899) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 7305703363693911605260) (lf 121510330671253) (lf 121510330671253)) (lf 2023603)) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 990873288056397844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 8191345238716696985614) (lf 53332690001951) (lf 53332690001951)) (lf 114852565098911132447113276)) (node (node (lf 15101075613) (lf 136349911810076) (lf 15101075613) (lf 15101075613)) (node (lf 12819325087) (lf 14764703795) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 127553684439066) (lf 16443547845) (lf 16443547845)) (lf 1157563659344150720))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 15906250925) (lf 783718701655769128) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 103363220307976) (lf 1794243) (lf 1794243)) (node (lf 138554371817700) (lf 140752253354076) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 990866692798906376) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 127552744914956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 51129237020685) (lf 107214866874426) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 990876586591281178) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 8117261028144852451348) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513899808129212)) (node (node (lf 125356406571176) (lf 126455380754476) (lf 125356406571176) (lf 125356406571176)) (node (lf 12953559217) (lf 15973376110) (lf 12953559217) (lf 12953559217)) (node (lf 62129454243941) (lf 9445615768031868780592) (lf 62129454243941) (lf 62129454243941)) (lf 3244301))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 864785693971841068) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 140746616209416) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 8781713149551467921500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910023) (lf 16913031292) (lf 1677910023) (lf 1677910023)) (node (lf 1564851) (lf 9395658764) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 8781316789903305113614) (lf 14967070875) (lf 14967070875)) (lf 2023655)) (node (node (lf 12684861581) (lf 963886881576763476) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021037) (lf 12616958003) (lf 139100906021037) (lf 139100906021037)) (node (lf 2105569) (lf 8707745989688981749780) (lf 2105569) (lf 2105569)) (lf 70927023841393)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 1112519964743286878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 8117459208518689669180) (lf 66528037642281) (lf 66528037642281)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 15637749897) (lf 15033303136) (lf 15637749897) (lf 15637749897)) (node (lf 8486466154191170060422) (lf 8190984947447971807240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742819) (lf 122058944790596) (lf 7315742819) (lf 7315742819))) (node (node (lf 11543879812) (lf 3244399) (lf 11543879812) (lf 11543879812)) (node (lf 62126769446953) (lf 1035953266137808996) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995625029) (lf 6493920523659648335884) (lf 51132995625029) (lf 51132995625029)) (lf 1007667)) (node (node (lf 10268876937) (lf 1144021518205829148) (lf 10268876937) (lf 10268876937)) (node (lf 12416622761) (lf 1112519959374577678) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 8781496933888400261134) (lf 123709890928797) (lf 123709890928797)) (lf 16980598971)) (node (node (lf 87421577519247) (lf 138551552344176) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 1062957276212330564) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681093) (lf 7231970438291049119770) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002361))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 59927477723149) (lf 9371720694350722990108) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 8117261021547782684680) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 129755660517446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 1112467182413004808) (lf 434227) (lf 434227)) (node (lf 990909030104334484) (lf 8707655913298387664908) (lf 990909030104334484) (lf 990909030104334484)) (lf 1859795)) (node (node (lf 981871590655615122) (lf 878307491996762156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 1112516661242298388) (lf 12685107355) (lf 12685107355)) (node (lf 69825364451359) (lf 9445723835731228196878) (lf 69825364451359) (lf 69825364451359)) (lf 139105067049149)) (node (node (lf 1008911880251736216) (lf 109962437656616) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17114325151) (lf 14899634270) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 8560280126788628873242) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 8412616109902717845544) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 8707709954294892953608) (lf 1695823) (lf 1695823)) (node (lf 138554371768492) (lf 140752387571806) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443220149) (lf 999873892053663752) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 8560280119092047478796) (lf 1794139) (lf 1794139)) (lf 16980549861)) (node (node (lf 10537361549) (lf 900827140743299136) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311901) (lf 1153006175592538138) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8117360107336654782484) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 17248559281) (lf 17181335680) (lf 17248559281) (lf 17248559281)) (node (lf 62129454243913) (lf 127555160834096) (lf 62129454243913) (lf 62129454243913)) (lf 3162383))) (node (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403519221903) (lf 9298023806540972556346) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8781641045777941495816) (lf 16040714383) (lf 16040714383)) (lf 1076488969238724782)) (node (node (lf 10671562903) (lf 878300893584719896) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 1112511163147206668) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 7305604285601620901902) (lf 1810525) (lf 1810525)) (lf 113643749955258445950943288)) (node (node (lf 121506572181645) (lf 1144030866671910996) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472885) (lf 990895278289027123) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 120956211920916) (lf 15772459235) (lf 15772459235)) (lf 70927023808609)) (node (node (lf 57727649128457) (lf 12885819456) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404162) (lf 1112519965414375528) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205353373736) (lf 122058407919676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359011)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 136354743648356) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 78074452492296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726115) (lf 140750642741316) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124835161333661736) (lf 1144040757645934694) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327672045589) (lf 8117234002149041668108) (lf 64327672045589) (lf 64327672045589)) (lf 2023669)) (node (node (lf 828746454143238280) (lf 1116999920575774750) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 846758097833058324) (lf 12953526425) (lf 12953526425)) (node (lf 1008927827197329564) (lf 108861181181966) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16846119099)) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 13289021510) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 8707709964190497603610) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751841))) (node (node (node (lf 1613957) (lf 3293511) (lf 1613957) (lf 1613957)) (node (lf 15906250925) (lf 1008892085954936860) (lf 15906250925) (lf 15906250925)) (node (lf 745551) (lf 7231916385199915925512) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 8707854103567829532742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 846751500763291656) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 7305793435686459179020) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389599349)) (node (node (lf 1286173) (lf 878307492533633076) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 846761396367941658) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 8781695092272004923406) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224522429)) (node (node (lf 1306097771362959395) (lf 136350717116456) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 11806492703664705601592) (lf 15570722920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 8707908122574102265882) (lf 131407143526599) (lf 131407143526599)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 1008898683024703528) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 108860778528776) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 130857722298476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (node (lf 417831) (lf 1071955126732570632) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 8707908114877520871436) (lf 6241869851) (lf 6241869851)) (lf 16443547829)) (node (node (lf 103914386186389) (lf 1026927930309902400) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714816837451367415836) (lf 891809487940640816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 193522637217886) (lf 103364025614356) (lf 193522637217886) (lf 193522637217886)) (lf 141304358887647)) (node (node (lf 3154436131) (lf 11677859886) (lf 3154436131) (lf 3154436131)) (node (lf 1614019) (lf 1044956071842349148) (lf 1614019) (lf 1614019)) (node (lf 57731273269289) (lf 8191345257408394657840) (lf 57731273269289) (lf 57731273269289)) (lf 3326223))) (node (node (node (lf 7379454317793297612932) (lf 3408231) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 9298276011418640646208) (lf 16040583343) (lf 16040583343)) (node (lf 1687752) (lf 8781650052977196253192) (lf 1687752) (lf 1687752)) (lf 62129856946281)) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1112492471583473678) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 8707556835206096961550) (lf 53332555767837) (lf 53332555767837)) (lf 1153058410315284712)) (node (node (lf 17044242358287) (lf 1117015865977405536) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 1044938479656304700) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139264581) (lf 130851816718356) (lf 57731139264581) (lf 57731139264581)) (lf 70927023611969)) (node (node (lf 89464347826477860678582280) (lf 117661166649416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1026937276495052932) (lf 1153057309863182440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915977) (lf 140750105870396) (lf 136904835915977) (lf 136904835915977)) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p32459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x847bd4ff99db60a6a7fbc27d05f93fd60288ff3805e01e27f8c6f100b2134a7eec5210a3e1c5c36c8fdc86830b041d783409fdf1ca472549f593fa27d43bb89f89fdb0b041a04feb8e4e1cac69b44d18de213427f4c62d0d790d761dd835c9fcf090c1154fe58c5208a27f1c01103993f8624386bc9fbf07dc75b48a391461a727eec4a91fae1af27d4c0290b061eda038c7ab1f5219e2037c071000201ba7edc43308f53f6612e8ede9f5f0f7c28e84ad094e3f32457c0d50fc322a43f0486d915e21b23f6c7ed117220b2404c8091f5e3b4a7ebc3e50c5611527eac62d1fa13f4e1f2801c9fa318ac35e4fcf85023e627aac4e31ea93f3622a8fcb8c4e189435e46fd878e0bf437e87ae9f93074c16882fc9f8f15ac23e4fc582e23e6a7e1c01b08a93f0608480e29f7f00c408e821301053ef63af86789f771b3c3a84f9b806e3e6a7dcc3e50d793ede3148243044d3ed612e832b04593d762588f5c9f67055c04a4fb18ab614227d7c82511213d2e2b784808887110c21f8f4a9f5b106c0364fab822e01ea7d4c25d07720a6a7d3c3df086a3d8a7d2c22f1df93e8e1218efc9f2b00dc7ca4fa18aca12027cfc0511d1d1f5641287d49f3b04240354f9b8486026a42dc8bb10b53e6631486789f2f18a422a4f95848607327c9c2811f2318a41134f8f8db21d2a7c6c0b90ea53e2e02880aa9f130cac7c3c62904593e160b880949f0700840474f8188823db22a7c6f10dda153a7bfc2f10d7217127bec5bd0ced220e44183ee9ef702343e587cd117222ec3f687c5024e00240364f7982e606f27bbc27701593dd6010806c9ee70cdc09c47f191321fc27b8c24103a13dbe13682269edb3d9c0474f6b849a0aa2430c72b046e054c3228e9101210f562ab8860878f0f1c1ea82fc9ed30b0c00e4f679d22191276fc02103ee3b7a7b2c2810159201e43488069e8300a47a04f63807a12bc1fc4f61831e064c17e488f83ba39da2abc869111d154e2ab844b0aa53d7e07f84ce9e431bb41d88f208ecb1bb43b24f5d8e2e1d2a7adc17302d612e27acc06b0faf1f5c45c87c29eaf0bac173819e9eab158c290484f909e111a25fc6eb097d2306021808f0f9e01b43e3c8a90f8d1c1e3758706915722ac46048899176222275ac6eb1d693d4e1938eb4865f0ae4090832e9ea3209c46188c09e9f1bac19287009e9b13840c181269e9702cc0934f499e7e023a7a3c7d9105f22ec4174f45824e3d0e74a87ca9e833d0404644bf8c1212fa7a0c3ed1e7f1f5441288369e7b20f445487da905320a441588be9e770334164481f9186207a79cc1491a953cde0f285c69e6b164435e4f1d8dd60c9478e4f338dd6181c3804ea78dd63c72745c6b30e9921561da8676902f1b8c3608e8b0df622ac42a47f583f60b8c75387fc830b061417188170fe93cc60a98d629027054465547bf8f7e204a164c2b705913cbe37687110ec1214645e88509e5b0afc1bb83150db60b6a455c8c31155200644f8800915f22c445748b58dae1d323dec7bd11693cae15f831505b535266a481491ac13ca636d874c9103227c4404f278dd61b4479182e90e013c9637586d506361c02450c7e5021d1f063e088a10d391f9e40687e69e4715d42e3480d917a2032790c71d0ec920563e0881505c521f6461887c9e3f043c1718ea70fc93c7636787008fd31ad417e43bd904e0ef23dec7bd0fd13c6e16086ed0e3a1af278ccdcb0e4a371a196c2b906593c5e43e88c30ff93c5646188549e271c443b14f118c46089a787c16d03791f8e44c87e28ea713a409b474f8ea61a843a74f0d8de203ec24384ce9e171b643a84ee78dd63b9a550c6a10d6612e253eca7d15421dcc5514f0982da12bc28f4f07831a3c1605c81369e0700e404a4f018dba16c23cec79d07561d9277fc323044105a60b480350129220e41a85f50f731ee4441425b84b63bf601b80969df7222c418c8a910613be617a83d882ef00d40bb80949def0c8438348179162205a20ac3e108293bd637584be9de700e404b44bf864a1c1a25bc4b70d4a12fa778c6a10d6612d2777c323058603d47434eed83ca1722775c3250e093ba619387069dcf0c9c3824ee58ace155a771c1e90aea1712770c6d10dfd3b7e0478edd85323b6e3e688bb10093b6605580ad00fa01ec08183b306463a1a75bc4211d6d3b5e13686769dab0f6c2c1802507dd1ede04787cf0f6e20c41f74ed38b06190a768c5091d9f1f44766c89910bd3b2e31184549d93187422a4ec7822e0382762c4eb0d790cd619a818b02693b0e30e86509d83013c75fc2631d653af6235847e9d7713bc22a4eb98e56191a047c085011d3ade024806c9d6b1b3c3814eb3810e028a758c23d012d3abe13580ac9d5b087403e4839917220e2755c6830c853aa6171880b1d4f230c40a4ea5883e38ea751c20f00f93a8602780a29d3f085c03e4e9d88d211fa744c3b70e223a2274dc7cb1d3322e43eb4e97822a0bf274ac8b90fd93a4e3f788bb0fb13a4644788690fa53a3e23580ac9d1b113423e486f90e221ba745c48509893a2637685470f321d92743c6ef03ca0bf2742c3b10e3a0d02741c1c7003919be376866f1d0307a42e54e7f9cfe2a742f28a689cff173c2e98a6a9cfb07942e24e7b83ca180c20685c69cf303ec26742098436082417e4e778ae216da37ac6e30de9) (ReplayFast.packedGroup 6 0x42fe1f690bd907220b285dc5a10ca142e612e9054a16f0eb47f650b58b52195436c83fe81bf037c16d50b390761f3404650b18db21d32857c8390f8542b62cf8650a11b00ac84650ab885642a602b807aa14f02cc0a2812686831c7c1a050a585fa03f607e81010039428e74c80a0a1431c9434786489db3160476c509f8c66142a84ec49d005618dc31a850b10be41aa84dc23d1edd42662de8410a12f20b426f87fa9d7711cc75d50958a5e102a849c7250d1e1912848c41f07d9423e8138078a11b190c77d906aa11708f4779508980863afa843c3d703754216432887ea107178c2f2806ca1030554782507f8cfa154c2d984c1081541f626c884ea0f70554824507984ba412a094c4df025141de25586bca0eb0f5c1585073829e009c0495071807a0ffa837c1551e8141b62cd85af0d7941ae24e83f0822b0454103504980764122834c5a30ccd003674a84df024e00343fd506789be4196059812aa0c716d420450618b4620fa82fc031041e01e2819c3c520654176010808c9fe7045c7f9505b807a12bc1ff50598c523df62378f7ca0a71384451504184ce0bf27eec04301413f3e81980789f7b08d47c14fa98222046417e45bb8b2a16ec2bd4fa184ee11dc0574f4d80863aca7a2c47100ba3d927a0c0b901c53b9627284e70b361af276cc1bf0ff139de1318ea09187060c43b8009014122f630a82630cd108662de8414840f081c10c82fc917711c402e80aa9173010c3e58e991d6522c602b83e12075077e0ef81d905311fd601087f491530b047ee488387b6220a453c0511db122960428f408f6f00a43db48a3804e3d1244fc3db1f51224e11c9052911f11a47a5488588e63e8243cc4731f7921de0448f4c90e31b9c447484788ce3b9237cc6e71ced16e637385b88b6f1b9c2db43ed87b60fb21f8c3db07e10fae1ed83ea87df0f6c1f7433185720cc2262c6e909891b8e37186f88def1b8c37b46fb8dc61bea263c6e9098d1d6637287588eb71b943ad440b87ba102a096c089025904960448124825702240954129811204a2202c3dd080910261ee8408824f022409340a5810e0292163c2b7058d0b2e15b82ca813f021c04f40a7810e029a050c0870141101e1ee8406811b02140464091810a0242049c085012520ae23b8fce8fd720ac3f548259162211a3ddc8250f751fce41287f28fbf20943ef481b9176206a007c8bb001d215e438885690a721c442941bf913e06fa434c89f10f1219645e88a28c3722f430d47b3917a1eca426c8bd10ed1fde46187f6904721a441147b591521ed241ec8a910791fee45c87fa8f6322e43d8484b9172224a424c8b910c91a76453869c908f229434e461b910a186a223c84b088d211642484469037211c2234819909a111a3fdc845088d0b8e40d82e28ff3206417141bf8ff606fa3fbc7f7037d1ece3fc81be801f1ecc00747bb8f76003a3dac7b5001d1ec63d8800ea0430f6c2118583004a4082750c45d010e3a827afc03307f53d4e3758f529e6f1bbc79b4f33891e3d7a789c6ed1e253c9e1928f328bf317e47934f238dde3c8a3cec6ed0f393ba63758ee89dc31bac7704ef78dd63bda775c6eb1dd53b8e3778ee29ddb1bbc7764ed588463b5220cc3e1083110461f084108ec31bb43b047698dda1da23b1c6ed0ec5124e1f184928e0b1bac38247018dd61c0237fc6eb0dfd1d9e376876681870b0c06147038dd61c0a16dc2bf05b5171e37785c69d031bbc74045cb8dde172a2e1c6ef0b8539f63778e7c8b8b1bbc2e245c98dde172220bc3e1082d104e1f084128af70f942bd43f787be0fda1ffc3df07fd0ff61ef83fc87f70f7c1fd4e7b8de239ea73cc6f11cf1133637884cc89ab1bc426a44cf8de2133a269c6f109a53dfe1ef9040850711dc14146af8d5e3dfa7b1c3df1ec5415e2358f8aa0ab0914788505384d606240579051889a089a827c4950a3d413602e84711d5d3d16042814101663d14049504b8472089a824c2fd02320b440705047905e1f12822c23903a1410e0e686df1e55410601f84ad0b5e0ffa81fc46f08a9403e273900ea07b07bc2be81d0a07700c400e50398896147a44dc26f05f9168e434889a8b27164c2d186bca06f08e41358225044e11343168341015d40d63ab86689eef11dc7bb5023822e408a819c3d3204d40c601d81d08147013c04383dd0f8a1f6441d806b00da0284051840701e20e7c0ed87f4a05f1c5c115502d810e1f143ec806b014204240be81b4a04f014c813502b878a09d415850298062083c0e8502780aa0bf2811d02301c5409630a86688feb3dd4035830f0fe9408e00b80789e2f3c5c0fd502187de407e77d8642a03b05c480dc02d01291f2641287c881070874040c0810022020a7b7c6291edd40662b48480a02f1cac284501580923dd2809c21505f90a0e02d82830159404624484f4a01f139435e421f843e0bf240ec87305c620ac40e4fbb8f563eec3d647ef91761fba806c62b0459402e308860f0aea172a1fcc3df07f12dee3e287cd91761f325bccb7916f60bf2804c3e308a9401e1ef803f07f537ae0108fde9bd337a43928deaa00b19e41168e8585823a1244cc95d12d21ddc4b2443d805610fc21e849d0a160fb442fc85f113220ca801c4e30a3d400600b80aa9fff1c6c3b24ffd8e5619127fdc02103ee023c76d829e9ef7)) (q (ReplayFast.packedGroup 6 0x44e443bce9310ed2a062fd8f228bd700ec07280e3057e469a2f3c41b24a5178e2f385eb0be2178c53245eb8bce29ac2f58a9a8bcf17b42f985e714c5295e52b8a83150217a45454a838bca17bc5414a5794b629742f08a56a4ab1f2c047525388d211ea928c0432147428c3e5524f846a1a0c322455182fa1542926c14f243a492e7678506a49320bc87352478456089c1d6827b05f949160278408a4870a6c40288030f9a3a640478001013d040608080f700f549060169188a47f11ac23e523d8eae14fa44ec7d511393d9e7b38092a4770f3c1574407809e101a91cc467246f13bc0c68550869b419c06a834d0a1548d6395850aa14f137c85352338c4608aa918c85f0a1548be3f98862a45b0fb4915c85f0a0d48a60c480aaa44f062482b52258042010c7a680a11eea01ac1cf80ed0516076c3fa52238236488616780e0a43f0cdc115521d804e053c046521b8092101a90cc149242f00a4046521587b600a424e814f011a1f2c3e787d10ff620c4766909fa13e0fc2909c1ef1ee9484605c920f866e04ea906c4d9238d482e3b3876105ce1a843814eeb8c123baa904c1e90b891e7638885450f39481e389871508a9481600881d4850b0a14901c193015d48062188057043147fe0b8851e8f571eb43d586cf1dd547f6314904aa3f71c443cc8748a3f315ac24051f78d861bea8fac3a51fd947ce02e8471015947c638b8fed075a41528f7c77307320efa8f6c69f0d5a12ea8f5c0cd021d47a630e8652a3cf1c443b24fb189b23ec28d4c087030613848d480a09e2f1f3c3e688311e2e0fba8f2c4e323c711cc22a519787ba465a6b3c14f1acd17d62da85f50f7220fa81bc893206d478611c845309d2139c113822b04d23fb28efc3b70ed1477609f822f0125476e02080aaa3b342142db51d78a3e149426b872123ab1fec4438644a3a700dc7584f1780921f1441d806b00da10241878f16a3a3187432748019002203a8c5d18b1e09472e0fd91cb0b11473e2298650a39b056c274851ea39721343ff5077896641da8e4d0a30f85471e22391c59d9a1412783c1551e0d43f62d090fca3871bac305512b8cae1944389912aa3831ed43e751bb82b646ea8dfc475032a02aa8dec25d015d46ee0c681b8a3730f5c1595197a0c618548cb51b78042190c748808ea36b137c40d50b5816642d27d0c1951f4146ce013808ea3633a6440151af9d3246628d6c82f07d946ae30e8678a3531f7c4274f479e8e0fba8d3c0b705f920668348818a34b07bc15651a38f9201b20cdc19b0155468600b80e6a33f15d435e518389da460a8cec4ed09d646128cdc55710314666027845d0141465e41e88449f8300941f6806b092a3f0289ec4372279465613180a4914f11c402b8415114e104a8c9c02d1d613afe2318ebea323059404a518f8a42147c36c87130d79463628f886f892a0fb21d8c71d07621d8a34ec86f0d39462e1d7813aa1cf00ac873518984aa025a8c3c4f309e246162cb85a90d79460e3168454a303168c3ee517f8b4e074a8bec83107d945ee3ea8092a2f3040c2694eab8c2a3aaa8bbc0511d5d087e105821ea2eb138c765517388be1fea44dc0ab113602b28b8c31905b545be89880929fef09e47fb489b8766226a8b6c48f09a145ae0b080b9027545a63e287cd20b9459e01f84f309e241b41ff506388b6418a8b2c8530d39458e89684549e2f077478b8870a2270f848894f4182c23d028b0c06105f9110e22180a0a2bf10748a9515d81423a6c046515b9e5a07328acc5ad21f5455e2d6905aa2ab010c03551538052160c8a8d1310119453e2048f3d014145363148ebaa297089c8a4c22b03c2451e1d68286843311bc10c51458ab614128a1c5bd0c19450679f906aa27f02343f187d0a22b1b5488a48a38306228a89ec59f1ebd44be8978ea0a277099c113513988c2060c052513781c21b840714f6588ee3d9289ac56d0a4144ce04791319e7e0fba897c7d90f9a023a896c6212257187c35e51298166050443b5127839a07442d582daa24b102412e85b30ced448e3ea884ea24315f41f7511f87be115288ec5c50d6e133a88dc4f3067e04ea88cc4611e99445e0f7806ca1e71184879511586361c0a889c61d207d444623190b91d65443e2d69006a06340c416d510da1723a82075c4091e7a3a82072c0eb00260392885c24503a1442627384e91fd9441e27886bc841308241e982b0a20b0a0482a510390fe21342c451018e824026399900f20121af287fc189210143f61278211206143de87b8deaa1f7187487cc24f0ca143de5bd8f82a1eb053c24e88a4a1e7060c05050f18c4608fc85650ef848a194206fc24501bd43b674d8ea0a1d71f3404950ab806642aa874c20700f1439e24e83ec9f9f093c7e74549891a152426750e5862e1b8416d50e38e42193a870c7cb0125437e01f85ad07fd43763d787ad21b71c443b450d987621c743b44f358b3a3cd286bc6871dbd43562ba85c4a1a71134328488191021fe2868cf61015602bc02c827305f9433e055805905f9433624384cea113118c84450cb8fe2111a864c57d0ca1411e0fb842300da411c1f650c784d6415285ac4e1109e1fcc09340df807e16b41ff8623216a07540e8831701bd431626f812a9f9f00c410782ad20560acc1388fcf1d2f047474b50c38faa0232860c7cb0119) (ReplayFast.packedGroup 6 0xb549ab8fa924bd4ede0a788af915e1f3a827d2cd209e485a9dac3db11493e360b08f8c9ebf10d47af53b38ad211ea9d8c79f1ea50cd6346864281a30af415b802701a1081e0ac8334822b081c03d811500f9081e02a80531d2e081c04053ad831a4eb29d7c23b066609a411253ad89de056409b53ab8c460ccc11453a989b24932431c8630faa48729d3c41d22a13eae0178faaa663045c82f4ec1809e11749988ec0a74b00c410b93a38b4207429d0cf3f20e54e7e38186a30da2172c306539d864e1c0a9cdc5b511054e662328412a72f098c541539588da11529c9c137089602aa9c8c04320594e3e06b801c8a23144422a538d8c4619429c5c49524dd184688a8610a713093c31190baa70f05847e05385846a227a7dcc3e31f714e0e21181f723463b529c0c465084e11fa9bfc6d30dfd3f3689287c28a1f0f7c253850f1f994df6219937ca34b09748d24ed78c523b5a9bec5a7200d4dee0108deb16f64b129bcc3dd09b211643fd53778cee19d41db862726eb151c3b253738842465a9b8c57d07ed3c1e2778f06a6df10cc2cf83faa6db1364285536b88ca3b2a1a0c1330681101e20f8406a6d3118405051a3a34620da9b3c46709014d9624384cca6c7014482b8033086a48fc0d3807aa2e713648b953618842418a9afc6150cfe190a9aec4351d394c360288f768cf7119c98646758cf6113433a535b817204d29acc1550222061c982535787c2018400e5355829e053462846718ece3c841d5838c8cdb19b43388454a3fb09b48fe53538d960b226a3c6e101ba45c264bc0f1021d20a66a38149192d1cb636382c88d7f0c3435f83490e1a0efc414872ca6a31b0c163534f8f420c8475a52b18d864ac29a6c6cf0dfd4d2e0d882b28eb30ed43b347098ee61c243ac52519dea074a82ed25120b94d263688ee68cd3118c3345347876a479a9a2c70f0eb145a6010804322d201b29a1c57d22a14d062168218887f1b5421f533f86360b6a21fc31b0e0903be077843ea24b1174892443f81da02d421f80a0a67b1cf4329533b8ad6147a89fc7470ca5034689f80d0a673051465448e391c6007299bc7971d693b6e14d8edb01254cd63698ee6a66707a414353319e7a418a997cee91dea0202996c7df10d54cae25f8ee900f146c605291b105351e561dd87290f294ca601882cd04260732993c29906120a6a992c4e9241d4c8e3a286bca62f138c23393169ee713a40b38f72a6430bf47fb83330449049e19b8134816b02d40768126a423057c908531f85aa00ec0e6531da56a04aa98dc5210a3e11543a2873709523ee298cc2cd042a073298bc5610aa94c56844826326254a6e230929aa62746c414c5311806e095a987c037259d095e12b809a915322a409d530d8ace11f2334c6691d654c2e02b807ca0a3013c831423d847a4142984c043021205f4983d1c900d54c1605c908109e21d4c981d137096a038a980c01103a119a63ee85a30cd14bfe2f989baa5fb00c482252fb88ca10bc97cc05708294bde2ba85c2a5eb04242ac81baa15f00b404b4eb78092108475b90af20c54bce76e8090a5e31f643e6921c9ef30f3c7bc52ef831606ca05ec0bd030e04da976c05d04314bae0b583d107214ba610181cca5cf3b3c04852e5841e0aca971c25925c3188c90f52df8b56166435e52dd88ca10ea96dc72b0c2a3d9a2dcc1dd0b714b6601d82d503a516e62b885b8a5af04fc8a852d5866e08a27e1c4f306763f0a2a8c45d0aa14b4e3a3856b02e6195429085ab0b32403a968d2d1075a44e2968c207050d44960278e9910724494759505184d6025c008905101594b3e1238096a59b00a41f652cb884e0fda842c5710b06186484286f88aa320e474c804f080e02842608550a593012420452c78ac211f2962c235011d413e09f904e9f0308d47c052c387da4b0642f8504a57f040c26752bd8b42195a95dc42707f1430e28490c310c54ae636c84b8a56f065445d52b59e8602321e4c3c9041a0aca959d24b012147ae18291eaa5630c1c371516180be4582957c8c30f954ab60a388c2a55700e41ff52a98092107c03552a780760752252c485094940fe1f0903ea54b01742388412a13311bc84c52a381f613427e1cfc302754a8600881d2a53f00ec0e951a1805e468403c529d88ba101a94dc1831fb94a660a6808ca52f11ac055417182e2026294ac0f501854a4e3a387450b614a4628a86d90e914a3e2a383b70ecd29768368a59807e0ffa2f6c5ed14ba175452c528d849e47a2945c043239201b23f8c0b3004e1fc4095528982e60e32943ce1b1c6e107c635528581ee067a941c241044d4a067c38e850cf949fe07c80f5003949f6813801ca4f700a40474f5980863d64759527984f609fc17e503b889e40ea461ce951d3211844615139848a08aa875d13915061f6400290eaa2a300a48a8527781fe007293ac5dd140949ce2df84188fe31fc43e88092a4e31bbc376867c950f010c04f4a698da61c1252bc04f08ba029a2f8c2410721178e2f18a568bdb17bc2ec8a868baf175c2f685f114d149be0148f4907d949b6229844b24d71bbc3768672a4d3013c0218c40a4cf010c036526588a608aa931c1470121498602f8414a4bf00ec070525d816e0382823c025208d496e3468ede8f6f0f6c3db5259889e0bcc92bc0631ed1469e05981431507))) (q (q (ReplayFast.packedGroup 6 0x7523ddc0d10492188c89f87ba955f28bc4fe878514611eee0078029056a2acc5d48ba500ae415482f826704d23a5a3a0c3cf0565034655787411d461eec8628b6f01a200a41ed8087057a0aec82a825d15860f8455e8231011e1f2c3d88043157613a49b54abd967a2af427480431d96115c7b94ac387b6021c15e82bb15862d7c5d58b458086108c0fb87b10f8601b2557c2450f764f0482a80311d46188c3dd90c516de034401483db010e027415e82b505762d145578b5f09d208c404787cb0f62010481e815b03aa074405e8317040649e49684741848a188c3dd90c5013a168482a91391d8619541d68741050e0ba41029031039d488612293a48f7743145b7800f00520f6c04382bd05762da4118808f0f961ec40278043174a2b3421787baa4030f8422a50c5a18a029482a91e123fa09745e690c51d46118c01483db1ee6010c5988ac2814b003c01483db010e0af415d8acd00861ed43ed80a4a2eb118c7a650c5847e4312888c41b0905443620e9062a18b4e2406880291d464312874c057085e2c7a862c20f00620f6c82a91fd04ba099c0e88bcd21aa118c7b9804125f640f63119139056a2d14557833f25be0f8c060801c9ee7021c15e82bb0f6a1f6c7594ea380522ea61ed8087057a0aec02787b50fb644325b6c42d115d2ce688a860a915f119423f40d181a2051c5b7435b88ce159c240412588ca10bc23f40d1a42e1f2c46180d1176a003c59c8bae81a30af415c92170f963a5409584d7024a05f446187d31046021c1ed91c10086013c00782b716da2e945618ba90ac60344593811702da06dc29083b90e420d6a068c2bd0572485c3e58e950256135c092817d0fa6208c15b88af01a21254084851d0e420d6c1dc81ba967311b41f09174964b13a40ad8520957f062c7b948af80520af415b88af242d1eee3dd8aa7801e2eba3ddd2fb0dde015c232841308f6158479988b08c370e9c14341278d06199a052c0a523fa2f32052c0432221003e007812710661f8c3dd8b26801f049c4168e9504322d1c30d802f024e20dc3ea9217027e20b474c800f179a118c1f38aa704c602940be811726092a9e30d8127106e1f5490b8153027e0f6c0148087057a0aec41687b1008213dc1f380b9005e0ad408b93c5226e4c1425a818b030e1ab424490e902760cdc5ac461b824e20dc3ea921702a604fc1ed8029010e0af415d882d0f62010c0278e9504320ad455d8ac3154e2afc05c82070c351a5e10b80808a7b136429e4127824e003c5e6802907b64f3c5928b39259a106c34b4ab180ae3eaa34bc2b515622d1c7d592ef00821a5c5b04b39892a4f32598c3e126d51a5e04382bd05761a5a592d3b7164d2ae69088337047649923ddc49d277d1a6e2ad923c8d2f1ed43ed8ebe824f049c562461b80764ee2093d3cf276e003c5e6846300520f6c04382bd0576010c3da91c1164e2d1c3ed813f02a602845b7817d024d102624a93c484330524862400f810e2ae410c800f081210e42178baa88134f3c9db83db08124704020861b24022e72204c13f02a6102490080570c373eac5984409856a2abc5928b4516da3eac01780b9040e488c813400f9572196401483db010e0af415d804f08ba1ec48e087cb011e003c16fc41b1d39086655c865900520f6c04382bd05760864027845d0f6247043e5808f001e107c562400f85760f6c15e800f10761ec441687bb0d2e0b7c34d83ed07de102427e85b7109e21fc31a861a84332ae459c93cf276e0f6c04382b5164e2ac45ce8b47158a086405c8043002201848e0813f02a62dbc103922096732e742168bbc95730f6c0438ab92382010c56283db1572021c8e0804f1d3a10bc5ce4b1f80623a8a55cd3b7010e04fc0a98ab9083610742118b27163e3eac5624b1fa79e00a41ed82bd0576005c00880410f6220b458f83f1092a03a40718319022e005c15a8ac3154e2aec55f820722c12c7e01483db057a0aec02087b10f96023c117857d163e2afc16a9204963f005c9e782b500ae01540298aaf168a2db410390489573054c09f93b700520f6c04382bd05764f1c55c903d002e004402087b1105a4f541f64ab987b6021c15e82bb164a2c7c59c83ef105a1ec40218ab927af10bc74e4b398afa160c59c93cb8c3a096432853c788d200a41ed8087057a0aec027845d0f621ed4007882d0fb620ec1f68ea1081213f412e85b3108a184c33b503d82a604fc9e7802907b6021c15e82bb27964f1c01d93d71576010c3d887cb0f8620b4047806d07de08bc81e53d78172054c09f802907b6021c15e82b505764d5c9ea92cd105a1ec40218aa7157e0b541038fa901c14f5624a80e905aa2dba9e3c02907b6021c15e82bb15862d1402180b90f621f0c41693c6a79700bc9e98b4516da02e408b93caa7a710bc7d54219973a08645de53d190ea16229e7c14924323d0c86252ef805e3eac08b8155022a40cc97753cda78a2d1a9e5c2d501c14f2613692d4a78f00ec7e053c5805e045c83750c5857a0ae486251c1857a0aec01491c1242d215642a8672a69710e4041821d2696120a9e1c82d07dd4f06232842f1f8d4ef62ba93bca77f0af415b8027029e03529dec5fd1cf948868b08fa92441049e05c8126a77702e409d8f05075e00bc08b80bd21d14ede01482bd056e487424e93b6a28300a48a0921ca773) (ReplayFast.packedGroup 6 0x4e6e2c1939aa43f00a42c1921ea73700a433f841d273548d624e84d9246950d60b98520a86705b42925431829e1c947b35015883e40529f3d3e700d54f4622c89ee8fef15cc3fb93d0a85f07dc75b542d83d2172276ecedd258950ae0b98524801300243f7812ca85318b411354278312505aa12c31505f9508e2be87b69d3f00c474f5421a83a20b29c9d3931f65507e42c850aa83b117c4f7516584664592a0dc0bb096950660b69048a82f2d7c19b813982b2114c09c54158d0618548738efb2741206630a8818a827503491790a687ab0f543245411890e038a9c9c011002606240ab9392a81f02ac00b80e1062a06caa06c4df093a0514283540b85a20392a04d01d1c95154e37886ed0aa5501e119872b0c91087e10f8e970101501611790b6a5030a049408f92a8071cac0a58508a8033a147c353ff8f363c4a9fec39104460e2a3dac031023a1ed29fdc3a707b14fe627091968c8f0fbc77d8646a7ef02dc00e53f58c2a45ca9f9c7210a4904ae195812aa7e3185422d87faa7df185422d881aa7db27dc51593eb87561d9a940c241250145962be8ab2894b12148b284a4a7d3185432253e7818e1ec2881c571220616da9f2c2d103a54f8e168929ea7ab090416681d499bf07dc66f428b88b60a2a08dc11b27a90a2e2da828aa0d30dfc0e9428b8b061a0c30a83ef1566220c41a828b20d14f862ab8648a16b185404490b4a7bf0afc0e953dd816e497a9edc21304060bf20afc15f02754f6607b82fca7ab0b4492f53cf875e0e2a9e6c83920c54f1e00e80b71fed4efe08980b7020d4ee6120931ea76f09047c953ab8c2a2aca3d4c3cd0f514c16018821326094e96120927296d311c45b453a184663ff29c6c3e90a154dae553801ca6a30d0411653458aae42828eac6150d064752809c20520254c7619b824104494c1616881cc93df02244f752eb866e0e32970c5a50d7945ae274916aa4cb01440188f68a48b014402e843aa457073c79682b2a3b70afc0ea51178082445c98051059d0210b42e250d18052052486890f99d9e024a0cdc0590335434626f81490a11400616a816b1feb0f3c1c84c3988a6194a5f4c03b03aa0afc16890d105f22e9602d889a96ef017445d818f11352da637786f116b3017420c4b57893a48ac8734b5381263cfc1f64b4f89be136461c47eda1ce1fb48534b3f879e0f5c6ff4b3d976212745944b2f822e3fd258ec25325dd2c6e9d090e6955b188c87c4aab84a644fa4f7c4e10ff527b6024910c93d7083492c49e9857e0b041c748a785860b0409d42b59f720072052c245014a0ad458247bb89d248423a9c15b031240043a947b5842601e215ac46b23f21eec235926513d24e342be82b516a6229c3da93cf02a62cfa3dacb77028e2d3a15ac2bd056a0aec01483db010a0624055801700821ed48e087cf027e023c09b8135046213c438f8aad25bd27a61ed808516b22da459e81530312476c8e047bb88d60af415c82bb00520f6c04289e90ad61d1c0b98fc70a4a148420d84950912114c26b84e909ce0fb432a882d1d2a1ec402080ab02fa04b43dd49e9963a15f49708b5313d2229e8a8841b0846107445393cf168d27a658e926508d62aac97085ab16a6173431182b7027e27b416a910513d61cf44f4869116ad27ae15b92eb13d62d5a4f6cb1b165d27ae1c7839113da235c1d283cb08aa1c0438f89eb0ec61db44f74b1d88d60af415c802925c2188c32a8b1d08aa135c9398b1b169e4c74597cb4f02822cba5abcbe9279e2d5a58ec2b9056e235c1b588d895570ad45558b3d163a05640c480b90156081c008805b248a3ea41e581b2914f0ad456688a717494bbe3a38656914f00c445351078172057c01d82d501d14316279910696a72d4c9e790c496a716845a950b7845642dc11352e983aa2d1432a52db889e007258dd3cf276e2c6a58ecb1d276e2da259ecb3d279e2da2968c6230ca94a662298654a4e700ec16a81d4a4cb02948638b04a4c711d40ca80ae95131d5c5445259859a073a922c2fd219e016405b84490039433e7b090cea4471bc408182fc825f0e240978390a3871bbc8e1503588be40d290fc41d07dd47de2da91f18d0a1d5c54f51a988d610e423f513988d645da87ac757145543162d08bdca1770554982509d846e4b6a835c46123510036044800c8ce33cbc33846bf8f0a1afa451c4e111451fc60a087f0a0cf111484e48bd8d0622f2430c08510c13ab621c8eac880f1174203503d80564a622f6c23724c5175e2eb85eca0630bc492c501f849e42ea7b9c3db21e906fe15d81be8fef0aec3fb47b385761eca799c02b20d53c9e12493aa9d470c1c9a8470980624ba21ccc3990e112eae22e924497530e749a245b98ba616e25afc241243d2d161b591f095870c1c8fb428588ee0a1255ec14520cd21c62e988709567407c1f74aa98c4644e22ddc6250b752a9e3788f3281a31b4479340bf889a194a052c0d1001e00a43118249017e2a9c052913f07b6021c15e82bb16d22f745a28acc814b02fc06882490c4644fc0524aa781a209243118aa70e8e168432a40bf81a20924311913f017d1eee15a8aa925bd02fe3dd80d10492188c007809d056a2acc7518ba500ae00c482a913911624ca419980bf26664bea05fc62322720ce482a824908de49e407f80bf24e64b7c55dc6bd05ae)) (q (ReplayFast.packedGroup 6 0xb0416a816b28b62c5c106820106664f72a3ccb11162634549dc816b05aa4ebc106820127bb3ea49ee82fca8e71a2c39386489e633cc46c1546d9b160534705546b8ad61484a20c13f22a50aae02191551eea04240f782ab03654c1e0219306a7171bb433a522598aa054c63951ad8ad605b42904f5da0ce19027a3c46923f135d63e287d9244918460c88f5d1aea18426c8c495235a40b26bac22f269608dc317821115be0ab46ff825d1aea1d3c8fe8d911bfa00a4340846314523d3431f8f469b23316462886811b0f1c945144d758ad647e422b844b189e3d3482787d898670afc1608386967305340a98d86940f112c23f46119eba17340c88211140e30cca3a8d7518de3e0c3e58839167218442d9842d175638ea6bacc6f1f0649bc3e58d751b223a642318f179e9a097411c82ac9aeb0a24014856b23f2112c232943f28e61c8430a86470afa08e49154c3384221734144865908d247e48eb8c3318de3e0c78b8b390b7a38ea619c6590b9a30cc7c187b71e2e15f46ba9143885a450a6bad4411ae930cea358c32a3af10e474e4a0784222b7c7ae8191051218bc8fe947523ae4e2c3a78a070d0251da503cdfd0b9a1c9c6368f83140e3c5c2168e38a7174e2ca1d51d7a3fa084456f82890c5e475c3a7946d28ef08e44e8546d8d0251b2a3ac2392695475e2e6856b23f2120c22b844b08ca10e4a1f872128e621be014808507b61a0430a86451ece222c09f883110de475aa39cc6d1f063c5c71c547182aa4d64a37c0b9209151b62e6946d28de3e0c78b87b70c7237b42168a06a8df314458d8c26a8db1734393946d1f063c5c503842d288235c2a36cc2928d72c6c6325469847208aa78bc0291e2d15462718550a8cf1a04a32c61528bd3d761088adf1eba08dc6885461822e020aa2fc727029a3d9aa26c23926013d761088adf032218bc0148f5d289a024c3e985571a5a339c68887271636348c8fc84691a56517634093e8a89b0f9c09f944d0ad647e4a27c44b2072148436c874b0d6612eaa26d44d19ca2c6c689544d829a054c6744f5d84222b7c0c8862f00523444a2688370faa024c09f814702a633e469184e922d615aca1d8f5d0a4151360c8821115be34b46888727005202141ed83ed092a50ec691815301261f2c3e88ecd1f6234942b38f07090633e421684df1a3e4fc48fe8d2aa89315f4822543b8ad647e40b69038a7571a049d553c3829a024a78bc45d1e2d18460148f4907de50ec2be8610a6933e0c5bd9154a53f0f3c1268f4d04ba0aa2899c2651f052ce63db857d16724a7a570c727028e3d9a56fc3cf289d0f262be913283230f240c847f58dd61bb43d646318d5616c2280c17d014d10f6994945087930f5ca26409f8a0208bc15982af03de097404f426588c6010c3e587cf1d321f1c0508eb304ca01aa0c8d463213e0644318858307ae00a41f78835105a155c3dc8e950ade10f41e4822f046e0acc15787f503de083410093c323fa2b8456f8c5904d20bf49b38ed318fe05640b58c3b225230c2769d46503790f262b7802907de20dc3ea83d71f06024c839813f0292054c0de83c90c8e47f430a8c3118b22ae461d43c98e420f249a487ae887b15bc2c1802907de20d43dc855707ae0f9c769822f05661fd40f791fd278610f463b4ed3a8aa15bc2c1802907de20dc3ea88350aae0f5c1f38f83012604fc0de91fd1da61854a2f8c769da7160c76986470cfe1c84a248c768feb160c01483ef106e1f244168e99008601ac8a9806d021204fc0f781b705571fd41555449a8ba1492318d4630c6208dc11783d7005202141f383db0ade0acc15781ef04ba027c62a843d23fa31cc642861526ce31ec8b9882d07de439c2be93a5185d027e02191691eea04fc3e181b91d32027a318d4630c612a3e16283888c630f5c2b78c690a0300a47c180430f961f3c74c87c700d601b408481ef28910f2639085030a021ebc99a8a8e832347f4a3180290322160c1f788350f72518411783d7056607bc2b783c90c2618c42fb86f304561eb49b390d887930f5ca3181910b0600a41f788350aae1ee48fe9461045e0acc0f7856f079234aaa32c0f703714f0e30a83c98cfe17dc32086f30e421eba0c8d09f28c6518411b822f07ae00a404283e707b62c445898d150ade47f41e493af056634fc100861505fa4d9c69c843d1a6206448b993c2887b517ca2a41918c2a08dc68a822f010a0f6c2be863f24e633ac873814f087a20b43fd917309be34e467e8191282d518e20d9454a8c3227ca304d018c26185468b8b5f1a01408630a867f2041518684f8d26a8bf4b7480c545da66a1ebaa2dd3b91a2d5166862813ca8af0634a0b54558ade120aa29c43909053c3e08b8f0ea8a33a5c847544f849a0aca84ec1532139513611c92e4a89708ec157544983760ac43fac17d04ba2a1a132c0ed073e09943fa504f8f9a20bc827509f87ae427aa23c2110565027e0be809ea13f084484f54458892120284fc23905654236014814f093a423484f9072a8870174209509f888a1f4476687cf1062427aa20cb1b1c6150fe014851d0a42125409f8b528dcb1b943738664a87b13a40b385209ce3107472d4d919b2212747384ba796d22e9a7f4c22d201a3fa2a08d411099d50ee01483ef0afa4a7a870c141283a4382a1cc57d274950de30a867f1da5) (q (ReplayFast.packedGroup 6 0x1aac2b58ed305f904ae1e78123845e511a06ac36b0455003e007889f001e048c30880d51e8e35ec58d8e4881ab035400781230c220644014812b1cba18dc3d9857d0c8e1a0472d4647851200a432387130fff083c97e47b380520fbc9d5883728da45ea389cc5528ca3212323c029010a0f6c0218f8326921edc93787cb018e04342c080cb0f6245a40ec87b30ffe07ea31bc0291b16358c23186810e4e42744378d82825735046758d3f28ce345206ac00f113e09341e7800f0246184431783e7275e0354589843d025604fc0b9864722d207bc56f412b87ce18bc308824d0052003c06a93af079e2c4c21e8123025618dc323cc2f163631ca31bcf830f961f3c74c87c7055504ae1f3862f0c220934014800f23fa03549d783cf162610f4091856b0c6e04ac7bc872113d604242be93490c8e185464240d5a3fa093400781230c22064401483db1a8233ac69f8b1b0c2a4eac3408d310afa05cc4f5884501263d9c67787ca801f048c308819101aa003c389944123fa08dc6ff862f0c62454c59a8d671c092cd6014858307de20d42ab93dd15a31c946fa4713846e08bc144802917022df48fe8e0b0e2604fc1328c55151f00c41079029039a1b7c79592e48e27358c31786311ee63802318d1e10ad651ec28f86d90e961c4c38b9468801f003ca2083e70c5e184411793af0322048c06a800f079e2c4c21e80290b060fbc41b87c9105a3a6441a855705562a3c568443d8062083c81481cd057e0b5c318843c95a347f42c1822f010a0f6c5688c77191230c43458b1695a30f3c58993af0c2a118c9ee87fb0e4227a47fa838d059a0cdc568872509be30f2568cad1186e0bf4a0e8ed30ace31c2547c3cf16264ebc8fe861107ce15ac31b8ed30e422a3c018820f20524ca40e69293057e1aac17e4a8f8b0600a41f788350aae4f74636400f879e035411781230c22064401491fd275e003c1f7882f16262a3c73a8bff17f62fe45fe8463087a35d4643443d8062083c21e4a8f8c22048c06a800f25ae08bc1e78611024603545898029001e0fbc41b87c9105a3a6441a8557275e47f41558a8f166a51f49728c84966b1c8439289e91fea31cc5f182cd0062083ca284a8f8ad618dc7bc872128fa2fdc5fa8e971909003e8fe822f051215f44f59029151e04fc0b9800e9667425c8734a8f845e0f3c58993af23fa0a240958a8f001f003c6c58f731cd9003e01484631666003c014808d1ee61f346178b351ae92cce6398be117ba0996132808c951f2f7c7b9814916662cdc6a88a8f05f92f7e6c18bdf17c6050417e8db7151f061ca0b412b879e15ac769811f1ef1035611b81230c22064401480d519ca34546ff85830d1647f41f78d17106a18542ab8641162e1c8468991e128d503561178123032200a41e78def0b060fbc41a882d1066155c74a87e3025633c48fe8d4527ba1c84680813f02e6056469b8d03093a02cc55e80d506562a3a680c3cf071a18dc19583371a6e2af46814b178e4a053c7ae4637879e15ac0dc838d287a0ebc58b412b9bde1a2c014858307de20b474a88350aae08dc117812307b604ac31b8725288233ba265d16109961062677c721275e47f41e78ff5071a27a41668337162e2c4c5878d3519f60bf4a0e8ed30ace34ba58bc56b1da606e47aa819e825747f432093dd088a184c6808cef28d20504059812a96270804588c267055121169d78b13162204fc0a781411a6233f498e84e9017a4102091c6110322048c58b889f23fa2112460c20f26024cc2422c7b720be0a24014857d108a39d45fc8bfd2266321c107944d266121162be8029010a0f6c46087210c661c9c3928e0b1c02118c0b6856b28f650cc26b849522fa2112460c03b047200a40e8902903de46b44608c84a35b00a430a846328ba1a044488f670faa3e0c912886f8ad621ba82fd4231eeb09349394b17824606440148b171bde160c1f788350aae50dc8fe8f74a05b1c84a3d4f759a2e51cc6a24def8c22349a5c3c15313612c5e091861100520d0c1e7824d02d60b547fa83870e4251e42c186470c2a2c5a091c611032208bc11b945b28fe37fc8d691fd02452e16819905e824737fca41944107a60f14014858307de20d42ab882d007602141ed81231bde2e145c38c59022e083c8474defa7ba1c846f74123878a00a42c183ef106e1f2441a8557105e20b401d862f010a0f9c1ed80431eea454c0f78123170a2e1c0e681d105b216c43588577216e412c05c935904ce4122091c0431d32185423193dd0ff640b4050872509ae06a42b581232102366aa41c0290b060fbc41b87c9105a20d42ab8dff07b6510474c80850556520c6f792e518b137be41c861508c64f743fd872509ae51ec62890e920a237baa41c62f0e421d3c9ee856b1e1e31628d6c237005202141ed91fd1c1618542318681290615f41f78835105a155c3fd864109ae1c8439291ad1c01520e5be8b81045e00ec042902903a231540f78d7522d24a2c40d817d0246135c8408d9ca90300ec10781cca8ff064430883cf045e05ac16a838705823fd438b862f07ce2b7c1578201075a4e9436b85b10e921aac2b58fa91ef151f630a86810c81516e11b945b1a2151ee2b58520a8b700a4308823728f2160c1f788350aae08bc1e7816b05aa3fd41c3872127ba2c5e8fe8b16a7bb185433f8640962f) (ReplayFast.packedGroup 6 0x48c67291f30322398c21d9454832311ac05781931d1e016402d92630c2230046018209219d048e0918195001e18bc014826f19ca498c5f0846b1d1e02bc02d819311360644106886f0f7215bc12687f523f2433c35a91df1f7506460c8800e91370f5c1e9886f97f62ffc7b0461187ae51542b782b10c124372137c6150b0619fc5594123832a003c117826f19ca11ac74787b9015e016c02c8c011806064c091820d05f909be11b822f032a003c01483db0c2a33948f9926304de11ac05781890f7237fc09581ef0c22160c9cd83ef1b5250847214611845e1ee431786108f730f5c15745f788be4fe2137cb3f04220aa20cac00f17c206541378277261a17da137c00f08d645dc007819517c217dc20d8bdd04de11ac95b88bb00ba510c20a818f223917de8f98bdc832b003c2359177001e2f841f3819504ee47cc2a9c43b1d39065600780290bee06542a985830d162b7a2a9c00f08d62f845fa8bf719ca13f674780af00b63d84106819083370554a3741958bee003c2358be10052185434093ab0b06065474791f324c602bc00b805b00b206240c9819b049a13f4393909d15c2369c6db845b10dd13f601493ab0b0618541ed8b8314f62dfca0c84fc83371dac00785f7032a498c23580af03261d9c747805b002247cc01493ab0b0615f45f083e72602476c10690cf17da1d5c21d8a70832b00a49d585830afa1a04007846b17c21dac31783db04e62cdc0ca8767033609348fc84fd0e9e1c9c84e8aa50eae39920cdc25d0d02021444d80ab0312066c2a9872717d21ee244dc76b260248141528f2514de29d43bc8a728337097430a80850312063c054855317d2066c53d45538d0218545d68bed16aa40d427093ef1129066e4f583cf17d2226c3dc82bf05821c841c4419584e609bc23591bf032a159c00885530336083415091db219d2cde12e80292756160c2be86810c2a003c2358be107b64adc45d8189166e09348fc84fd213a2b846db44fd80524eac2c18e071c02117c27e4b37917606245b492b70c2a2fa43dc8721166e1c9c53d4b3796d20f3c4f58b77057e0b041c44a7b9c0e36748708d628f731a0430a945d1ece221c42590351b1205046de45f797c21dac007862f045e17dc3458a7a8bef08bc007846b17c21dac317802907ce29ec2c183ef106a155c3dc826b1d1e498c057805b00b2064c3b3862f209617dc309864094f709ac30845f7a06e412c0918225079e18ac0f7820d058217dc990876d0f0a1a7c2d88a7a8c2311ac057818902fa3a3c02c805b00220f9c81b86112096048c11284530c56083416093210d3e2cdc5aa85b10fda07545f1836b0ad650d2672c26b001d321e390943e990b09344f5488b98ce107c71944fd8e4a00a404283db0c2a1a04a2e8f67110e222c3fd883109fa0fb2639cc65083e38c25f0c2110c6e003a0cdc46b237e06542b392630336004402d930104e64f7c0e982fd05460c640dd4adf95662ac6309826b209518de56f9036832340dc095c3cf1ed5048e81b83cf04d60aa2007c191001e048c0958be10c6e3d1c7278ab1187a160c72e4ab198e6106c72e841d1b022ac471d463797c204ac0c88e630c6e19fc72e46378322003c0958be118e6398c091841b005218dc84e8dff049a083c58f80812602045c2be908d1b0131ce72e842318dd2f86007841b1d3a2f82629cea518dd2f86007841b0906159c0958123032218dc5f0947518dd30f68398f3f1e652f8604283db1a5a395c7318f8308c6136430a91228c6f003c20d84830ad604ac0c88e4e825747f40958123001e30f45f0872518a618dc340868b1ce231b48748e448c6f003c091812b187a2f843928c53083600a431b820f21d2020408b8c730b0610748468d7098e7396c6bd8615286118de392802918da18dc30a94311ece05246148f071869314e2118e5b1f063a44a2e4c3d801e30c620d8bfd8ad6120a5f0cbe118ca43a45fcce49083a38c25f0c4231c912f765ee8be1083a317a5f0cc6917bb108c20f8e349703118c2308e548c6f31b431b8c66962308ec588412ba3fa003c20d84830ad618bc0c8821115be1d3c2b38a07024600a4a3a812b17ba2e02095c12b1f061c9c51487d10d023b347268b171ca92f7e2de909924c219cc42a84cf0d661d925eecc6d00521a0484e863718a52e0663b86150c5e1d3c63b8c7118a21a043ab872728be2b847b38aa5185630dc09f928f1e092df623087fa8c6f117c31b4b358e4a517258bc1531f611ece11d8f6e887b4f843e94123a3fa048c2e6822f001e106c31783e70f6600c41078b1f0ffe3efc0e6808100aa1b7c08b82db275e10f23d9c00f0246107421185830b9a08dc117841b032218bc1f38c6d189e31bc62f867f0c2211946148fc718ca3ccc77d8b16824747f409187b2908b1b7c8b847b3846e06446ff800f0836120c2b58567025734446fe8df50f6637da091c12b079e048c11783cf0c5e0f9c58993af087a31a2095c00f079e04ac091841b083e02141f38d271af6396c71a846308ca3f1c25b8e49093a053c90a89ab09be05646d747b388c218da223c4470e273b342854647810a13848659128882f015c20b46378e4a185404283db0ab613648b991c7110e0fa4a3e412b845e064431783e702561846800816b079e0b541c3871705824ee49d28b130666083436b85b10e92))))) (q (q (q (ReplayFast.packedGroup 6 0x5046cf856b1e8e13a4706851f08c63642132c00f005209941eb863086ab003c1aa8dbd1ee6392a1aac13f045e0f3c007802904ca05046d883550afa0fbc41688371d321f24155435589d202f41e78c850ad6047c0de42658ad63d1c0de81b904ca363a1a7c20d04020bf20ecc03b045e027c2e683e703b2083c460948116aa0b642d886ab170507661178bff03b2003c1d7834f18d645442be803b14de45a21a7c00f069e31d40a98c56869f003c6fd813f007608bc007802907ce054c1ac8355069e051c5f28be71b7247f405c93591cde446c2318a770afa33941f74a77817200ec0e881d504020b6483d8751078a0cf453b43af813e17341f38d2e83b300ec00783e702d60f3c80082d503b24c7c619838703de080438b83af155631ac72580b922d205246d84aab81c203a436c84b50e921ab42b787b91f520ecc0dc43af82d60f3c16a83871866003c0148adf106e1f246778add0ad606e47bc83af1f511d9e0dc826588c64c220ecc20f263d027e13281d9013e1d9a518d0e710663b343f1849d0fda02cca06817d25ea034a3b3cd7b1ee6392204fc09f187209940148bad045e188c107803125ca456c329409f84ca076461c8d6706b63d1c2b591f9089a2aac04f823f08ae00a4869857d07de4544672814d18a9027e6178d891b16027c1e283d307ae1d9c6c687571456286c3c3878d14623a9c5174d8580ae10bc9cc4b1d82e60f3c129874707222c740e287409acf07646934c3983b2359a32bc24f0cad2dfe060813a83b34e240ec46578422168491592bc8c1b195c61c8b7f0a41076600781d9043a2ffc6c284390052023c3e587cf107220c41f7857d0c1a16cc5d58b6d1c6d3616117934a83b30994007828917fe3614635802907b602149a48f8300861f2c3e7926f0f8e20c403683ef061e1b240ec8d7c9b0b003c635822f001e00a41ed82891b7a3dcc72591f90ad6115c04f8ce5079e0fbc1f68dfb029a36a20ecc1d927cd35966b28f73029a380a6b2cd6502a636126d4c08d0f9e1f1c3e586c9010a36a26dec00f1af936a6021916922aa4f9c08681d89b4f032c1f64d9d89d205cc19b928902761cdc3a280c11fa208aa461c05727a515ce0a488c2879340bc85b426584ca00a41e48aad0ae535d696e92010875154623385610aa1358e7a9934f037929d618780431e9a02840ed8a749a831b3c3a64d3d847e194a697d1f90ad6345e96e84829907094c32b874322553136014815321f22fc25f9c16b079e06f25f8c7291f612fa62b09366975b023c3e7883118c515ce0078573166e39625c2c11717092cde21c946095b7120c30785691d3a4e7c805457384ca003c014828915b62fc45f98d3d190644cc8fe8e7283b307642b991ca95b7084401d8265166d29d6076839f1e3d1b7e0078c6a84cb1b7c1328be9041e08bc53a845d1a8129d601d820f16aa4cc45c180571759099636f826514ea2fa46b1834302a608bc554862320aa0b04329826704d21c5c85b80b900760f9c9ac907b15b631345f14be98dbe349a5c1c02f13d7045c69746dfa1fa099653a8343001e00a41f3828917062fc45f98d3d23fa00ec36f8e731906118c02182651aea051c0a9882f1b7e39ac7c689eb02fa47225c1cb8314ea0d0c09f814702a60844117800f07ce00ec5aa82ad05662fa413383d70c6236e45f3947097eb2fd48a84d15807608448224b8380760844a24915096ff04fc9a14ae18ac2400a53aca7515c200bc117811726962e0c5bf820f1a5d2b8653a8ae1042237e2570ca75045e003c01483db010a2b8462a8d151c120d6c1568c4d1c0e0974700846109b23d3467287d907de206c2be86130ca12b861178d3516da2b82626c029287647e424a845719ca0fb2570c2ad04ba00a45568ae10afa0fbc4168e991a22313422e8f4d189d313662691751be529d653a820f045e1d0253ac16b1a2e3674a3c8d17045e29d2631c3ef0afa2ab253ac3cf055e30cc12e8029155a15f41f7882d106e3a643e48ea119de318c56d8a749b3b345c6b3c00f1cb1358e9a18aac9a8b09a47934d41805e00a408b82ad00f209740208eb30fb21f34417808d07da34fe09f8495204534d60078dfa9a5f01e481982b29a2f08bc108931e99cb20b441b8e990f923392680c3ef0afa4a9a677c029263e07bc9334ceb8e8e1952672d267180746947a64c018d5a12d25ffc00f1a512fee0a48c3497ef118c2708183247914ee3ab853a97eb15f43ff46df8472083c0188b550ffe073498286df0b621aac1f286b10aee42dc11380b904d249f25f6d1150e061b440e94be9847209a41564be1875619e259bd4490f6d09c61388b3696ef508c3ff4b698d4e1c0a307c6ef0dd6183a5aac2bf03990b5e10793b905ad0f0613483c105512cfe217930a85af083c01887ff275e4ca40e682bf05ae16c435586b707ca15dc8479027003a2d7c94a4b3784ea0bf2570c26d05592b7e1f7857d1ee9059e0b3932494f708ec1044a75a75e4ee410083e100764ee410682fd22c24fda539ceb50e061b4c2914a7180764f7c02c8fc894df07bc82249eb81724e1a44dc559090521be15f94248c2309b47cc4209a422114c96a41958afa4c02091c75513ea1de43bf8a18801f003c104800f19ca47cc091841b032a51546294123801e048c104cce51f3d06460ac81b2824747f40ca800f07ce) (ReplayFast.packedGroup 6 0x30e601f8c38970710745c143c184760f02589c2391625476e1ee93d0a20b07a488246bf87261afa45ec4631179462e23491da830b16640c2439d8172462a089c6cd02250cb61ce832c85a70854169516d80a64efa85fc629217d03fe07f916c81471174051528982f24c6a83fc47320fd42162c290849ef702247bd527d82aa4eea931c25925a5465e22d9196a31f114c8c7524f8e32115291ec41d037d2a0e0598145150548d638f86bca4571b6c0e945938956164a837c4e9007a12bc7c68f09034e41ba912c04f0ebe11cc075c6790ce609742d980eaa427097482c520185060a1486751e18c2a117c09351df87ba4fc28edc3df1f2d3aee239861d24d62aa412291e90ca21b5c38b83c91f723aea1cfc0571d3d0c3e1f7885f0a1106162df857a82170e7c18781db021606128e4c0bb20d9456e23b915a9b0f1d3c6c3519b8c2a466c75551bfa15e3d7c21a8033038601f28d7c469090146b633988551ffd469612190aea32b15bc929517f9de242c28bec615249d43b613190eca2f7107c89251778d6e1a8c25c5175905a20e4886515b9eca18a4140801908aa02bc1a08f86a26b12bc899c03d2575448e2169252a23b10cc7b150fd88c6465287cc43508f943d620892612199432e0da81b9063e047a3a9c46b0ea542fe11d93c889f7160c30a83db111220bc40d84fb27b9425e21c9454a11b1c94841c72b1bfd28c60158a30a0f70904115502f83620202768c49d029e492c8394e2f822e05ac0d94e2ba05e06fa6e7c14f1da241ca6e4cdc91c4e38bc3488dca9b9338ac6e4868b1b9d38ae347868d1c5541a688a80e0a0c34144830905f8cfe16d430a845b0ccd0d961b2822aa08b0a0466950439a3e10746935041a0d20742817ce37083a3962722c013002e01f2552c0cd1ad129fe1d6822a94fb29fc53e8aa51c8929fe3ba877d0ede29fa73cc6b71cf12a963c787790f0a2a92814ce4f1c3e12746c050239b8a374c24e8d54a0330a9418e93fa8ff300a43fc8092a0074c4c7595001805e42ea7e8c68921e93f262ac924c9f7729d48aa4f99815602bc00881e71f52503c8674f8f89d2058428f4f758ab248fa0afc4f302bd3dbe39d91349ed7055c80d4f5d82a248d279fc02327cd3cae27783e127293c162368ec780ae10549de807c9ceb00a41ed808509be39d2745c4350cf539d63fd87cb1c0539ce008806121aa0fea738c6150d064e82737c467258d39b62be90709003159492947038836484a15ac021012507f619086d10f4a1c0a08dc2c7100207f2089c305019a0b2a06ec4b70172046c60086bb1de200c481382b501ba044c9ed81d3003a1b747dc42b5896e02e460086bb1de244dc15a4c018d3e300235dc6bb0d4e12d2735c5ad1ebd28fe5238a450eee28fa652c55b199503de07b80f90155326665e8c99028a3292722c76d13f5187e0918a1a8af7187c2bd4e4385f20ba408f4e0da3fa37f2705c41d1d81382623590189c0f0f7c8f24e05815a0ecc055432d8e1e0cb2701c149011937ce0a38231012537c624780ff018537be23584809b7f010c9b44db98da61c0a6d4c2c118ad2ffe01f821117fd367e02e8471082904d616082c30312055409a4d9b8d4e1aec15f82c3096a03a26c8c02f1d8d363e3a3942a9b1709646c54d8d82b62fd261cc2f105ca30e46c6824f0441363615f85ad03a510a62cf842907f5362e16082bf0e8e05cc1c7407585120bc417282bf045e00fc0ea81cd0b4e0882039c07500e600726b3c59f0c9d35961248d49858248ca680c24319df0bc417782c1044a08ac314828699cb11142854c859d36485a62bc239044930ce6198b62914b093c4524c55a35e1f2a61cc2bf0b5a0752619c2c1047e48ca617c23911492ffe15f917e914b083c4524bf589d2229a1fec05d08e20f849b59442867715f424a83fc82bf02e419d815e97cb4c746af4bad8af21712169c2d30b4a073a5c1c26f286e00049e688868d571aac41f4b77817603a259dc1ef263d1fe63fc87ce95bf00840358b7b23652b76024936095570124545c45b26e529de8bd889093db3b5485e89ec94df1c94a3e4a5b8a5a1992435c17d20a51fce3f9886a89f713ec1f54897912a225c417883d07de000483148c19992107466748a580622d523fcc83107e11fa62da89ce8e7f05046cd41918312064239bc6a51d1515b61eb856d03791b7e6a4814702a6353a355c5a30cc918c638b8b451fda0dc4070457f8e7e50f2292c73726450ebe11d822686b31aa43f44355889640e47c7852085af0b5468042ab8bae2a2c54285dd14b506fe0df8b7717fe06fc04f800f18d600a404787cf10620fbc3e38043210651da132c20f0062410c3ff41f98b663b5a0f9c49d1c9507660c68567037106fe0df8bf517fe06fc0ec809f001e00a409f8dbd1ee605340a081f31c06367c9e0856b1e8e13a46f88e0d0a3e013c24a90bf20c507ce04f81bf045e17341f382d6837f076404f8bff001e31ac0148265011a1f3c3e387cb1d3245442bf857d07b608bc0078085008645a48e081ef03f207cc0e783551ee6392c014808d0f9e1f1c8aa810b07b6021445280430f964f9c8e08e951d321254117800f0ad60aac0ad81bf179236c43fc818108850aae1558f2d0a490d560149155001e2cec8fe8d8f08c629d2132c6df001e0d546b28043027e003c0148265029a)) (q (ReplayFast.packedGroup 6 0x3a643ea8ebf00024b12819cdf921d237b4597820f047209941594ebb847e4d2a597c02f165e3aec6f384351ec60fe424a910f1d1637dc6fa8f5f0afa07bc0278dfb2066083c6e05033846a1a3464c888d1bfa223c6ff4ebb9d76085c6fc4ebb841e10745ba8b711b823b049c28dfd1bf634fe2349130965f045c0178b2f1a22020403c8d3f00ae05f49c18dec9a7f045c0178081165e344403c80571bda10d485d8d991bce10e46fc841b16ea2dc469f81831bee159c0da81bb027e40cc8a98dc11bf63b0475d8dfca70710d46f38d3f822e020420d802f23321f643e6882f242e34fc96644178066105a9b9c3c90ca510560f0841504412eb69be8baca6d74df41ef803f1ee24f5452c8f5f09164c941104abb807e41b455d4bad88ca109c95d84870912122c208918b14c64d5c5d65369a77202dc9ed53678c5a0ce483d5361817600ec0bc82d5095203a281dc05120754ce623384eb08a94c562ce93390ca54ba624692dea4ab188c55485ad007e4ba28e2c0292389467634381f726291706021919c882b0b9c143406180c2170420a51c5a24a49527d7c04324ce1f5c75f488d89b24284392855b238a223228dc5170a26146c7d7450f895a143a771c03f1dc64354370848b26ad48b626b922c9f9b01247e6806ca67f10cc1fd53398e6a1af25bec08716f9269e4d389ad052e26a293bc03b278d495e15b83971d52422a8f5c3210e011e9619087a51b7142961d58ffe87670ecc852516387664f62845c6c706a60b1a3f3c6d32739044e08987e723d540563cd837707b13e8636a933e820b041493b4f4f86ee1e841ec4e91a6263cbc3294aa38a16141c3908559017d2a7e31182550132194c0b283c8951b004c09b421f8b9a19643b586850eae3cbc5468a9f0bb6177c5518f4f14d9082e105805500a6087a105c07b00fa082c74b4c3385de2e345b1cb6318662f1a617c51509692ffe20f92c896c72d8c8e98e9116c5213e30a8463109d1ae66178b628d6b44943e542ef96c630bc17746af822e083c04042ef96c60bbc5ff8bbe8ceb3a6c6df42ef85de4e0401f82f321150bbe2e68b630d721ad417882ef0d5e09dc7d091f30b8e19d444787648d5f2d8c80a9381173e2b1c01086a705ca173438286af179e16d475b8a250bde288a845c3df05e2495a80ad08b15e136a61358da89e9310e433d4ec584ba22e645c8f8289f313e48ef4e91801e2bc273fc021285d3886014826e9b23221c425905e992b008464a808e99473e0c7488eaa993f077408d4c9984c6118c8014c9596f640525d4c2bf058636425d2c03b1b352a768ef87ca948705bc78146498fa6290c2ab849527e6192254cc5a922c502fe05f848094cf015403e4a49953a289a521c0291e920fc24e1c76d1385290638d8ec49167329c66181451935214635684b8840700c41014699828a328a2c6c8b3115a21a4428858d0d32128a101c20303a1191e2308646942b00c4980807c93630bec5d248ab893a3532436cc9d2672332a197c39b065d1576436855c8deb1ddc37a486f936226cc3b689ae8deb1bd44558ba8902730dc60a814718a10c66297853114290b6e1d381e710dd035e18c80d705b51cfe0a9814716a11b7e4098a410dbe053c39f4a41902632623d3c6eb0dda1e9a51fca3f1bd237ea51fc7290e4e38822ebca3f0bae1e1c3b78a428baf29243c68a4085572a6415585d70bb617cc5334a9d8bba288a54dc5d914492a6615585d7153a177c5354a658afa2a6453248139536204c64a814b193d204e0a188129537053436f42db85b61a940614a998bd217844984a65926626542f2898894c3298473f8a9b14ca2a629a4c02126914a5e02d9296a6b30c4440b40db81b64e3a992c1e300394c8e90484189f77009423091691ee602343e787c70f963a640108fbaa0033bd49bf91a09e0b045c80044179e0a105a2b2c5651fb5189e3928fb08aeb1044209857503d61af486a84f30c4e40fa916c49d24594c6e23591f8a263188c1228aa90ca2194c2d5859907921c5c7dc86bd09e211527f2c02522623e0a075c04f08ba03aa3adc6ff1dc21b3c32746f784da3f921d0c6610eea0e8437b88ab0eb54c4e38c8760a61b125409f93b4a617127492653098052054c8b7504b83c20a1a370c03f209608e4a14862b20da297435e86e103a94bf69d2931d01854bd62138c5e94ef00a453b94369d9311dc76452d789ae477a96ac4331d3928c60a28a309fe322ec7f880aaa5a70c8453950b78c4608a2758c71f216d00d601a8eb0a58f0f841ef843a8d6f1adc35884f49a2f1c4c4464a979a2e12023d5c7ab056129962ec8a6494c70f849634a6194c22a5c53185d114cd2a5e2f485dd152d29862f785d50bc22982963c46508a9134e5ee8e18881f2a9c00e840f020a134a8cec0252705458e1ef919d22c54a9e2d690df095612cc895406b94ea01aa859c02121662eaa8c2c6790ce607a42e34f8b83123e2a853c03d230a0fea214c03d08510cb640f832c9d270ea41ec47f3a2523a4c94d453da14e1fcc29e5215810a13642309214a45f4194917940ca52b188c85b50db8916122409d50ab9c0605249574317857e0c5c17e4fef876a436a568cfef15a237ea7f7c7271fdd3fa619f8fe888571de43be8a6a882f015c2158033215601f478693bd082d4a4e019842b00ae01fa53ec75514f9) (ReplayFast.packedGroup 6 0x4ba420c843a83d3071c38a84830c9a293c3cf82ab1a9207a2527c715038e1684325864d1a9207a43ad82aa949711a419741e983d24152197d3831e4619ca0f4c5990b4248240f4832f1e451c5624185670906207c01d8037003e16b42d0864b0e4215f472485590e2a292c7128d6d149b13640a790c2949715648a08d8909b2430c0a48f3116be354238accd71942331466e84d9093a4b04799432f8c9640fc936864b065e40fc38a92de948316d4859486390c6142a40fc56b103e120a51acdff0462377240fc64d0c9616842d680310e8e35d427483c88e6b16d48f88afa839700c401b85ad0b42331c6628c0f039632b2387c031006e168466d8c1519ae072c659442b806216b42d08e1f18b638646e281cb8d22072a1bec2f50b8e2152197c01108de104c246911283971cd4325864d038e07dc52681cb0b32168436b8d49065e0df452a828d0856293c1da870e865f0d0c5288015146a4e6452a836723d6294c5358ea31016207c1978a6d07561c3e52091e6865f1c3c3bb832f14be06a45254a41802a1bb43b18a4123c54e6652683b9051a0e1c52783ad08561d8c33691e709d63c6a215ca6d0dfe10aa974c6f10e2a4ba2994c24f0b61458e02b81eb0b8d3b7634182351932098c0008edc86470c8c8b147978e221b3c3cb874a8d33432434c8cb2a06703343964f1584824ca264bcdd71a4e44e463445fb8bf64bda45bc48909691f961d483a7015d1b8e36086fa8d2b03b41cbc3971029131601a8dc080e70c8c93f8073023d0c4e189877701e2325c3f287eb1e2a22dc26286950dc5353e8b084189957353c3b38caa90db21b43b390328e5b0c1439653958a06353a9c7c0cf019623da3decac30f7a043a9c3c31506e60f629c1c67303d219e2968c5ad0ca11a4e7e985c68a7f4cb429f458fa6ce48fa2c5c58b0d26163a95fc03307f1458e0f091629e1309243294ee5a0b63c247bf8ee4a4c700a4962523fa0b64d84836522d89ce481c291520d86663ea25b9c5ad16e543b69b392de8ecf05040a78dab0ece0504013922d241a30d411a93c11b4643b420d8439086a36bc44f8da0a1db15ac91f8fc719f211a496290ed1b65483691681410ece053409f8c33186a364c0078b4d1b32368421a920ca4833a6430a87fb00163afa916c141029a04fc6d8856b0902112ca3d87471b311d9e0a090c90ece4c6c67c51898eae117c355c5b50d562b723b3c141029a1d9c6cc4f9184823e423b3c13f029a050401390c90ece15ac0218b4d169236848c48db1001e364c96282350f963a6475f8db324a6106c9164767a6fa2d345a48d991b5e483420d84271b461d9c8c48d9326f636c23b3c56b1e8e0f3c7bc87671b6548367bf803f200e0fe42cd84a7201e483289fc623049244fa916d26f01962b7a906c52528f546263a3926308a651ea8b9c6f10dde10428a2c465085a11ea74dd2c51d363afa87ad00f094e3f2c88f50c98282053c6d550339aee05246a642c9819e0b220bac17526213b1e232842f1d8d3d0e1d283a71f0d3c5e18a831d03a5383622883a5074e08b269acb2f0ca52eb61b4822a96e709649394b6f8db212d2597c7350e863ee255ec8331d9a20d42ab81510e56142c2228640954713643929144953f09e478847e385023c421a6c0b309be1274873882d10663a543f18ecd069921763118b5f24a91b8617a82e70441152e7a18abc861f194c32887210afa0c3a288c54b257d13f61b692d0882f12741ed850710b221743fd88310c26432479943d589b22df212ac72507aa189a01ac0351bf6105c6f391d3001e32ea0abc41b1d7900d620b8de709fa32ec01a924104aa357c8c48c4f0132008c00a813f06b6055c6fe84691d3a18748d791e90a22106c22a8559245a37d20abc4fd1976095404c813f006a357c20b8de707b637dc3708d11010e055c54f8df5093a45cc26c88591545055e27e8cbb04aa0264309865302ae0f22370c4fd197646240088255013211ac6f781a3015513f627e90c71a2113f6370841b082e379c04e809f16de313c2178ded09fa2cbc6fe8d5f082e379c7b98f471be92dbe370841b082e379c0148b7316de010c5d6824f1bfa3b0c2be83ef105a20dc74c87d50f9245540368f4706b637d46fb921d08c229d2370ce0d1d7a13f66888417175a379a20bc4fd189e105c7358dfa882f13f4627935d1bfa185431784351ebe00cc1fc84171bda0f7489c8d1108c612540438e8b28aa37dc6ff84830ab215ac6fa8ad1241913f65ba8b710dc2344423591fd1bfa3b8c6fc8d35107e168c6318ded1e2e37ec82f825d09f93c5e3708d1108d62dd45b891309dc710cc75e46e18dc2383269acdf915ba37b4631c4271d792eb68e98cbb175a313c8198ebb1a692eb623191d3197602745d687d9105e00a4771800f0846318c6fd4ee39bf2027c20f8b6d1bd92eb68e98cbb1e9a097482a8d348dc3474c65d846326fa37e48198c4f00421b842138ded1d6e2b740f788410fbe3c5a370d1d319764df48198c4f004237e401f83df08c619645ba8b71200e0fe49c187cb011a1b843ed883d15ba37b42328bad1dc641b48c190f48dc304fc02180a11e9a05f412e86e1094e1224255848b026e1b7a9c1d1d319764df48198c4f1bf200fc2318b7516e23a6441c8f4d15ba09746f68bad0dc14dc624a9370a69708d475588871122))) (q (q (ReplayFast.packedGroup 6 0x2d6c1248b5d88a2194a5adc8d1063a07e42288e0d15f70f6454bc36706f608aa536c4510c0e19423c1c78312b926163c2878b12fd24be22885e1a7f617841ec48e78032112405646f385420f7c70c45e1874a08b22eec2e91df112c61f283e112c23cdc493437d8a8a1332150c5cd08a21d6c1ef81f9069a23a43488b5b0b9a2d7415083e507c20df45ea8bd9165e331c2588f3714ca1bcc4af44b1932217844c2437d8b9a07e41ef834d11d21a443428dcd06fa2d7415083e507c212c4174831d0b8e239c4c8437d88a20f9422483e106f912c61ef81f916b60d34227801500360f649678b2f14da32b4650938706c60de457d81b10ad604ec0708036854333141508a97069a17345ae8cc5054217742d981f908a20f7c224892f0d2217545ad84b112ca262442a831d07b2070c536492f869a17345ae8cc5054217741ef898717122e344974b8988a2070c3294b5d88a211249358b88925f112459791308bbb24bc2ee8994854317341508b5d0642258c2ec8926998b1734228875b1989173e2e785d3126133163798a978ba2173c4ca46f3877207e41a686f3152d2d7619282a0952f0f7c1f1899517aa26243488bd916b62d7454b46f387720d341ef83e30de61e3c3bc8bd5130e26643768711171a4b7a60ac6ed17371c447dc4a558602422a258c3df07c237342da8dc283f30a24619834d182a07e45c484b114a92e261f083e50b860f7c5c48b95198a2e6a496c0151e4a1c0606881cc8bbb177449841f98962305422883df08920f84935870103f22e4c87d8cd7065d1c06228875a8543114475387010da2193a0fcc44903f21124228926b096230541f283e10542263c79b85c714ca0bc49c18cd7130d0a862588c15051230cc224845124d60f941f082a11e6e171c5329383125a262466bccc71a790a86224845124d619cc15091e9198e3b0a496c34d0f0217bc4968935198f11441f2844922021c4445a44b1982a0d3422883df089212c45ca8cc724d62e6a663c3df07c22e243778cc58b6a1a144c744b19aca12c25eacbd5132e26543c28962994332844bf89810f0225f2659c91512221e044894ca19942265c3c6899a99431e1c3c1899498f32f644cc877913293056228901e97b32f643be878f1339303e607877d0f12267a607c9990ee6265a5ecc9690eea25925ebc06712012f565ea89670f0225925eac78f0f12266a59cc34d163323ac3c088ee95f72bec3c08789122606bc4b24afb922a266c0d7878f12cd2a5e38892de94db114469a46ffa6fe1bfc367851c94d701e4963493380423d62497c5d50bb224ca150c451089219dc4c882a111cf17bc497465d91ce19744784a5f86e208aa52ac4492261294e5d681cc949f261c49685ef131128d600a809706f20252453d1692166174c8a844b188a2094c69a437783ee3eba1a6d445069a31bc1f0834d0ad6159c25888a718a60ddc1ef8015003628d40d181a701c6295251ace4f00321124055844f00362f545ec8e571a5a33547dd813f029204dc6da44b18ad60ddc0b48a5e86ef12c41bb8cd4903f3b3c28544b1892a0d341ef83e307c2387c71d8c6f009212c425b8ef1096a207c09f816b02aa28d240fc3e1069a314c01483ed106e1f2400a801b1f3a44da258cbd717b6114422784490ad612c40b99289149d12c61f0834d07be387c629849500520fb441b87d517ae2f6c228844f07ca11246ff8a53149e51ec40f84b12012024c11b8e6094a70f841a683df1c3e314c9864a3588a20f840148c5307da20dc3ea940501250dde1ef801502d23e1425b434d869a15ac1bb83df002a006466a8e1f1c9e02540b48fb3035a06bc6c08db500f6106c518434d87be387c1bb83df069a33540b4901d096d0d36224847d08360ddc227801519aa47fc04a81691f6605bc727813f1b0236d46ff802b069922a600a801926550dde1ef8e1f11520ddc1ef8a3502d612dc52a4a3586ee0f9400a801907c251140d6807b00f2106c21c8f37041e28d472e87b711d2173c47348a9889247e2453c3df1c3d0dde22780150036229c6ff8a5328f615ac4548a4f022e03841bb8f0e94a723345298d81029e393a52fc3df14ab40a446f4a5387be00541f1801b022e4c0a527c44f07be0f8c25b84bb0db251ea454c44f2675229e466881f889e0f7c00c844900360f840a6814702a622a440f8db5114e04dc0be8a4f1c4639045f58b39009e11745288ddd24fa31e420f847f013e173421d4a51805208c4851808e949f006c22781471b6a04ec453947b0ad61c5c28f86d917b63ee2454c153028e0064224922923f236ea40fc44f0892006c69b8cf11632340c2b588a88f3f092411547158c3a11a433c464b81ca506c070442b8b42333a060c2c301824b7a0f4c4cf1e56134200fc1e90c9a192c6a4801f0e7a00442328a6325d210aa0f4c5a10b5a07a4018843a8e1f010c823442b88321bbc898430f8ade37ba00fc0310b5a168400f8a968557013c88641cb89b2156c9614037a192072a00fc64d0c96207c0f48d4905561bbc01d8037002a11e422a920725be13c4436801e83973ce46b5401f838e1b5c40f801503d211e4903874d0c9a192c3a0845509ae156420d801f08561c3c18781ca8857071c36b881f002a07a423c92070e9a19342be87410836454421542ab83d200c400a80110b5a1684325847908aa) (ReplayFast.packedGroup 6 0x251c49a85b10c0a303c4cb8f1b052e254c1a2939d0de601fc625824d187d0e3e1ef8015003644544a381d3064a0e3c4c08db912ea06b448080e715490e3e1a68793132d0a5619681f907be005449c838f131607540e88f250422265c14a863b1b950e3e00a80d1222a0732196c2c503f211443a786cf0e921c5c1c2822a858b025c0fc834d12120e3c2908913058a1e2c3bf8915122e1b3c3888748858b0b144828521222a244a162c90f0a42244c1c78097121207e41ef801507c6006c16283010b1623cc070859d122a1d3c3678343097a1d248fd890b0e2e245c3668f3b120e0cb4405459d858a1484489838f012e24240fc834d07ca0f7c1f187210ee628fc48b838b1c363c6c39286d31ad60334485458b8a42244c04b8909069a4ec448a87891221148604b89090a420d321c7c09712120d341c789130a431e3c488438f812e24241a6838f121e1e4c488438f812e24241bc93b111e61454485801b002a038c1ef9115154a24121bcc34d089e0f7c00a83e300362454291878512261f9c88a86d30543038425d4097869a113ca2281af06f20eac15080970ac64b4c8f38cb2812f0a84a2281af012e07e41a683df0e9e28fc48a42a1812e51140d481af0036113c09b837911d20eac00a8095036207e41a683df071e0f6418a80e105420b2c2b191e6871f51140d7801b089e06a409b809706f23a14228822d288a06bc00d844f035204dc04b83791d0a1144151822a86f3511404b81f906f215ac3a74379a88a06bc00d844f035204dc00a80950362025c0fc834d07be0de451f8997122a267c36f877501c61e944cd4379835e113c29187a516320d964ca89990eda265a17fc6d90975025e0fc834d089e006c1e788e9012e0dcc1bc836306f604ec2c58a350543113c15081b105fe148c3d28b1885ff0a841ef82cb122a32cc48288f31e321e94347890b019a35ba150c44f07be148416589150f0e243a04bc45106ca0bfc1ef801507c6112400d809701d2162c36c91f90969025e22882a1012d0a9e5908524812f0bfc04b88e9079e0a9c0fc834d11a627a41c783df06721674347863d195a354c48a83370ecd16761ef801517323ee42d281d485ff114417f458b869a005400d80e101d206c43f38ca08793005436b922a874f114454b431f88a211241d38be0861b1b640744097802a025a153c2a7061a0d9c22883c904550c3622883c9054e0d941a68ef71942113c00d830d027604dc18f8997132a1db44cc85458a8e3c8218fcef716710c361a68ef719660f2415381f907ca0f7c00a801b063e15141b080e91e020c322a2c3c9054e0e3c16a82a687933bdc153834d089e005400d837306f20d8c1bd813b194232cc18f81b101c10c7e51a844f07be51ec165430d802a0752153c451061a0c7c80c82a7044d0c7e1a681f907be23a4a2283c91c4e1a0418f8e2887930d340fc83df11d2511434586851c5a0c7e1ef801500320f840d880790aa50c360fc83df1b9223a216eca65149d0b2e01b88b285430d9c11541f983f20b2c2ce82dd03de005400c91af1d3a06c453541f985961514150834d07be38a434481f9061a3474131893a861b239c0fccaa903f20a841ef82cb17262e5422880190892088c1868b2f24520f22186c22316b907e62ce83a705ba07bc0fc8015050e1774124830d06c20732186c4510f3d0bfe1b0822a8597114416585a10c9d0b2e16e81ef125216740fc845106f60b2c19085e0859707e42ce837b0bba0b740f7864d23860a84317834d08a20f9422483e10c160c342e591ab074e4fec9c382e505fe0c7c8808985059626344c3877513110b2e1ef83e30d96162c43d884d0f7e22b416580c50df624dc4c8c6d9097926164a189450eea252249bc97312e21dd44bb46fb819a1bec47f430d85ba07bc2ce81f907564e1c1864929802a4e8a2cec59d05ba151412289370526258a492c1211b2d248e4b3834d07c60f845ea89630bf21e1c3b7896112ba25a4201837d12b515160fc854491eb255c3028bd48b3b07e42ce8544902f2f54302896a8de72f5c4b6459d85ba0a5c4744587930a266c3c8898081ab0e0406a454587be3712186c0150b42074a16eccd7061a1b3c37582dd08a20f941ef801507c6112400d8eb5222a3d4c172832511ea2cbc8808923198e12d4492892901ce0d140668d5c861b0b7466b90550de60a84317834d08a20f941ef83e307c21674536866f076a194430591e7044607042938587061a1e443c7897d1d12151448e897901e6205c61789708b0f0f7c1f18989132a26444a889450f2615c418083450d9625fc2c3887b0f7e4d4c0628b5b12e61b6428a84bc96b7033416488ff035a244a536c34d05ba2d6c63c459d85ba2d6c1a68c7919ae1934379859d08a20f941f188759e3608aa16eccd716b61bcc1a6845107c6249c16e8a6d0b6e1bb438886511a923cd22dbcbd912c50b862018e0e85bb2d6c4938cd7069a258c16e8cf117b10b765ad8cd7124e070449f864d12be1b2c4b19055054218bc1a683e507c219bc1da89611e26479c2b886590b0e21d443e85b705ba0b8466e896519e30c9475a4cdd8a4e0f7c1f1878d12ba15144ad881712b230be36c8c2e99b726743b9899a99af41545ae82231551331e375845107ca112438b91011a8133163bc899897130edc7894b5b83f21144468831d0bc2)) (q (ReplayFast.packedGroup 6 0x6c3a783030a2a25140748973019e357204dc067027e025c0fc834d002a006c04d8bd906020c1c153871706a64a44074825713290c1e1a68097013616da180c3831131026e04b834d07ca0f8c78d8f210602026c2c389650f06259a04dc067027e07e422783df002a006c1a986d901d2147c3a7836f01364eb4165430187c60f9478d871d00ce04fc0fc83df002a006c1638e85065a0dac948874506de03a404d82ca8383025c1a681c117a90b1e227801b0276151409b42a799b61e143bc899e8383173404b834d060201fc15f86db182a2f640d38cc5057e1b6c60a8067027e025c0fc834d002a25a43bb895d054e026c0e08381124e1d3c18884f70a2a07244ac895f0dc61b042c642a7812e0d3415f86db182a25a43bb895d0036019c09f844f03f20d4c09d83df0ad60b2a0d3c1f906a6019c04b834d034e0b1c3a741a791b60afc36d8c15003604fc227813b07be00543bc838312aa145407182c70946069c490407f80ce04fc04b834d002a006c15380e90db20c1c28a807f07be25743bb8b8d17222e6c4b4430780ce04fc00a801b01d21b64164c3df07c612d2153c067012e07e41ef83e304ae24fc18386c3054e1d3c1a18ac3115a2034164899112b10a9e1a681f9012e019c17f82a712d21ddc4ae851512b2033c1ef8d6885ff0f7c5cb89630d1e30ca153c7110dda04fc22783e507be0f8c00d85251f721b644ac851f019e3a246ae813706963a144a54257869a0f7c1f187790f1e0bfc15382568a33019c09f844f00360dfc09d93ad1e41095e0fc874f00ce04fc1ef801504ae07e43a78067027e113c00d920e86ff0f7c09f801504af095c16542a780ce04fc22783df0a3e0a9c1bf8d5d06a20d1c4a4893d0ac63c821bfc13f089e0f7c00d836d1d1204dc742837f094624f4067894c89470d1c492437f9232033c48d42a7889e04fc28f83e507be0f8c00d8745054e0db43768e891e36149409b8b41123a04844a7436d92ee033c4a442a787ca0f7c1f18b23054d0c06033813f012e0d341f283df002a0f8c00d896502360c0428a8973060625140748351019e2c8c590837e86070d34033809712ca046c28a8973027e07e422783e507be0f8c00d82bf06a604ec4a8834706060db447f80cb16460dfe2928d5c86db1b6c15f813f07ca0f7c1f191710a4a4c445a18b2302822ba2181c13f002a006c18180e286a71b6c38b836b0e950c0e08d813f089e0f7c00d813b12a20d1c1638d970242069c48f42c788a20b1a180c3df07c62dbc0fc874f069a019c04b8965023604fc22783df002a006c4ca8bd923f63a2436d813701d20b14165836f01350b1e1c0822a858b04fc00a801b01d20f7c09f844f002a006c09d809505950a560678d6a80ff1e443c7897c80cf019c1638295058a025c1a6807f17aa1e3c3c8851912f901fe03382c7052a0b141a6807f0a32046e290897e80ff0cb4033c303058e0a5416281f9069a019c28c879706fe1e4c3be898280cf0db416382c5012e07e41a683e507be00541f084a30b3a074c03f86d10bf21e242d8939d131e250c47e89310b9a205c0ee830106a61b1c033811a89470c0c14a82c502da3e821b6c2c7069a11441f283e303de0db460784a303821b5443a44a3869a0b1c0f7836d181e034414a84f7058a167403f87890f16128a181c2c7069a0c0c2c585cb181d162e163834d058a0c0c2c5859d00fe1e241a1809703f20f941ef801507c2410436885f90b624e742e6881711fa250c498898f00ce0c2c3638c9e8b970344163834d058a0c0c2c5859d00fe1e2c3c4829509ee128e4a1897d130e1b2c52a851706fa20444b8897910a61214251459d802a1c040ea458b858a11442f045218f261e444ca43838706260c3bc897e87071e443bf899c86db0b1414a8519058e0d34678836c86ff26643bf897c86db24c43c9892a86071bac14a83e507c614941728eb4858f0b1400a82c706060db41c1838503a90c0e181836d812e0b1c4af896703f20d341ef83e112c62f543c3876f0c7225744b48e1306fa256c1b691150b390db600a8f2524a10c0e14a82c5012e07e41a6851912ba258c3bd878d12d21e5c4b242c7852a0b1404b81f9069a0b1c18185190dae1d2c4ae871112d21dec4b14303812e07e41a6896707be386c3938de6858f0a5427b82c5012e0d0c290838506fe0db412681c312ce24fc4a589270d8e1c3418182c70f7e22fc397809703f20d341ef83e112c6372434788f51246370a290c2c5012e114429085e1069a00540e680d117a914862288520852b0b1414a8451012e172c2c589668b970d34390809717aa0d340fc85cb07be28fc390809708a2258c3c3876f12ba25a41be895b0bba17861bf8bac8bbb025c4b181f907be00542ce8dc9049a24b40ea459d869a00542ce88f512ae18240e9459d802a248c20181d30c02258214ac2c507be0d340fc8295147e09042ce45cb87be0f8470987251c210df61f183e106f916761ef834d03f228fc228801514a60f7c1a681f9147e114400a859d01a22eb40ea459d869a1c8404b8bd4852b114414a82c50b1707e43a78521870a297a14ac295065b025c5ea834c852b0b14196807f05290b8619283df07c60f8438392a3097e18044bd896d05c2264a25ec87d0d0221c21c7c6d3096901fe0fc834d07ca0f7c00a83e300320e3c0e480d10da2) (q (ReplayFast.packedGroup 6 0xd4e1f183e1020613521a8c06508750d2e1d68aa88693078430d43478ade5112196cba91709076e17981da86130094954430787c64ce2181c3ab20290c0618d8f4e85ff094c99e42e3886a4bd203ac07505dd0486013812085c3119c2b242c780520fba162c25910b903d6122925481af03d406b42b988d648a215bc435257d0a9e246851080c311bc03042a187564ffa03fc72100fd028e01080a2852b1174912428f88de2f7a132c119281d095e01390e083ff185484241fd9b1a36720fdc027286107e602d8a7083b70bac26541d787b647020d3c60f201504de11c8264824308dca3340cf87ba4fba04dc8a51f9d025e033809591ca23741f488de80ff025403f88da812b076c2278321288a033c0d78523034e025c5b48094812f025c478409587860d0c0d7801b019e06c40d483210dd600641be810705fa075c04d88d9222a025204dc45106c6491c1d8409580360054071844f026e025448c88f7120a250409080cb2729025615c801b002a038c04a844f026e07ec04d81fd0a0623ec48d896f060a03b4396839b03f107f66558121119d07ee15c890b120623cc486839b060a03b481981f98dd23aa20d3c1af003600540d880e3012a113c0d481370ab21b7c0d341db91d60d343c088e8834f069c0d788cc834f005400c801b11c5046e1d2831506c20f6204bc34d0eaa025c1b287750ede266a04bc067069a005404b811b019e076c88a81a703fa262c1f481f912d9069e1a6811b019e1dbc04b8067002a07f40d3896b03f312fc0e941db92ea1dbc4b8411b82361dbc3b8897c8237265c3bd8980812f01fc1a689670ede258a03fc34d00fe1d54607407f869a0ee45ea807f133e0d341f283e307c2076c06886d10bf224d478d89930236265c184829703ba254c37385d906fa4e7415c839312f6240407888150ffa07fc3798605012d076e03f8067069a262c08d8997019e25d436483e912da025c25f85cd0bfe24d44c98309052e07742b881fb239612f43fe40cf87be00541f1801b0fce1b4c6dc81f906360a8203fc34d0236076c03f80cf04ae0a3c1a6878900ce0f941f08c0f12e2261c0d3837d0cde1b144b58979131e12fc37484850b9e15c488a8943056e2954405880f0f8221a43918588851f0d343c483b907ca0f8c1f080d10da217e49ce8c0f12e224c447e898f06fa3c6c36283090dce07744bc894f090a03c415c839306922054171880b10ae3cec26389430806205c79241db80fe033c1a681db051e095c607834d0f12019c228844907c24a3c15382950bf219da153c449012e17fc9bb4295834e25aa147c11b0699076e1a6811b00fe076a12bc3df07c61b4c0fc83790969076e067834d0f120f941f18911181e24ec48e81f906fa0e544b889790dd203cc12b898701a21b44498939d1e360c240ed828f11fa253c15c83490d2a0ef212bc34d0f12019c1f4896b097e24c488a830903b6495c4a141f987be0f8c28b838e80ff0d341dc807f17aa04fc00a801b03f21f9c88a80e883f304fc00a801b20d107061db937480ff0d341dc807f17a9069e4c383e912e1025e45492c680ff025c88a813f04ae01fc1ab834d0f12069c2818970834f04fc12b83b90be2358204bc097222a033e1a683b917a9025e09f834d0772025c12b8bd4812f0d343c4807f012d026e9c78941019223ea04bc971019e250a03fc3df096d019e1a683df03f2019c09f807f034e026c0e0829504ae386c04b899f0e4a35ac25b836c812f01fc1a68295054e0f7c033813f0382095c04d80970ee6251c1a882c5120203246ae838b066e0dfa162c07f052a005419382e117d90a9e033813f00fe0a540e082570136025c0fc834d07be259c49f8e1b0e4a35ac06480cf11f21f9c4ac4295852a01fc36781c10dd6019c09f844f07ca0f7c00a83e3003629cc04a82e51f72149438b813b054e1d9c65c8143194d0a9e6ae8d4b028e326a14ac07f0d9e070404d8067027e025c0fc845107be11243a787491f861c5c1c382470595070604d807f00ce04fc00a801b0381069e04d807f00ce04fc00a801b034e070607487e701c1069e04b81c1034e24fc4b3807f00ce04fc0fc834d07ca0f7c1f18257147e0e2c78d86d312b2140c14a41c180fe019c09f81f9089e1b3c3888c150e920b9453941a780fe019c09f81f9089e0f7c00a801b0136069c3f3852301d20704033813f002a026c00d807f034e1f9c074844f0a460f7c4a3897506a2033c6ae8d6b09fe2604163837e834f069c033813f00fe026c00a801b01c2095c0fc83df0383070470d4257889e0f7c1f185230da612ea0e0c06706ae0f7c28c8de8834f019c09f809b002a006c070809707be24044a380c906a235741c58f21275a3d541bf411b8236265c3c9898082371e243c5897c8137445403fc097069a2f5403f80670136069c4a883470606006c09f844f02760d341ef811b054e3a2448f81211682305418086db0589069e03f8303065a069c12b82bf0db6305203fc097069a2f5404b8965060607040fc834d05fe305436b86db12be01fc2f485d10961069e1818067027e0f7c00a801b034e03a436c8b8d18290c0e04b834d17b2258c1a6809717b233141a6809717b22652162c3df07c62dbc162430180ce04fc1f283df002a0f8c00d83030a2a14944a280e912e6033c59142a780ce04fc0fc83df002a) (ReplayFast.packedGroup 6 0x6d474981bc8f1727044e189be8f0f0edc18f45ef80522d4a0cdc03b01724d5c0cd45e593ee27e43ba89fc86230c442f785e5143d1e0e12281d48eff132496f477388a222d23b8ca7d155d0fae106916107d51d2e021846124ce1f5c7594745876e479a397c04306c51cb626f8f7a8e4f05445f84723895a43d2080c02f020245b238ec803053d1c360a787008e13052495792188e0f00ec16a816b02224972380c55b09b22d5a37dc153029233d237acf5703751bce2288f288dc71de452340dd8062045c9e281552176062c06e45019d321402041ce9701051b7e01393c28dab112c85286788da7062415e46d181964b32366c41d1ee51b2e30e85ad21dd1b1e31091308d8b108460940bb817602e427a46c38e221e643a6437988a20de43a646c1a30e0f9214fc691053d1a5652485ef15351a4e36c866f88a21d32061c491018519b624e841d2462439a32ecccb1982127464e415d82ba14b2326c2e505e208845aa463d804a468c1f7463b85ea3c8c42a46378b5a3b0a310c61d04b24b4230dcc2702a630aa0afc0b905120bbc01f824d05aa057c7e9859b2409183e61a81491025182e11b82351b810ebe1e7826b275e18dc58983af041a11348674323837206f419182ae8c1316849d24437886e169c50a4607829a13121e4c239079104ae107812a8c03054c6f345ff828e33ea2fec2d502d6497a1aec72706b9057e0af9077220d17e628c8dfa8be300c42f5c0b9003900562578015247d17a616a803b0c52090483d8f1525061c2419992790766409c9b484cb020a041a2f0d367274a472400e45dda63a32a22e8c15b1ead173e31484772501172e26f94028b6f3024a138c0c8b3b129c86f4203848a41545548203228d004e00981d28b1b492441d451f8c42147a2c5c1d506ae0c5a2b8c5711a4516262be82c68b0f094c91d4571a27231922b2c0b3074915863958ce510c115763e5921c8a9f054c5f8454d8c5221e226ac04f1d3220e475984d5233115163e680a28a63015414343098f860c22296c4b10c520e6a27ec37109f90e9602783a48a4b20b4873452389ae0f92290d40b0bd5147e27683e48a3318a45af45179ee2351c0e9451589d2100a288c623049233aa281c4e9096113fe314844e89f31dcc51540ff81fe04f2202c6e70dd2101219cc089236908a619c822889ab05f412e907e89a3114427a4015802a48b2039c01500e503f600a80fc876700541d94105802a0412266c0152649132e00a927e81b7005406d44c7802a3b22207c015081d12f600a92768977005493244b5802a19b2258c0151f2d128e00a914c88ab00547b44451802a481a227c01523c9112600a91828807005476543eb802a3a0a1f2c01508a9007600a801c87c73db427c87ca87c30ccc13e822887bf09243f143c9826e0aa21dec4e509ce4b7c94c43aba4620faa1d3c0b3074b21dc87942958c520a521d0c49d0a0d0e6e758822a87271ecc8ad438f8c464dca1b7c01506de4534742438b8dde4e2a1c1c3ab0f36479a14fc3bb053d0dfe364910286fb054c80b43798d4a13d21b7c4730c210af60aa935a85770aec15e87b083cb07942fe8f2286db316c89c8d1886c7060c230814922b90d8636e8fe086a7361497d8f5f056e4ef47869292869b00941f84347802a0ec48a68f2083d700540f5801c863f00547ff924f0ec90c4e185869511410c4650e85e9144d0c0e013876701250c066c8935e85bb0054233856108aa3f5c2a7918e85930cdc11641038a9a3ffa04bc465084e104c7398410812b00847e6407f83e635f2033c263003700a489740198ade11ea00ac347069a005403f88db11d200643c788eb0d9e3054172933680330d1c1a6801511b623a43be88f0802b019c04a807f002a006400d88df06220b246a38f2d062a0c0c46480c511e2383418083d911d61e8c47180970626040c47042c9862201fc04a88df0db2019c00a801900360b2428a88e305ba0c7c173892e85bb006c00a801900fe025446f86d90592145447184f711ae1dac3cd88f1012e157416e431f862201fc04a88df0db2019c1a683d905ca0c8460a88eb0eee23c2188c3a700fd019e1eb828900fe019c5b183110db2305418f4311812a237a16ec07f069a4ac43d088ea812b025403f83e5002a0f8c00c801b06220d341a986ed0e220eac16e88e311d20d843c686bd0d9e23aa16ec8e900fe0d4c74488cf0f3a238407983ab0622479c29387110dda02540f783e507c60d8435e86d70d9e0b749ac88ea86c3019c03f82e516c60a2414983d906f6234a1a9c311063f0d3403f88f111d21dd49a788ea862302540f7807f07ca00541f1801900361e6c3d187a111d223c447188eb0bde0c44360809707421bd446a88d905821c5c18f83c90d790c7e478801b002a0064471809711d2114422784490a9e49ac1f283e11d0219745f7409786a60d8a04ac49500fe234404b82a111e223a404a87a32889025603f834d00ce1dd44758f1d0c12181c04a409791a212542288449012e0d84339860308fd025e18f8097063a01fc228879b15f5025e03f845107ca11241f082a50cf219dc3cd8f370bfa180c04b43538a4e14b41a988e086cb00a48b743638a62233a1b0c451002a0064224801b07c24e0c349867280ff23bc1a3807e86af0bac17c82208207113c1f1844907c2133426881030aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a416e491f906a20b42ab87fb27ba135c816491d9d160d4a209c465005a015c2178f6b08250cb6196856d8ad6120ca1d84af08750cb62b58177123a15b46578aed065924760bb8cb515f20cb22b6c1770ada32c239acf6f089647e22b6c56b1e1e045c0b681770cb22fa4196856d27d61bbc39a8af6865b05b4196491b998224662b584350905225e3d5825b19951eae1f3889719921eac1f38897a03a15ac21d84828f5732c46678be90ad60f262418659199a1eac556823f19aa17ec74891f6843b230410e889720be097409583c8912f160c44b4917a326374a48acc1319a2324466686150cfe4184355825d04721d5c3dc8cd48ffb1ff49dc40db81b60732196c32d1e1d22ae1b4877b03991fd697184c486470f5c8dc87f506450876a048cd081070f3c10e8082908b00c413c8f1507651ffe5f288aa8def083c01887ff047221140e645638ac646ea041c3c11622020a00ac17900290cce11d83330ded0f2610783c891d30f3c11d88e8922749cc9de931e922344ec86a490f95ae308456981dd18591f9e74c87e680e31c84038490d892a39b2485c4ef07c924260fb890890ef21dc893490980463eba483c5bd08de426493084ce82cb05942748a8d232123460c482bd21fe055419e844b1f310996055801104c90eee1dd88d088072aa482a8403075a4422482cc9d093a332a18bc245155241548858783153e0eb418b49039c9a3dcc6bf42a9a852315c8fa82a89203051c61a48ff830642d247ec03b20aa1e0c16884bc91f7054c7dd427384e6480a47cd367274a4d8497043af875e40da47bc2370dbd1eae39d88f28ce30f5c3d541fd879e08ec0fe438da1b219c439e838c91eb1fcc7294829895e3e3a34cd06d03a118b627b86991051105601f90550b5a091420a81d0870f05641e7823b066e23a41c386db0e9218b411548f38c4634f2478c5ad20e123be25584ce91d708fc31192d087d74ebc11d93a50bc24c7c00b83ea91d3056497548e7a18e3342434c23710d1239686c88e3847e42da470c5b51511237e5af84532421132e26581068cd318a4164433b82a608c404887d30fa2155c766833a8ac31cac3e987d10aae3b3467293a08677054ca03833b0ac107760ee866891bb00c49ed807891b7137c0a4924b2431035e11882351bf5004e06b801291b33fac68948d7846a077404748d58462357a469cefb280d038e89b88b701c507763e981dd0f9520461dd881091a308c4013814d1db5233e9788e76901b49e47c846498b061922389c14f0e4a41cc0fd87d1088a1c4a315c24102e613a4a0b8337101a2d7c0fe862b0352463a466d2f9119341541a59332917f0f2c1e182fc8f2f0f6c90c84df0faa1f5a209c79708250f461e88898916718a433948ad8b060d9221ec68d0b0610f244cc117113121e61ee887889ab117426a45c3a5ee170c8bb83fe915303746d04417845e105a453c7fd2215050e0598143272d229620e90e7217a4142450cc55012122660b581bc910319fc84e46498c9249ea43ec41b1f75077640385a31d320772334c235236517b695687cb0bd90bc617982f100c61152295c6830c2a213c13186690a56285a43dc41b2515217e7ae885f21cd213e1ed884f21110e8e2089261074521e64278e768fcf21e43f346338f961f445be8ecd0c664db2428c69f10a121e645e853721f921de174828690eb45e47f8487196be21b242bcaa710ae03a22f0c03f0bc121a60a992e706f9217679181e514cd215e78680e08ccf15649d445b98c5240121d1caa72821077611a86830c2a098c231934b1dba3afc45e8e7721fa4c9c33381dd0b72012c1d1888090a71a34430484f8fbe1f5a21ec029046a10f4962484d8ea23c2c2d783fe8b3b0a24177824f1efe16b42ce912a902f16a4327480b8db6202a218d3130ec21c6c1f2439f88620e7a408c2311021204e38b88b490233fe493d46758cea3e0a3cfc7290f3d203e231818317ee4cb4053465b810a3a643fd865b1e990de61bc83e4901b05645bf480b8e2e0dac3a646e3948a1b8c51c48038c46091432947fda0aa1dee1a5904a8eef1ff43bd8a270eee28aa3feca1b14321dd450b47e388ee48023e0c44b23590d76119835c8dab114c36a460f8116183a30dd3550c35138e122838e85bb138c16e46ab88b61aaa3cec6b30fc51b9e04486e68dfb0b043ce461f9dc2187a378c4531d6110de10b843688db16849e543618de20d821cdc45307350d2617887c083b711b40ed41d7810a075a152c2a50691037e16280de8af716642bd45918b224c52374c7a70df9129637484a48fcf021c920421f8a4e087a3dec421114d0c1618287bc89fb13f47f647e38d523fa2373c3db166507fe37381fe8faf021c42747c185f226c23dfc18b28b11e960d680808f4703f40cf47a1a22a3ad410a81ce8f3f054c86146a38d461ac43a642fb85da0bec11045d5940628142ea8a0089274b6c249476d93a627543b689d68f3b1c7c24886bc8f3732a40a18c9c8f1f4c2c70f432984260b341e5811d06511e163c2879b0f121e3c516479b93f21e044fd461f9e4a3bd40e7412393ea048c30f8791145d1e365138a2b0eda28a23bdc78d0ef628ba27cc9f709f228a23ccc4231fc91de64d489af0ef226ca2f2c5e50f321e3c3be8a2e8f33289c3bc8a2a8f0b28a4513878513ed1e5e6f8801c8f27) (ReplayFast.packedGroup 6 0xec3118245155241548a583ad27720734143840303ce40e406c801c867f2aa4556881310050ab619f88b4826f093c107874125ca0ab412e81372662045c0209301010215f420d84e307de3c14280882c921f4e2469745318c460914554905522960eb42988ff292173d5c3c948778c460914554905522960eb443b42a980620e7c15448ff809e45d2128c16f04a2026234bc4390d2d0aa621780571b0a4bec59f82a900f522f6195907a8c8b39c43958d168733098c30a8683117a1914993829b23de3d441cc48f9817a432a477c5a10c4643ba468c6230892242c3e041278c2a049a2c8c4670c4609146a49131060e1642426c5cd2222027a2cac8f90b2a4e923f3c4630fcd0c4e01f884c81db03b418940db8076036a145c41d0515225e09a88d08c573634315485189be48ba254cee909511f061229294875f36a41d7479b88a61f02353c6a70f350d2617483488aeb45cc2ba45918b2219423d0c7a126991f76217867a8f5f4e9489847ab8c163e0a28bce431dfe145a3cdc69f0d4a1a842598a5c8def4dfc7708a58822b00fc21a8f5f022a0ada2aac1d121ca07521e0c20d0399059e2b783d70aaa1ee208ac5af041e020472286f7079e0f0408a86ad10a23d6c2b58167250a06e2133c12b049a099a357c6150cfe08dc7fe4267841e099c134945107a64b92277d37d007e109c04b92bb200e13242d784b8864710d4357418d8ade0c8a07fc18d09de03fa399c623155a08fc48846c58316082a331cf350ca1197e08288ee8caf51546ee45f38ade3f6a2efcc4518ea2b3c56688d68b8b15bca2a92dd0901170e5018479086217943c683cf0cdd15fe2d484b320e115563d68fef0f5d14d679e84630042300c75b4327864e42b46b38aa104a642c2111c223027903fe91b80ff0aa914ce1ee8463010e137c0a48e0321661f2c74c87fb0cc63d32295cbf3037214a6084817d00424c1a254cf2526fe0392209d2c50fa61f2c2d18e9908c622f43f390fd0eaa104c4874487846e024a1bbc02508460dda207cd85081e4bea209c17d262d0b662328427200e00fc04b92bb0b36121c26782f90b8a49820edc1db05f9074e16c81d2879315a42bf432d84c639dc8c0905e834f43a4107803108723ab434b8055034d0c9e219859f07ed03fe1d880fe855339e473e41a7834e0c9c56d42a184720aa2137cfa31996014e61880528497304c660841f1991014e7e28c9100a6092c0a18c1302da15ac32c82a1065a1cd48fc844b28f609bc6b1877719a90cb60b6856b196233449be832d19810a860b68be9054215ac1448c3323f2120ca1d844b08661254254947b15e633346648cc1079233443998412879300948fc844b28f61c840218463010e15ac32c83ed106a20b42ab8e991072477c5d5921b0a6a0f242948533014e09bc32f8a9488273cd455643c988c60f5c19181b9045e05f49f4865f014d092e0a1824b19220f242d091f9048a434a1e4cbe91826010c9be856b19623304668852b19990a86232842d1f8d09be2b5947b17120a840dc424b8ad6050c8fc848317d210cc125865704de324422b8ccd193a3304668803519521e6c1ed88fe84df195c0ad909f289d092e1e781731ef206e47699039023e47b40fe8f56828710e45fe405380a63924029824b028609bc9c08c6508463852137c24b0836014c0a18ccb0cf62f74691826f079238442108c5c8793098c0b480391de6290c7d9822f233a30ac6388c51234e30da137c0531996474c6e941438496106c0298ccb02d2406c7b5867b02de09bc1e48d311b0636dc73281431c010f260b4841317f2348c70a8687215e08bc32c8169082600b415b91bf0b86010464c83a7883607bc2f985df01024cd4512426f80a6245a125c0530496332c72491d31a4631946e98fa52339092e0298e49079242bc11781690826014c1d391930d8a35cc708802b04de092c71f46c5845e014c3628ec11a451b160298dc7112e2e0c6f143a7a03604fc32c816908263dac74591bf043a01042da8d731b4a34841d38e3c8793014c665421d9ebe10d497b8a0080a73f1410e8053199d0cb601290890fb220bc362884e80a70cb420d8f6300a60ea666084231825014e20d8f6302da15ac9e08f0f022e2ea47d588c1010206d40298ae907524f6a196c3c90ad60cb43d587dd19220cb448a8c1303ee00947d74915a26a33023eec3c919611eae3ee891515c62b946028c8f285e00943d549159d8230445768aeb03ee3ebc0128ee5197d1f766198c8b15ce32bc605905110821f7c7728ea1195a09744f69055196d0cb60b6856b27823c3c08b8ba9077206d40be83a9065a32443438117005e118c1318ec121fa46c457687dd045e201c14e81ef260a423a3d5cee519190f262b587ab079115b62c1891e87930f242b646c589ae46321e4c289065b4f04196421d843a0f24362841b0ad6304c66784211992119423d46c5999e32446098c9d121232c21e4cccf278208741e488c112350f2664893c119623b04664421d843a333c1e4841b0d8a3f1c2328cc8879315ac1e487ab88ca12021e4ccc90ad61eac5f483c88f572fa448a421d999e083c9e08659043a106ca2a8b1f265e01542e48cc90b6a4bfc512421da7820a244908cc919821eac9e0821c92434f0432c8f5f086a4bdc50085b51991247e1ed8615123e3b5216ec16d15c2)) (q (ReplayFast.packedGroup 6 0x76c1fa84ff0ba635c42348d551afa498c11a87d30f961f3c3e8855710623b34314921f1af6425c7a48f47224a36046bc8d7715460fa485045d3813a171e16f81be89ff0fd40ed91fd09fe38dc2348dd1046a167c7198f491c6a4e142c1841b187a3f1c718459f846a498c1ed88a31b46140c718814f0b3d13fe27f86290b8e394c2278f491c961b3472c45c78aca140c7258f7309b2106c44d930a8acb1d9c2b28db089ff47f42e384ff0ba6498c11a87cf1062487c7a488851c92397424e84e88ba7374c3668f491bad171e8fe85c7011616fc9318235003609742e9886d029e05343348df48ba71f3c418921f0b8e0f6c8eb8e490b3e39422dfc3db1ba6408c6ea814f0b7d171e295804f08ba00a48af915d23ae39440c185031b5d167e24e859f228116fe8a0921d0b3f1364319452b8a061d9a1fac1db234a32748fe83f5005612dc6658cb119a2241429588c1199e0fb42c1868d106a2af42ab8cbb0c52223c66a8945214221c4833452b8872515466a85218d1e28321fac3f5203a32721fad1a519a200ac23486290a0612c422784d7199232a466691d70166060c4608ccf0b060fbc4168e991d2a295c7da812c83b747f41fa93d703b6316a274c68f0e25076e2378c6b18862b2c6148ac709d2319c314844f18ca45047b9857d0b06106c63480610b7a450c42a821503b513a693187d11d9a1f2c74a9129186a140c28c8c651eba313a1fac125077b3e8c60943a78b6615ea154c7dd05510e0e2b5874704b2362c0b9942b28f647b41de4381849e243c58e8a8e86f73f544a0434f879e05ac295432fa2d242cc3e985d90ba64f82159c56b09d223e20f1c707277217840f18062812f00f4899865f012d0abe19e87be8547070c1d34275822e1a5a138d01325b109363588711230903e607c8e9c83d711a430e859f065d03e62b785670c3a11a488f879b0ad6109c219893501f224ec35191850b8e0bd48f340f98c3a11a42b585670ade447c2138433126a3b0c0f5879b086a114407c827083d742941bd824c81f3205c858901107ea02ec1c085eb03d6038407c806284e315bc2b38469084e187421989351d8610d42b59071129e24da126c6a32309041e23484510c3a49ac1448253205630cc39b8f291f5213440aa80e481373a742b58289013630cc21d8e9d0c3a11a493585ab0b32093c94686c305660d3c3398e7b016e017c08341198c3a0464761864f05460e0c38a4119836215bc2b58469007616ac32582d503921dcc8f441118ade15ac234861d022206cc08c8ec30c9e094c379869301c9046674e809b087615bc1268745251904461448c330c3a11a49358111023209c412782ae849b0a24619856f0ad61874234926b0e2a4e0c33982751f5216fc2908ef10dba1af4946824d0e6d026e30e846924d6026a4a8c45104921d324a7d1e70e8a0bdc173811f036524de49b91848c7711a430e893510050cbe197863b063d25367798f031ebe10d487c81c30f49252e447846909021e6c0d691631e6e01e24a4c7250395237622e83dd010e1fec309912486fb1cac11b84871ece1f442228ecd06f920367a383468e4711a42b587228dab10d47e34347911e0d1a12ac68b04a90d1e234862904da1b54308834704591b569c092d508d2462c1368ed70d6e1b5479b82b08e4747344a086250e451fc67c487f08a5314a40de424d879e0934383834e85af1bc441b8025008601b43e287cd05ae3e0a2fec7df0bf90b5e11782d701ad1bc601287d50f923e0c933822f1676035a36cc02500861f543e48f830f56485c036822f03de4c7c6ab85190c5917f601280430faa1f247c187ab00da08bc7c881ef263e097488c8d588bf3054c2fc449380761c1c17843c3822e18a42b5816d0a063c3c0da844f1e861e8a1b4c117007605ac38382d50bfa366c072864b002e300436c88dd07864f3c71742f184824c64406427ba7aa2032098c62900720bc41218fb71fce3e6c13d871f02621bc41b48f9503aa0d5c17d859b0b5e41b403186fd09121234249454980423ef40fb8b7b24cd104623485bd085a104433992610a9105760ba815c928f182c9848dc0928b1c94345864092870b1c498c22f1261250627483e4927f1874234926b1e6a292a49ed253084e08ec2bf861d08d249ac82d84af0b2e403c28e873b126924ee30e8ec3070a193a49cc73d1e11205e2448816926f092435144d189a20f921a7c2af056609d41a74935865e18ec8f3428f885a0a3a40bd2b9102e12e2498c57d1d8524be30e846924d60bfc1298c830f3647a436b919e8b533d7c15b85a9097124b63908dce925710bc8544929866e436a0aec24302ba3e6a493c62920f60b042f4431388a20c4a2c9c03d08664cfc2c983f8834f475c0d348ab913e146430542118422450a281c4690a0521de5549055115621da492c2490c464bec7888a7f266508ee01e936e845308ec1144923a18a298a490cf5f086a1734019885d056e0e9c4db927504390e9e2e683a7010226ec99a85db137d247e27884f325be473a318c03b08ca188c5568aa920aa44c4479826914c616ac2cc92e30dfa18c248dd06d200d245e107803b047227aa48ac24f254d244623384488ca7119c1838a9889df4df427782d88a03106c4578bdc81ab00c4311824520aa21dc3bd81cd01aa194a271c24f041e46e43a0833e81b3) (ReplayFast.packedGroup 6 0x2bc457985e8800b05240278363000a0e9215dd385009e117401483db010e08d4962926f0f6e006c3e586c90b02097c41c82bb080a4a745d584850df207fc43f8f6d0ff61c2c432447388d2187423944db928649ea24fc725271a428224cc1f705ad0e6e35a8f8286bb1174027914e866708bc1cd40bd82aa02f2147d12121f508a6308826d066608a43b241db87b641f20e5cec3116a47a2052c3d506b901861ad81cb014a018430e846924d62e346b48e1703b61fcc6d08261a5c644c20edc0a500c2096c66041cb86b6029403084690c3a316c6b48e170396330409291d7111e46bc8fc863b0ab23854761864f09b208bc49641cb84b60182065c7cb105a250c7c140a586b6072c012804300c211a430e80cb03b602945958d791e8e35dc1b18d4d07ca13c427982611aaa0a3c6b884111af6108c0fb870f1f761d2c0a9825d0ffd0a3e594861d08d249ac20f8095238a07dc11786631af509866bc84d9165211a41448481111e24bc26285590f3e36020edc1db0197072c03084690c3a12647a380cb1c8e148c0b240cb8fe60a7c24f80430c3a11a49358bb11ba636ac1f2828f04c238c4208891f1c9208bc0fb904715be032c8b4428f80ca11a430e841b084631cc00c828f1c91127e30e846924d60a245b18e9d08363dcc6d583e5049e247a130c4690c3a449413087cb105a1b4490b44998396018423491f9096e096c012806508d23334665890509b2126466484690c3a12044478b6d0ab2283466a875b0a024b0c3c08a0e84c311a430e826083970d6c0e5806108d218740ed8c29024a475c4478d711af6107431d8ec3045e4712239d1c5224a08bc41685891d85076e030825b1939072e1ad81cb1e8e076c6328c67053f13640b2c49d1ee6059492641db80c211a430e812523ae223c74e863b08363b0c1178b1b238a38c20e5c02b00c211a48fc825b0c3a304c6668905199604948eb888f118233540e5863b21c505962ac85e6819b11a430e928d126a43ea030c0611c36033403081db02ca47f46e28fbd046a1f4c40384071c321a340fb85491dbe106c12e88010c52387c14f92831bcd101e6e28fbd0f96159c20391231c1d101e239862906bf179c892416580c23e8c66040ed9f7a08d40fb868d1ff61f2c3e78edf1d321f1c12f8dbf01da01a2066c0611ad2059403081db0086008c70b8e191f4633043f98da10a06385490e814f0fa61f2c3e787d110463a643e38ecd2232189c12e8e1f06be371411a81f70d1a01a431482c9045a379c19580cc86bf51543819074819b1cac2b080cd06bd0fd629481b882cb01846b4806103b6010c70b846908c2059466087f31b42140c70a921d029e13643e5905d1d3220e488c825d0c52416416486771c1e379c2d9909510d105962348f471e96385470f8725213637143478a29261e1d3a030c35b00c235f41fa806103b605946688e53013a1fcc72c8db108463dcc0df8e4b1bb215ac8e684950e1d09460fb870f22d212548e6876682cb394c01284611cb2108c1288dd903ee499c94587c502fa060c4178db121ce05947254251911e39847a382511c9607cc56881ca87eb01846be806103b611a47a38b6d1ca6392c71b84d9093108467a38cca83f716142c0849e80c30d6c030410ba3323a848aa810b24cd01860308d7900c23d1c0ed81fb07ea003c108808b1ab63b5421186d9106d0fd61fa8d55042317046bd41fb88c2018423481db004a07ec6de8d55258a08d43e588b904ba18a47be917b1ae107ee03084691e8e35dc1fa8d55193a3d2c6c0930f0d1e361a030cf4703b601840fd8211080e45042c18e50893f1434285855f09ba136c34e44079cca003c2e08dde8423076c0fd8061080e12747b9841b0422375422291951cad111611a84e884233dcc8a0857d00ca0844445440780c23d1c72343098b8239420fdc06108d23d1c723849d03f612dc6ea8f4b088a2832130d17b061101867a381db00c21fcc90a8261001e0bc46f08d95084622aa130c06103b648542308f47001e374c11a80f31172484c2cf40619e8e076c0308261080e12748e984b7111e127c2e08e5d0e4a4c3c3a78a10893f00946eb8ddd08462522203d09b1ba60bc62e08e4884c301847a381db1996098465885c1199d0986667842304c101862348f4703b60094203849d09b201847a5848108fe156420d92c3261e4232030c1db1e8e101c26c846915e22bcc24c8cc90c5216f49a0842d00c2241c147926110aa004435286b30ade1ba417887508933107c46e852484c3217c1308035217e32a2203cfa3199509860c187ec81e7009496287cf0f8e1f2c41c8e99046a010c043845d00364664203826104be03cc01283db057620e411a841f192a3f9493784051e7e07d476c44458d1e395a1fad09b193907ee8e98ccc83b7076c0fd8c5a86bb221c4a241fb83b607ec6354331801e310a0fdc35b03b630a40ed802b1e8e3194633849d111e31bc39282df0395076e1fa8e1b23fa076c1fa84ff0bb2383c5c78b8b1ad2371470a8027046a053c96287d30f961f4431488231d323b34750825d04c2178470f868f0e2607ec3138499093e111430b86191c2e20943f888211b420cc4a2b835d1bcd17862349455083644922ecc4691c1e35a46e2804f004e3f1c962841b0f96140c74c85511b42174e8798e1689ff0fd48d28cc087eb))) (q (q (ReplayFast.packedGroup 6 0x2f041f480eb22d1038e03080b501762db40a588c308de038c0ae810f0382041c2b781c9270a106c23d41c98296018405a80bb16da230c071815d021e07040838029258a1f2c2b980cd0c523a646348bbd1782446412e82c90a4a37e20e0c029258a1f4c2ab8235189a1c94850843d0afa4e946fc415d8296018405a80bb16da230c0718029258a1f2c74c823502da15ac281888f019a041c94d868f0c9231a20a5c0b500c2230c05d800f011603145b18c4316da375c76a8423106e1b6416e85fc821f0bc463241079cba170463740bb816a018405d81691186304c2e08b6d199d038e1848c66819b30d42e08dae817702d4237806123fa057465840b580c2027423480cd01c618a405a8e0f1b4247f46e281071c3602ec62d8021021e106c21d91250f9637cc2368de6821f3f1c33d8210820f038c05a91fd1b8a383c02780cd1b42041c62d8fbd26f61f2c70c8e99080e174a083c0e3016a47f46e282351c1e03346d0862900c202740838e15029200140488e1706be1f2a05ac0e3019a11a401480b50296043c71b8ba3173e368c62f8043038210ec236913083833f1c33d81c8821f052c071810f016a033423480610cb207040e584730836107c7e3867b18ca001463341cb805231ac94386f105ae20dc42081f703e20fbc1f6837f1755070661a81c11b61052e0668061013a02ea087c0e300520334030809d0176043c6d18c5f0086072a087c0b50296038c16f8472817711a425886290176475c358871b230902d60718029019a0184062824b057608d493187d30f961f3c3e885571d323a543e38ecd057a2e8c5ce8b9f1742368c62f85c1253638d471982dd1c62052426f83a524ce4d240fa8a75016a124c08784411bda1fac849886910e6157a1d2c41b1002127c71d42bd81c60aec93187cb1d32092c31480cd009e0af487983a506bf159c234835e874b11a48bd8c66857b11a48bd8c348577092c071800f019a364c5b28b611ba2310c20f82bb1ba6052490c87bd0a890aee071800f0496310c6e8841f24d203346c98c330c5e00a41ed8061018a0b742fe84dd106e060c83583ef0c6a19d2125c0e3001e0334030809d0496368c6e8810704ea498c7188e350f9615cc21e8e330e4a221471d424b81c618a406680610cb20274125823524c61f4c3e587cf0fa2155c2f088311d9a487c08382751c9236bc72e814909be0aea125c061022e038c00780cd013a30cc6c98b67020e374c0a4824b04ea375c45685e90c15092e20d841d0102085c6eb42119c2a001470b41cb86b63d1c0e4ce3306c638c20e0c41f08e5052e07184e91bb103ae53a934881c711a40308169029633442588cc1039218746648af115e6033404e81c101d6449438d87c30176304c0128fdf199e182489840bb88d212c40178117020e475c1ad86b70176252c07141c99182475c12541c180c205a40a58cd10c3a3324027845d019a32a46608469196208441ad84ff0902137c66680eb0ab2060c87987550a7d052e03081691982332422e83db019a32a45788af315de11a40e08ccb0c5247f4658814b0496304c01285c1199e124c89285b90f8620b412e926707de0fb475081f1092e1f643ed8339107a07fc5d5414b80c205a48fe8cb1019a32a40e08ccb09be18bc6648cc1022e072c15e8ccd052a3d2466a8ccf0e4a160c1d28cbb0e9e052c1198a21075627540e181c9092a468215ec06102d22bcc0e08ccb1992013c0668ca921e61f6442d888f19aa329449385cb1975072e0b482751181070603081691982332402783db019a32a45788aef018a027427b82dd199a43cc83587d90fb6185c30c882f107a041c1258c13253a00941f683ef0d921292083c02f0785033603085230a0603342868f07020e38c47078e371c6637449718ded046231344478e3a820f148c23481071c362e345c88260820f0184281850d1e0e041c0e081cb08e6107c63992e3189e08c429441cb8382018429185030a1a3c1c7298bc9178a392c63592870bf23eea0e0c0610a0602e40aa8469005e045c07184b0820f0334286852300c237642808472819b1434291806105123d1c2748c331e0e187423483e5111e1e6c74e84f109e624bc0e080cd03964e0c49f86030c9e45fc08341c18c3a11a41f284f31e0e120444781c11e420af2291c0611e0e11a428685231c1e38cc5ce8ba1001e140c2308dd11c6208d431480dd18be19d445c817d04ba0af416486791e4237b4292d19502a621f2291c50d00c23c1c234845d009e148c70b85031c2a13648fe8dc5046a18a42928c5b1f7a22e43e5825d1d3220e433b91990b66102c164852f10d2379a292ce15017205540178f05022e05f407188a124221802291c50d00c23c1c23485030c52148c11a926300361f2c12e8e99233205f478282c90a4a4714294c41b083e222c8ca8c4f189a314a292c46918ca31cc1cd45238a1a003c28180611e0e37546e98b6516c2140406e8519188623ec262450196ce30cc20d841f083a310c2808dd68a1b01840b48cc115e62bc428685031992013c2348629224a330405c81550f8620b401d80dd1f82304a286c169083623041258501805e1b1478244ff88362304a30824a85771a3c39290a1271a0aea274ce371c36027491e81bf1cb2475c94344dd813a385c7198dd5247a06fc72891d7111510160f881fe874b) (ReplayFast.packedGroup 6 0x9c04e841b026e06fa00dc3e700e2006c0db8ddb017e0f9c038800f1cbe03141c040bf87ce01c40078e5f017e39341ad90e90ade395475d8e391cc6396c0e4c41d0e1902fe1f38071017e39348888b1a817f08bc1f38071013a39341ad884d21d202fc0a78e551cb638e439084d90cd906de1f3807118d9006e1f38071036e31b41f38071004e0314726856b278238e402781c91cbe4b1411a87cb0f9e006c74c883104ba487c72d909708723f1c7378e8d1caa43cc6d98b2502b60b24116871706a907261f380710512070604e80d4836f0f9c038814f1ee6106c90e87d11d9a19eca2a8e551cc613642ad83a082bb0b5401e9367274a4ee412085a70b5e166c32682fb0d7a41dc5bb413188e2017495b91f311761adc15393228233437c2d6803f058a09142aa80ef807623f402c831681db37541b18d92819709b43d9836f1f0d02ee3178ad12106393a052c34700c1008e314806123fa11a49be802326ba02945b38acb178649c411a868d1fb1029603080bb122218a418380cb26ba4df448d8a5d0232106c213849502ba47f4011806126fa4d7431480bb060e032c48881190c16246c21384a30ace310c6e88f83014a1f2a05dc0cb00c2008c9ae846923fa18a405d8bbb16ce2b2c9388461046a3b12065c0ef00c2008c9ae918b26fa00fc314809d05822ec41778bbf206241ec346842706762dc205dc0ef00c2008c9ae918b26fa11a40988235036e1adc06580ed0382122480886a1017609740e4802124b603320e4cc67186a183c87541c1804603bc030935d26fa00fc95d83f90836070462f8c67000a30d2076cdab1c8e17b46fa40cb836e008c09880ef00c24d748c5937d007e02747c8936704ba404495d83f903c6106c07680cb038300842a480cc836f04c4030918b0a32459c27884f3092a246c20d842702b9066e6278c6f0ab621a20aec06126fa008c9ae80ef01da08d4234862902ba15241cd8e3482bb0184011935d2316135c234862918be313c892872b02a6507a098c0ef00c2008c9ae918b09ae47f46218dd51ba6010c01083631b2614648b384c50f5612543958153103d03be030802326ba462c23491fd007e18a404e85031c0e15ac0778235029604c45dd8acb24e21184762414ba062109c7e34131a316139c2728469111e15ac3148e070a064df48fe803f14ba41b477285130a2e04642dc91fd04fe1e8c0db8f1727f5046683691fd007e090434c835704f503be03082ef16ce310c6ea8d931dca1fcc6aa40ed98ca152472440bda70240c2011c06126fa47f4314809d017a03b45798af11962333c60981f7004603bc2b384a3060e244452e891b0836109c664829519aa044465d80a504661c72088d06d04822aec9d2917681df027403080bd01da304c0118ccb23fa32c4021937d199e07dc3468af115e6462c01f8629199a1184077825d1d66400c3ec822f04661fbc1158cbb06561c7c28c8ca92022060c09492bb03c621b2077c09d00c202f40768c130046332c8fe8cb126fa333c34684690c5e3e4465d83130e5628a2011d1fd196201849be8ccf03ee2bc4579918b0c52140c703856b1dca13942738ca9199a327448d818308c2008c43d40bda31611a48fe894d01d63d7c15b8e8b15e62bc46588ccb0b5e166c24480bd218a02d419940eda3164df423491fd007e18a46808fe702621c7c21391732576122448d40eb88d21b52071c4ab07f1032e6338c29150630d205ecf5f056e3a2c447857d092a33344468cd4817718a49389235045902d69b3851909e902963148e991d42135412e94008137156c39284d908c2021c0529371238d01a630e926b0d8101861ad807100c205a466080b51186316c010804300d22e3470b8f471c2a0d8c0718da080d301c45c58b8f016a01840628e1b118605a45b68c5b19823864021802101363c1c6d080bb1c2a380c0a487cb0f9e3a6474a87c723fa371411a868d03ee3fec76f8069072a097c077830b1e3d02ee04d807100c22e3416e409b80e2386c0308169198202d44618c5b0042010c5b68e1917162e3c23780c51c2e3d1c70a83631b42026c22980bb01da371205dce1709b2223c2408e1f0ab21e7c1148de6813705545c88b8d017a0e740cd407186b602d403088c300e23d1c5b680eb0176026c01480cd020e108c0658e990222043e6ea929b1b25041e6338c350e123192066cc691ca236bc3978e488137018405a807116da11bc24080cd02d606bc0d181ad013643ea05dc061016a01c40aa80eb0052041c0878423017604460fb92670f8a1f3441784da81772d8c05d410f80c202d4038815511862b1c05d410780c202d40388b6d02aa2efc05d40cd819a1202075c061016a01c45b688c302d2304c6668ccf075203ac654818308c2009494d928b0fb207dc417828f196103ae0308169016a01c457880e382aa02ea066c119022102ee88984f109e602e4237861d24d600ec0c292df218a193c36d830c80e302d40388061118605a404e8cd118d62db472c8423037e12646ec4071816a11bc03080c5017600a4461814b046a4b143e987cb100e3a6474a8b6d01c63c1c2b380cd0c52113c087814909be086407581070ebe1534339825d02ba31a421e868d00e105763af8a87100205f4206884681d700a496287d11d9a1f2c74c87d30aae08d43478725214210f47c0850b18d2)) (q (ReplayFast.packedGroup 6 0x4fc3b3814d0ada4c746fd41b79bca2dac44f9153036e182a079c2510035028e20d809d037e0f9c03880a3049610b46ed8e5f01e638e2125c3e700e2396a051c229083602740df84630096098c0fa841b013a06fc043842d1bb237445b08b650146033c26b904e8453106c04e81bf1ee60f9c0388e4d08c6012c1318dd2841714d48284095862217ec34a407f8c5e106c00d8065018a027403f809500c2387448181dd1bb60e0c6fe814d207a45a49da91510f9607dc0f884a11072396c881842d175638e20eec56b109a34ba04ac07f0836109c21988eb003607740328c39012a38e45d184690d8d0256032809d082a11a430e86210c6e449404a822f0f9607dc30382b483bb38d472d84690c3a44943e586210c6e37e4117814d056901fe00d8065013a196403f8433014f23ac20a407f8cb2106c00d80650c4623bc96e807f1c3224246e2835b0b8a34bc4798aad0902387c3ad86d70d0a170a03fc463003642e4025c0271e9a24cc3ec87cd105e369c90b401b8036012c03f820b03ba106c21c842f086a383c70c905110821f7c73b8dc506b6383c0278b91171a118c05f86230e6608fc479913b044e09741348fef014e3a5c116817d0ade421a0eec0c500fe120c2b5801b009602fc105867b28aa049423f844d03ba08a4125932f1cd63864116825fa5ee3bb42f1424ba27a3aec6e2422d9c2e387c70791f71c3108a63b08e911e5e1acc35086b10c9e16a46e28ebb26510776a2a867b017e18bc13181dd27d61d649058f2f0762276c4f189e10d7e27620eec12528aa19ec05f81dd227a385c7e88e1e83bb098c241809d265e08a470f8e5d1ebe1a1c97b81dc84531a242f289df054a40ba105c04b00fe02fc00d8e6b1c3907762ea8a270bb6288a05fd35d00c101fe05f804b11d601fc0ee804b158e2b2c69f8c6c83bb01fc62780bf0096009c0a68c430462024c3e58e991cee0b8c88741158d120eea05fc01b18b501fe00d8c5b058a012a026c14f10c5012e026802300fe012c00d8c6d1c3a10d474582b7123a08a472a849526ca38e45fe8ddb1c9a08d40a784d913fe4acc29788a0809b01fc00d8c6b1c3610d4026407f8036196403f8c6b1c3610d448e81151c6e37645fe8e7725e2392a03fc04b003602fc5628ac918b60774621807f08660b8c634804f20c6418441d825d0f9a23dc262812b879e512a03fc20b00fd02fe30a8659004e021c05f812b17fa069c7af891d0afa4d2c10c8dd31ba24de40a784d9009e1f2c0499197045e10dc0fa41a79b8a2e3c5c581dc825710e4217843503ea383c1968dc4817f0a240d38439085e10d470c8e0f009e418c830883b04ba1f3447b812b0989012e00d841b017e012c0d3c289022a08a4a2a81a71c3e04842628b91186600c41334115851230cc062809d1c363a2c08a42298452397c9ae8e1a8453008c70e81a79d160a2461980c5013a0452025c0bf0836006c01380c517fa012c02680231c9a376c5e98bcf1c3a053c96282351ebe3a2c15b81250f961f4436e8e55092a12e48bb8aa126ca38e42b98ecd09b2122c4508db30a0e0abc3b48318809b2ff472f8e4b1c3611a474582b708fa394c24a86668097106c05f8bfd0096392c6ec8125119e38da025c41b00961a0c34086568097185400d8027018a012c6e98dc5043242747af82b7024a069c26286dd09720564494404b8c2a118c13192c5046a4d2c74d87d30f9615f4026804b009e201c2d18e991ebe1094993829b0dca43f45c58397108508666e28e8b1ba9069e6e88d9307ba191a05fc41b034e02fc105c027018a02746358413188631ac30a809d018a009c209856b28aa19ec23e8465159631bc6338c5f02420f74262864703fa30d20d3c41b00fe02fc6358c43158a2b240ee407f98ca01fc00d8c5b26fa31a205fcc6b0137008c636407f80fe053ca2a8027013631ac0118c890c4e156c345885906fa3a5462c9129070e30ea04dcc6b0cb2173403f867b28aa006c30a8c5b18de026c16c83dd18bd01fe33d8c66803701fc0d3800f18d601fc00d8463010e0d6c633820b0836120c5fe8559017e3192105c07f034e0d6c63383e7013a027c2e685c51a5e31bc3868c64834f01fc0d38c4283f7443420e858c839723dc3e88ecd029a127490a91410e5607ea0d3c07f0036009c062809d034e18bc96282350fa61f2c2098557100e168c2ef87e71ce20e620dbc62b0ecd069e03f8c6b00fe006c5658ac707ce069c0d5cc4f0462019c62f84652261069e554832b018a0e0c9718c65186a152c90e407f8036009c03f81ab036e425c21c81cb04c608645e38bcb1cc21a244088dfb0062085c1cf820b1c8a38dc1038767034d086674d80411d3d072e0db8439212e06ac1ed8c3316ce37646ee8615024213140188217041639141038d930c8e19ec6ea41b783560f9c03881f5039637640db821191fe487a0e5c3e700e2072c1548e0b1c6d07d672c8dd717822ef40ee41cb8b064d2a0dbc2a91ba106ae1f38071018a07020d3cc851ced01fe00d820f00fd02fe26c814f0107105c768407f801e118c04e81b700fe069c9e08e2a80ff003c23180bf036e2f2c1448c33018a392c0a7807f0106027472c923d21d238da03fc00f00fe0f9c25b94551cc2020404e874f15a228ec3d281ab109a2a4453c932f0f222a4a0dbc3e7004e04da05fc46307ce) (q (ReplayFast.packedGroup 6 0x3b3408784631d3641747a6817d04ba04f43b5812b006a125409c84c511021cac0fa936d05c2375209cc33702720b2201ac04b009a02cc06980270036010c0878e9b027a1dac095803502b504f600d814f08c641740be802700863a6c6ee8121282e1312095cb6516c218bc06281a7039616fca2b84c4821f034c05980230c5e00d408781a7242a04aa087c0b3004600d4069801b243a1f4c2ab8ddb021e398c2b787d11d9a1f2c74c814f009a012c062814d027a056e01f83f8827b008c5e78bd3092a45dc55086dd06c212e4862848b2472008c72a809526da05f4395813d066e37f20a6c035200d043e11a862f088a428424a849d0afa0fdc0d340d38166008c026804b006a5154069814f243a1f44766810f1cc6189c095c67b1ca9043e025804d016600d4a2a80d3243a1f2c3178615021e0e1c33d874f0176395c47683d4821f0a243178121070e1312069c0230c5e39347278121070e37d2059c04d009600d400d8065018a02740598bb31c962ec40698e4d0cf6391c087945508fe393c22684650eae04543428e49064e3854639809e822b4fb451583b91e5e482c3c2410f809602cc00d8035009a392c0628bb11766034c08a8e3108ca00640878e4e822b39346e990890fb620f456e88ef1c91043e7268dd304c604549718df48167056c00d921d0f963a64026804b006a010c06280b3176e2eec72980d31caa118c75f8f4d1baa0974a2a8587155a238c15688f281a711a4030861d07ca1b0440b83f68167006c90e87cb1d32446412e84d90fa23b340a7804d009600d4087828928aa034c0598587098a120c39385590f1d043e88c825d021e37648448e5f232a18a473082c90a9e37ea087ce9d28aa0434731854f25c637f2086c0431d7e37742a787f481a7006c90e87cb1d32446412e87d11d9a20e40a7804d009600d4062828928aa3a74059858708fe131422684650e4e0c9c7318e5d15ba38ea059ce611f621c844748ad0809b012c01a801b021e19ec059804d11ea36c2059cdab0fe6391a026c0350cf6013426c84df1b59013600d8035009a3a7433d822908c6009c3b3808d0f963a647a6825d0faa012c062808b0fae232c095817a809b0134087804b018a021c0598dd91b26374c01184df243a376c3e591df09de3742059c04d021e012c01a801b016636c45e58bc71c961fcc90e8e530f963a648448e5f0c522444183891a816700d400d8043004e008c74d867b0451013608787670096006c0218027010e01840a68289034e0f6c90b81d70fa61f2c3e787d1100e3a6474a87e11d9a422472f822917a239346d982350a4e12748a080b30886137ca06804d088a034c3d8818102fe18e42af810d03be20720d3c0611c36069c70e414d806a19ec0a641f3884639620ecc0611bb2364c6e28dd30f2e376a0a6c04b0036010c013814d01db03b46e9414d821e012c01a9455113605320acce53001e385a0a6c159001e07cc6d888db1c95043e3b3804b0036010c062808b029a1f2c74c815b03b2018411484631d7e3d34087825d0b0e05ec4d6866111ca26ca0ecc035221d056e01a867a829b1d9c0258035243a485c8878e1482170cdc6fd40f38ad6494a04acfdd1b7e118c72a407f846a182c5b3862a809715ac24180358036009c20d807f012a012c21384331c6a39645e08bbd0046396c30a80f31c9200d43b38daf011a1fcc3e585511ca100d604a804b0866106c03f8e590046396c5e08bbd084e38d430a80f31c92006c0fa845d17860194062815b056607f40be8035029a4172025c095009601fc20d801b018a018470d8e191c3a2e3c5c88b8b085a118c30a81a71c1e03cc70a856b17d247e470b87f31b42056c0fe83f507ae513a079c3dd0036009c90e85330f961f3c74c83d50f8e042a04ac04b00fe106c00d809501e6152448481d900c238b20ecc01b012a03cc20d802703ee499c3e287cd243a1f0c484854900fe109c5e58bc71c9638dc72f85510e4615947294095809601fc20d801b0ab215ac2b784790ace056421380951c9638dc729814f243a42cc26c87cb0b6a237472f4095804602540a78e4d1c62393c72381b78c2a19fc8c440958046173420d91690dee02520acc0271c3e386c70a8e170e4a2932079c04b00fe006c0db81591bb2008c0138dd31bb6053c079415980fe106c00d802703b246bc0ac824b084e00d41288267148238c2133c881148238da128ce4d1cbe38e4395921d046e0cba125c04b00fe009c70e8e1b1c2a220401a4159a35e0764025841b0036056412584631c2a48748b487cb03de3a6494f424b809638720acc427079e46bc0ec841b0036009c1ad848108ae0fd40ac822904961fcc72385331c65092e5208da2845308a472a41d980fe106c00d813f029e1d9c0a68035079e0fd40ec846308c239a40118e66836f173403f801b036e04fc3b3814d04963d1c01a841b079e0fd42b18b80849747345928dd91b82008c55f83c91e2637749bf8776836f06dc0258f471c3a3d1c20d801b004e109c71c845d011a1f2c3e68551272239540ad82298fe636ca0dbc04b0036009c079841b0036009c2319169011a07bc3e587cd1d324e447a6817302b6097415040f3811a1f2c41c8add1b8a028e2138dd0809701fc20d801b010e02741f38071037e08a42b580a301e606dc231804b04ba092c8a98dd88497) (ReplayFast.packedGroup 6 0x12a03fc015003201a411780630042010c05e8e9b046e13140b582d526ce1a9c0ae8ff5031a1d22034c8ef002a00640318659013a01a470c807f1b8a467411880a78ffa379a03fc069003200545c68b9100c61964127807f1d221ccc116824f0c4644ec55484650c624834898407f80d21712035c8410f921f7c0354069802a196404e80a680c7006c6bc8d6900c635540348d7709b201fc6be93811ae243c46bd8421049e082a03fc01b00fe4df46bd407f803619640438aab09de35c2034c01b1af2196404380691afa18549be82d91af635c4210867f155616d4355853706b901a600d80631aaa2cb42ce4063803600840218e9b1afa098c23188b904620b146af40198042010c00a8463003600640318d791aee42ac6a680691aaa3a6c1318d7d11724b8c46a4069803600848558d4d09b22c9c5958dbd11e64b8c3908d5f02a63eec861841b1135018e00c80210086005403f80cd01da01a4010804308c6196404e8e9b04c602f445c82310c46034c0318df481a7008404e90ab0ffa3662066c07f002a118c32c80cd2112098c3ec87db11721f3441787c7242e04fc118822f0172010c04e8cef01a6188c9718b750076229c2d585990b423f044918bdc81a7237c06b40cd802a01fc034801907b6374c26c80cd1bb21f5c3ea88df0f5503365b08b6525c613140a992171f761f2c3e8841f08463a647668dd11bae04342b7914480d301a46ea407f8032005403f80d3019a391c1ed802108c636b40a48e0309be1f2c32d89ad02d60362069c01901a601fc00a8659155a15f407c8dab25361f6441782c7083622bc63940f9955a08fc3118021215603640b583cf0e820bfc1c680d10bca36d206cc23f071d034e03f80190199026e05c8155013503360aa80b905122d8c04dcaad047e2ae488d88f3031a22d203fc01900fe026c00780bd8042392c8558db08137006403f809d037e108c20d80210172003c0aa8e4b1cb21364a2a884d140e39842ac813b0f3e042a03fc3e702b1006600c801500d237541f3809d03b901a600d8d790042010c2318659013a0a2474d82631ca622e431182311bee018e941877b277100661f3802100860054231801b00c63a6c13188b9046200646be83831abd006600a806321121f643e69217027e118c13188b9046208bc3ed87c7105e00840218e9b0512196404e807f00d245ac5fa810b25c6006203fd0890fb21f3490b813f08c6098c45c8231045e00840218e9b05120f6c32c809d20d6184c03f8dfb250645249dc407f8cb202742b580d880d302745a48d99169a36c401d936121da229a031c06902fa060c03f8f8d00c501fe1f3801b013a01fa034c3e700360274034807f83ba3552034c0150cb202543ed87c70fb220bc231905d0cea01a4262882f045e118c2b5809b017a2d9c03f40bd813a003c1a7884d03e501fe5b183db0086376430a8ed500fe41ac2ca8dae813715ac6c7849525de15f41a64069827e08bc1a1814716c6010c04e801900c70f9c04e81dd1b25006601d856b01723e348e68fc10316061c24a841b069a15f42f581d503a2351c16884cd1d0e018c23283a2802b006c04d804300d200546bf8e551c3a118400c80bd1bfa033433a8a51046e376c4878e5e819b05f40c18f8d1b6502f604d8069002a387400c8e55003635fc04e8179017a36cc0c186750ad603346ed823501b2397a066c00f227e397a05ec09b00d2005470e801900361eec6bf40199caa008472690ab1b6600646fe801b11be35fa00ccbd1179a054c90b8fbb0fa2106c20f8ecd1c72153c23280191cc5005604d8069003635fc72a8461002a112c05e8db3019a3934840817d20ba054c9088dfc819b3d8c23c8828817b395400d8d7f004242ac72684af287500565e78bd31caa006c6bf8021017a397c0668db30bda42ac6fe80151c99033600d8d7f019a41bc72640cd8256006c6bf815509ee02f472f8bd30b9a025c71c937b1bb6057c6fe83130e562e1a05ece55179e2f4c00d8d7f0afe08ec72d80971c72108405e8db30a2a393486f8b73095637f4896815307ca42cc1d390c4817b006c6bf80212156455c72640698042006c030810500d202f46bc8bb71b5a056c7238e0309be1f2c887846900c2106c21388dd1c6502f60348021003602f46a690ab1e8e35da05ec46909620414030823b00d2187423480bd09ee1adc9c091850e36404486f40bd80c200f4234809d017a052c5d840bd820a018411d80690042056c0668dab25361f6c3e380bd270238c205ecfdf22b2374a034c061020a187423483e5013a034c05e80690c9e03e424040bd807a02f2069c1050c3a018423483e51282034a082c06125aa008c0108e530086006c6be81811c960d8c6d880611cb2041409c880d1bb104e60fb8138820b396401e8bc7179611a420d842107f20fec71b84ab096615d47e5810503d104e6010804306c636c4230928b22d21d2c0be815304ba04e46fd418180462f1c5e580610ad63b9204dc09b18d631b40bfc6cb00c1056e2b5893c829b08bc10b81951d3d04f630a82371d7104ae9be8e5a821f38e45d08b9d11ae38da069c81721bd02ce30b861923b101363409034809716d421090b2806b1a843ce401b8036010c013804b0166008c06980351c9a3a6c6e9403581a602cc317804d0096006c0218027029e48743e587d11d32))))) (q (q (q (ReplayFast.packedGroup 6 0x32c202bc623127100d6311905515520914401834b0ca21cf43988fed003e030401a404d800a334a004c009000a334c27b80cb014900264798aad0dae08fc311865909ee00141ad804b199a002412e88e30b0e204a004c4d9000a33542ad84f70456001466a832b0e2e1d3419b8ca903062fdc407800910cd012e1ad823f11e62ab436b945502ce3bac8dc403d8c2a0132019c41f07dd006e27d883a802b109c01e80e3214d0016002835b0029001600282890d72006c01980bf1afe2f4c48b4033806600141918033000a012c14486b91722245a019c01b009635a401980050cb23d7c7638435056e083c9be80811af64cd4490404b80520f9c23180050036012c09b8dbc8097012c01483e708c6001404e8b37001e04dc91e8e588097012c0028ba305121ae400d89171ae1012e87480058096001402b83e700e202742984057809600141f380710381012e030800507ce01c40258ddb1cbe00a496287cf10620f9c03888c31c72487c13a8e5a80970184017800507ce012c6ec806300ae10bc20785f11cde0762031c0051ba2084413a8dd6809700a41f380710096230c087804f00ce39dc06b87db107a4ee488682171cb1012e131846300520f9c03882350096019c2d992fb021d01860028029003601a46be8b2b164e235c6aa404ba4c622740934005800a012c03084351d163a7472a406180c2387202fc7fd11a1012e002801b0432012c0318edd269607bc2be8f5f1ad2230c08b805f0101018e70d8e8b1ca5017e21a84391c36383c1968e188097006c7358e171ad2159c33d88c328a6106c7078ec11c31001600d8527000a37146aa84351ebe0adc7d3857d1ba613640928fab1ba24d940808055009639ac6ec404b817e376c00d8d5516ce1ae404391df110e29bc09e8ddd098a15bc1e38898800b149c00d8005086a3d7c15b80330dba012c09293651cd6018c7df937d0e0a217402f80699afe008c6be405f822e02040e281c3138a27244e789a1139a274c07885db0609012e00286591ebe15f49a582b70dba10d400d809d1cd635f45e38bcb0956045c7ea80810386452a002c04b09ee006c6b488c31c1e0014454404b803601a40308d691c2a38740b6856b022e098c0da81bd02fa0ee4025805f0d0608d4921404b80d2018470e8e15003635a40b6856b022e06f41dc81b502fa098c23087350096387c34491b080d3149c00d8f5f0afa01a49a58e6b00bd01a67af843500d23e9c7268023024a46540f5805e80d335fc0758d7680c708d406b8d7d1796249c72f405f9afa386c7d38e4a8097196400d8231013a39ac0538d68806b41541a5801d03ce0a1a00cc4d90d35005600a86590036027400c8c67185200d463284d90096316c02f8c4300c621e4635823b0829018e00c801500be310c0258c5b003630a401e865918be0b8c04b83fb085215f49a58c6a80bf00640258c5b00be4e0462f405f8032012c62d801518ce2b2c563801b1852017c48a8c6a80bf013c200803518ca13645658ac7003630a42318087013a033c3ec8eb304ba08e40f187b90335012e00c801518ce00d40258c6b15962b1c083805f18864b8c0d5405f803200546338035003630a4083804b18d62b1c04d404b80522b24562805e806b2b24562803518b600a40258c6b00bf235c198404b806a316c02587d90f9a49ec031857d0b42017a031c22f25de313c1188aad1885012e01a8c5b003630a4231809d0096013c62f84650a2a30d40c190fd03ba310a02fc0290f9a20bc04682c707e22f7424a84650a2a2404627856b1b1d012e05090f302fa3e3461a4035803630a482d8f63223a15f420d82e318d200d48ab8c6a806b414441d8889009e006c614808720c2465c9af825d09c208bc11b8c350412313a00cc0150cb200640318069009600d402f905b0afa01ac729911d0c2a46dc33f8e5080d73d8c20d84af007a118c010804300363e0c9a487cb0f9e042474c87c71e8243cc9338b4b168e29d202fc0431c2e3e0c3e58e99012a43cc0be8f8d1b4100d60258069002a006403180210086118c01a8e1b1c2e385474d8f8309b242ac45c8dc50faa1f5c6d0825d14f605546f38153119500d60258069002a006403184630cb2017c7298bc7179602f40aa80b91f0622e43e5825d1072446c2c980351cb22b7471b405f8042010c32c80871d363e0c3e987cb0aae3a6404a817d00be43cc03580751b5638c496b908080eb18540438b3526f238ec6e88da30ade0f5c0aa81b8806b025c232842722e600d2035c65916da025a02fc6591f061f2c3e9855708c622e412e802100863a6c1778e47166a395c02f8e33012e11942f9405f977620e404391df15ba137c7288dad006b00d42c9404b80d2005400c8063004202740258bbb176a2ee45db8e171ca6235c11b8dd51bee0fac0f1404b802a006403480630042010c231801b0096017c88e8f63226a106c03a8bc51792396471b8add00d63ada03ac02100863a6c03a8237098a4ee42c781ef17863adc5d1405f80c60084021809d1c362e445c68e9b046e371426282d5277205e43dd85950076215c0f78201041a38649d78eb705fa1e8c70780b700be132a025c069002a006403180210086012c70d8e151d3608dc8558dc5098a2ae46d0404b80ea005400c806900c601fc32c937d05b2237c06b84c5046e392c72c8e3702a6) (ReplayFast.packedGroup 6 0x1a40c3809b212e115c235846908ca065426c8fa301c201a4066808501e2477c44383dd089a066c33f85b51032097435792830195061e0d3846b00261194235818701e1069e234846b0199066e23580a0827b033403384d928aa106c7d180e1010a06fc09e819b014201a40788aab0135066e21980c0827b019421a813c832b11ac233806a830f08d43418615010a00840c3418d89b2477a0c5c41f1ee5061e1f18fbc8307119c2ad846b00d5060678b83d904424c041b992a082ff0ed418f417988ea147a0b3c3b5015d057e0048c7682bb108c050415b883e05320aad30f0989022e045826e829b012431e414b88a24a420a3c5bb0962403c2d281d28283160c76a868d11a5001600286fa827b00141b6413b800a325a09cc005208504de0028b148267001457f412d800a33e2095c0051a05049e0028c24821f0014685410d800a341a085c005183504260028afc820f00146764105800a3382081c00519c504060028cf481ff001467940fb800a33da07cc00519f903de0028b0081e3001468f40ed800a2c0a075c0051839038e0028ab681c3001464840db800a33fa06cc00519cd034e0028d0c819b001469540cb800a3442061c0051a1d03060028d18817f001468440bd800a34e205bc005184102c60028d3a814f00146a140a5800a3062050c0051a4d02760028c228137001460f4097800a2ad204ac005161d02460028b08811b00145854087800a2c32040c005160d01fe0028b0480eb16840774071802e0044070406b800a3492034c0051a51019e0028d2c8027001468240098012374c002857080133194033868300124694665806900d600c482b80fd1f3e09e4028846b1c0a12ec00987b51f16433c39f8b7880d746a47cf90570976090442286ef174e1fa45f140138062014400e8f9f04ba1a0c04892f30fa607bc2ab80791d5615f47b89227002501a600280310d0618548d28c9300d2085c9be8d1b005249ec7b687d30aae3aac2be8f71212e2362034c0051a621964034825d00d634845c185b51a36087415b84351ebe4bdc15189ce80d7001469891a5192600c432c92fb1b0a3b1c59f892b116239f407d8f5f1dde123c80692fd1a360cf468985ff14ed01a600280310d06185432c80691a423b1c59f8f5f03de346c404829880d300145c183010afa3d7c68d406798ca01a40048e4b00be1964311806b1aca09241f08a9f08d6415c7cf805707ca040c5548067108a0d9c375876d17d501ae311805f00d62aa2034c05f0d0e46a4724405f800a348a011c21524b100260048c650522017c011822f0522017c32c8a9f0c462aa4034806b88d6415c1a083e480d30ee4033cf1526ce4b8c0188051003a41545548623097611ac82b805707ca0ecc1d88beb092213d42a186eb0245017e002822f051219648578c93046208d46898d3325c62494464922120aa1ff4018877b19f634846988ce910ee05042da8a328013001411782890cb2319400490af192608c411a8d131a664b8c49282c524421ff41018cfb1a42346c6988ce90afa05049d340098012008e82b8f9f0976008c06b823517ce2112011c22f215e12ec7cf905719b22bd4119884519790026028822f08d6415c004803100f203dc3118aa901b60f9400e8133018500267cf825d045e07bc14e8d49100a1fbc235862307ca135c7cf81e120ae05f40188213155240ec1d9832b026602c40968b50800b3e8c02f80230012001404e826f19a5018e0de85d10375018648581b480bf017c12d80091c963f1402fc00519a20024002809d04de05fc669404f89da1c641f2401b883a006c88640099f460022026c5b509b2185433f872b23be033c42c883b112a142452d840a8087156c29e401590b2221c5379371154500261ad8005008633041ed8009002a334c6688615199a0f54443804f199e01346098439212e3354537814d16690136002804d199233340278ccf001200546698cd10c2a010c66083db07aa20b426c8025083e213c01990e7196215f468a8c9c809b0014666804f199e002400a8cd319a210b4a2a804c809f0014004801519a6334430a8463010e010c66083db09b2206c41d83d5105a3b542c182ab18263ccc66488c31939010e0028009002a334c6688615010e010c60984351d160d4c7af8ccd199215f49bc888714de515466a4043800a0024668801519a6021c0218ccd09b2013c2418433084e333c5558cc8809f15bc0028ccd19a6013666a87570d020452021c67b0ace119c0218005001200546698cd10c2a021c20d8433084e333c664867f20c2465c355825d04c6137c3aa8cb1195219c407f4015800a008c668400982fe00140308ccd0012333c5798590801300140308ccd08ce2bcc0048cb115e2013427b862308920c1c0278c1321120ddc8ce87db198208bc41e865315ba1954664801525724b2a027c623000a01846668af315e2013c66086531ebd013e0028061199a119c004804d013a018c664804f03f6017c64e4063800a018466684670012027421788cc80c3001403088ef199d0186002800900c2013403182c51981018e0028cb109ee0f9c1bb8c1305520da466488a519390186002806119aa00145798009013a00d2030c4d9009a00143ab855b00c21a2465d87290f2a231c462885b1d3221248448bf7182632a4393850508123272030c009000a)) (q (ReplayFast.packedGroup 6 0x89c12e803d0096042401a409780d23e8c07084f7019a000c04b8dff0c460914113833f04ba00f46ee409780063e8c070800d0196156c26c80210f3d00f611890d6804f03c406c8fc92289006e4778068801b0d6c035400381363e8c0018c12800f1f8c1428283034d000e00693b700364c6c0af800318b600f4003835b18ce31b4614849d0169001e98d800d276e057c120800318b611ac0039107122600ec013931902ae025c83d83e105822b2c867409786b6184c09d8c34804f00349d2857d00760b5412093b712264ee400d931b02be000c62d803d08d60d6c06781d706ae009c94185770b621a942678b59010a2f741638365105a08d404b4027819e000c62d846b000e0d6c13c8eff01ce005c553841917ba4542001c03d2636009c0af814d003631b411a800706b629642be8eab110e22443ea80930006319a00dd31b02be00341a1801b17f5025e1ad80cf188e31240c68c40804f4edc006401b812e0292006c1d726360032003c3bd029a12540038c5b007a08d4937809b004e106c0ce400783ae31ac003801b0c2a31b2003c01b18da075c635809b029a0ef411a80b7004e129c25684af013a0f742358ac7159630a412b8006816f009c25384ad095e02741de8085029a006c1ad81d7016e31f456a8ad918fe30b423582351faa250488f830309ae2a7204ecc5f013a106c1de8495084e316c96688370faa009c0a681d724c64c6c093409d804e11947e3400786f630d2001c003000e4fd2013cfa31826006c0af802717f6054c052809b012f1b4c44b83371581009e0eb8c6b029a08d404e86150036057c042809718b6125401380930f961f4476680b909b24de428382e31eea026a05cc23501261f4c2d186830c2a3d9c39287cb213a02141ad80b71bee320423585f318c631ec630905f23be097498e8b4e804f053411a809d0036057c042835b000e009c633814d092a136422f86452336313ca1c8c28813b006c6364097803631b40eb8c6b07ce12dc1de8097029a1a0c24a801b02be0d6c0148235016a42743fc94391bed025e00d815f06b63e8c04e8097182e02dc56c889717f5027600d815f1f4602740528c07028a05442db40a582be02745fd94270c3502767d180e1029e029204bc45f0036057c26c814d0d060f6c7d1810b01c6025c0708085005208d484e8bfb233603ac05c857d0b061c1c10382710139042e1de846b027e006c0af83e717f61b4c15c8189026a016c02c80af04ca0eb460082fc816b136422f8615010a0f6c01481db27ea111c3ea882d012618fc1f8401b829a223c04d828506b6006c96a8f471de21d94415401b81360a141418477077a006c24a835b03ae02d462d810b18021aec25b87e3034e0bac0d590cd254a2f742f7813f0c1e062413241ab98b6106c92285ef0572183a085c47723f102d604d8477077a12541ad81d718d631bc0858c65001a111461484ab016a12c2085cac715961f8c17583bd06b6319c23b801b0ea615ac257851b186a30a443590ca8037075c117801b1f26049a00dc22f019e08d47c9810a8003116c14580010006006a0abc05b040a09e40f6414d9886033e0eb8c6b013641340678c6d0726026a067c35b18ce3e8c6098c5f035631a4042814d0012136406788951076026c82f825d1d1e01040ab906283573e8c60981d1013505361ad8c67013611ac1a48e0906b607647718c6303ba05342e481aa83bb11ac2408c6305120bbc1a48ebd1c1209dc7bb838b015e0044287937715020ffa0e8cee303a1066e02580348033117c00c41998ad21cec0cd413b9cea319c22f8c6c809b11ac1f2400d98ca31ac0068c4e807b075c635400d813600f46218fa31826054c042834308d63abc826826b0082317c057817d03ba3b8c09d915b18da1854357845b110e00340268c350332319a0eec03d188607667d18c1303a3003c62d403d9f46304c1a1809b08d6074401e83e483a3184c0ec81d126fa214c63441d982a61cac11986131ece1a0c3148c6c807b114c01e9351007a026c23580ae807b313c0eb8c6b013609741408c6d1ce2221c425835b18ce00f41878c6e83af188c0ec824903ae089a0ecc09b08d62b2c563913083af026c5658ac702320924311809b08d60f9462d81d70e3e48ca0ebc25b1826015c63781d7186a026c13c827d0c4611ac1f28acb158e0764275849109ca12246338c650ab62fec8678aa9059a0cac4288c2900763ea407341d98136075c311846b07ca2b2c56381d925be14420ecc35b09e9075e04d846b15962b1c13041d5829204b20e9cfa301c10746014802118b5072e11a8c871ed907063678748837f162c0e841bd88d606e614093b70b7106ae6348c6f18da47dc62f41a7879605ac7d480e50ade06f2072c3cb08d605ac7d482cf037a03940388ef1015a4a449fe419d88d63f1a0cdc60d045e49eca1f87cf08a620c42c4864e82cf1d8c0ce8166832b15a49d9841b287d05362358430802b13648ef801480df10740fb90f712620532023d37b01e101163b5801300fe0244060809b046a17cc0108fbd01421f3c346937b03ee1f1c76f8ffb01e201b40378395084e011c022830b102a465441380cd11020efa0c1c13d0ab2120209ec18308d611a409e81950096019a0cac46b08d2019c0c3c08d006904f6235818300ce060c235846908ca065409e8fa301c2) (ReplayFast.packedGroup 6 0x4d0c07040458b9a009c0ae804b027100f606680398072017c0788659000a18bc01388c3003500e62b5848108ca03c201ac23519450016002802700be00d40bb80e0806b00d4002805f00d2009c88e80a1010a3e9c001913501e201247b1841b06b641bc7a3806b025a17dc0664035800a009c040808d00be01a4060803901c200d4007803d06b615ac0b6811700aa223c2818f0f00c21c1c45f403d800a01a4060803901c200d400780130052033401e80f10516028413a8026807b001402f93c1006b001403480c10072038401a8003000a01a4060803901c202141ed805f004e3ef43e987cb0aae00f4066835b0c2a45f4035872108be50743fd812d09ae0584a3d403d8182000c0348005007203847de87cf10623b54050823500be0234040802708d203cc21680f1192a00ec0f781468073017c04580cd007202c200ac42f000500160e98085000a01a401e8045019a43a4078800f018210d41ad945500d600540334045a6ba171c060403d800a47f40064005807a01a402284f7004e030403188c301ba09d402b8139000a22b40504063807a0304014835b00d6004c03f8069008a02140018fbd0f961f3c41c88311daa02845b680f1212211640198c9517fe4de424b840480af0da4013404b9186000a022c235002500f6042802700d2004c1ad823500d6136401e88c3086a0adc7af80f1092a15f41ee8459111a466c0339195019900f61ad806b002608d401380031f061f4c3e885571d9a00f403390a1121a2a8a01ec00d08d20f9c8ca841b008900e60ba802786b6009c01e80570072030406c806b01e20a7c070825b00d2018c8eb8003083e012a031c25b00d204e4025c85f261e032a013c03d00ae00e4060806b0096029426c80d9093a100412d90e901c2000c0a7802702ba060c5ab404b807a01ac26c80d90072030402b8013009601a412d816501c1012e06c804b096e018c0604083824a000a031c49d111e148403340578096017c035803901b2030426c806301c2015c066845f0306053c042808280c7096c02bc0c1019a01a424e8fa301c2053c05a40478836011a01cc06b0072014e9c080f0807b012c02f403980a611a401e84950096017c06c8aa109b2223c033855b249a038401c8fb3202212c2029c3dd0096017c06680d9001a3d7c02985ad00d1014e7d180e1010a4fd42ae40478ab204f423e403d80960adc01e804b008e038412d92ab1de63c0c96a888f0afa08bc09f80a100ce017c12a8068808f296415b800308024df42d680a1101a011a025cf470095011e02380688097014c2b5804b01e21194213847a80a72ff402b80cd00c6012c27b843500a6000c73f801280af015c025406380962464025856b06b62ff48fc84330896025c1eb806321ba1eb417b82e7076e047c0dd40638ad6027c39c809d1dce018a04fc56b164a147499a86f514d1025e1ad80670dfe02463bb8f2f27d61e12025c091009603042b5848104b603840148bfd0836025c44a8f4708ca03c40cc809f089a115c1ad80cd00ce01ac2da87570d0a41e433540918182012c04880a5a136029407040918182012c04880a5801e01a2048c4f700a60332025c0c10026029405380b700d20244059814306b6000c066806b0ad600a434186151eda1c845928fbd0f9602141ed845f283a1fec08284d7009651ec20f817301f604042328121032a04aa059c56b00520f6c1ad80b31f7a03343e586150d0640847b680bd0e42507459280f8816700a400193c1019a03c414580a08123029405b8069014e0d6c06c80b90b9a11a432c856b23ae3f1c891800308363ef47f2926f0f96161424a849b1072473403f80f1012201ac0968459192a4b248ed81f1016502e6234856b08fa106c050852b115902de7e280e0816311a412185030a59029e11780a702e20382053c0b707b60d6c11a80d7016204dc083862b01b61d9c27080b9014e485c3e58e95283a419430988bc817304dc315876701b600a4314907b06564ad483240b7845e0f6c1ad81090206043c05f817100560384305862b0ece03fc86084e11d2a4194195907b0c2618a4a0e80d2814b004c052800301b2096c0708029010a18bc1ed80b70092107c05c8f8321ee325456f926f1fca1f2c0f880c709421fdc3d840b984b603841188383019502de07884650706100a052c56b235e035202ac56b06b6015417a82f902da045c0da85f1033d0276367870481371d5c3428114812f1f3441782c7259a15f424a90d323ba40e2023c0470025015e9be80a0809718540e5403d80be0036006801b019a00f47d180e10c2a000c7de808508be1f540ed80c109ee006c066803d0d063e8c07082350c2a000c7de87d30aae190c2be80850f9613648ef88610512149c9be82d914b203dc07680c326d64d9c088403d819a006c7d180e1000600f426c8527010a4df416c80a1155603c201ec0c1006b003c009401b80063e8c0708069003600d401e804b014203042118f730ffa0362025c069058a00d201ec03d09ee01a40068527003600d43998aad0096109c02b82531d22033405080f123ee019a025c8f31a8a3594311825325ba10ec9718d7524661344246836b0d5a007c1e08d4e807b01a401a80cd001a006c05080570e662ab447986d7043e019a01ac01b0142025c03480031f46038406680350266066a01ac2450c46))) (q (q (ReplayFast.packedGroup 6 0x17c0e18eff04420c74034804513e6282c4e5828d0b6a41144ee4069801e001465889a100d22692035c00f0036000c0108cb10d1a26f2022c00f000a32c40f281c5038601142618113138a279c034c2330b6a32ec9db8cd2808b001450985b51f26334a010c02126fa003201ac2351f7a00d43e98e63268a3932010c021080201a4010804526f639fc01f85ad1cbd0116002800f0042100401f846b00d2376c2d6804480d300141ad85cd007e11ac447828300ae3c8c4594045801e001456e883f0b460d6c0228dd9031246f482f4021a6fa003400280690042318c71c402180d201ac00285cd004200fc2be846b06b6223c1418c6300ae38ec79181eb0d2238dc11a808f0fa63b7c2ab825d066a184c33e406b801e376c0518e9c80d3003c002806918c63742034c005007e15f401a8c630b5a38da031cff7000900fe9be803e8093003c658403f86b6003c0028fa3001a296401c8f5f007e012c6318061000611ac2b780630dee10c453083570dc20bec02f8317029606fc3b8804880c70014007856f08d606a43f280ab252e0602030c005285a172402d8e8e80bf001402d81e11d1d012e002804b1bdd0126117804880af00143c3817f015d012e2b7804a80a70014312805280970014235835b050a0c7c4154049801a003c71d8ddd21ee3352021caf315e244c2006c0052636002e0058fa3199d002e00780051c920d6c7288dd700164d8c63180031c6a0f740218e59046a00347de8e5b0fa61f4444785571d9a39743138aa32142053c24a857d20e235ea021c00517862efc08c400b800a39240058df906b639442358bc3177e3864021830f1cba012411792e326ce188c1ef8a9f07c2187c3b0804d1cb6433c19481310eae10ec2698a08809300141ad8e51061e39742ad800b1bf213642358bc31da235ec44b816b095236bc0a490d10e42012472d84310eae092451b4049800a0d6c26382851ffe21ba021c00f000a38641ed8e49001637e41ad8e5109b22f0c5df8dd71cb208d40068e5b000e35ec7688b1b0ab6106ca2a8e5c801b003c6eb8235001637e4042835b1ca213649fa845f23aa1f2c3928fbd20e639740018d7b0ade0f42005c00f000a0d6c7288dd70462002c70c8c4d0085002e0028bc3009235ec44b835b18c600340054049801e00146eb823106b6394436f87d11d9a153c021c30f1cb9003600d80031c6a39446d784e1000a003c6d780891bae037c006400b801e001400d80031f36002c6eb8ccf177e38d47288daf1786021408c84e1001b39647de87cb23be06f472d400b8086003c01080491ba238cc6d181f701ea38dc7de87cb0f9e1f1c0068e39006a1854a0e857d00163eb4803404981ea01140248005004237ac9bd87c51b62397c3e693b71be637ea024c005001e11ac0dc8dda808b003c2108049010a39fc6c98dd50bee3762021c0051f3633246548af3199a2bc408c808909c23344006805e801f0014863800e804f3af4002400f804e012c022800f1722010a025c00508d60d6c9c080671dc647f4031828918660d2489c800300ae433c0258bda80af0bb4021c3af0009009e002904d004e0d6c7294027800a009c89c80031c3638dc77184591cb247f472f8add0b6a20fc2d180671cc21a143ab8ab10cc9009e002846b004e47e47254027800a0a245b1802700860f4c1e2846b06922f2c8674027804e36c2021c043000a11ac1a4806309ee0a245b183e7008a36f45e590cf034e40da021c00506b60f9c02291391462056420d928723fa515495288bb1cbe3984260817d08be010a022c005047a001447380052272000c1ad91fd00c2318c8e9806700ae0114002806123a63b8c6674045999a01146694067861e0012030c06100c70014235827280c30014235847f00c20f4c002913904d64134158821b087501860028289186611ac1a490cf047a2bca02fccd300922a2c6674057a3a6335202ac005220a15e4029c6b70099012e5e18bcb17462eec0db8bd2808b06dc664403d800a01640cb80aa807337bc002402983120012013c8930009006e9b1800480270904011400d837a001600288ef0142004c002862f06b6017c006801b004e138c0c34027819a01ac04d8066801b004c02f835b00d61364006800504b6038401483e7004e223c8d780670ab21e7c02b80ca804f00341f380390802154a009c0a10026120c2b48e9d004e003401c8401083a033403385b50d0a097c54240138ad6003420d803d004e2fa48d78012807b001412d819901c1009e00683e700721004002825b01c200f420d843b033210fc0138ee9200100f6002848308fe15a4226875a801b0014013800d22ae0302009c09100cd0036050800d0182004c1ad80050c3a11a401c8401004e0114129803d20e2193c126888f216100f600284690c3a00e49358401149600f43ae81ea807b00142cb828905de00f4013404585120bbc23480050c3a49ac01c8401004e47a4761824d0b2e00f683b88f08027001412d80e126ba000c01c8637045e43dc009400d814200140608e6b0072001412d80e1004e000c00680cd1cfe02540438915021900e601c80a101e2001401e861d0822444a01cc03d08d247e401c80cd00a6030402f8045000a1874234926b04b6038404080f1030a01542d5804b1246075202ac005010211a430e926b0f5e009a025c00504b6) (ReplayFast.packedGroup 6 0x9c20d804f176200949da83ed000220cc01c8ecd0ab201242838b7109be058c5a44049858227c415f89e5068a06bc4f9401380ba01440438455008600b400d86bb0346068424180770025010e00d8049005a1aec15f82c30076039c0d68038805b006c5d2802c802730cc5068013137100b600d86bb05ca0bcc15f8049135600b403280431651012659e804e805b014422a80df005a21b2021c9e50192268a011c05b012e020200ac0310222043c03c4013852e27ca000c00101b6006c66080130016107c5b68cc88027004c0218cd10092012c66986831405004e009804b19a5004e00a800d085a332420d804319a2036c665801b1982017402486830c2a116c00980810112016c01182e7042a015464e94150dce177465d4055803633040008025008633440248af32772031c8b28cba80472bc457980aa802700540068af115e60974009806300b2025c02e8af115e602ac04340138836010c66880db1996006c6608049042a008c2be8013197650549f18c9c804710b4664845b0086334430a80490d06106c00d8cc10002009406d8ccb07de2acc41a822f0466155c2d18cbb14de1904812802319aa1c843aa86050f51005620d801b19820004012804319a2036c665805d00922bc42e685830d1a01a406c8ed5110602e41a88cbb106a20b42d980870152033c05f82410aae3a5402a817d012e334c9ee8a6f24461c8466a82cd079a0e441c4812f027e0cac0948ca88003010c66880db1996006c660805d00922bc4579805100620134043805f001a024404b83b319a6043c000807d002a332202fc0310212041c03e404d80ba0144054404380f60174579804300a2022c0188083010e01842bd805f0b5600765548623003a1bf4026405f81fa03ea021c04304b2036c00d8cc115e22bcc033805f0836002c20f85a1257a194466480750e8644b426480c080bf335402f835b00eb335403d8cd30086036c00d805d15e22bcc66684310eae4d9c554807525c603bc27e84b70cba21b451e405f809201ec66986890036330401280db19962bc4579857d013a0fbc02f8069105a332444188490b6601542608103199a1364082410382061dfa082c45f0ab614ea03dc10500870174021406580ca047a001c07b000501f603e800280f301e40014111823a000a087c2130005042610b800280ef01dc00141078872000a07cc117000500b60168002805f00bc00140318062000a028c051000503de1768106816f4e9405b406f80de001a02fc06900bd03b686b8006814f029c8c24033806610c2007c467001d03660a08006818b43dc00340a380d23ada04ec25b0855026e02c82da812739fc003407b80a201ea03ec05100f901e60288078811748840eb4075811a3c9a034c1f7000d015602280690831013e00d8b8c8043006c5c84007800e2db400380ff06b6036c00380b3015a05f4022805d0142013c00580210076007407c8aa700aa1062010c0750041002e211800a80eb028404e87ed0135013e003803f808a037a003cfa3000d00ce0278108801f15042a384b50111001e02480c50146019c06c835b00ba015c05080db00ca0f9c003843b17ba3a7401f806101162384005400780ea036c04280a1004a0f9c619808b0042027c052841f08b21364002809b006620ec5ff85b301260b1c007882d000e477c01f40938136052405280850afa4e9407684c5007e2a742434033829200941ed87cd105e0ce4049863500650316062809c80eb027c619807481470d6c05140c5818a036c01040c586b6028c04580f7016a028402e841f018a1c047a580d881ef0284045818b0091031606280f702a20552050c01b014102c621680b082030404598410d8c46013205bc03b0f062aa412282bf101603bc94c86a9016e1f02085c35b1af1001644b800481cb0394002410982ce0012026c04d0009041e0d38004800f001c002410587be0012081c179000901d603a8004820304c400240ef81de0012007c00f128d03fe7a2800481f70c5c00240f987fa001207bc00f0c5903d6007879281e71f8c00240f1801e182a076c5cf000903ae007811a81c7003c9c340e18fca001206fc2b9000903767f8800481b74c6c00240d9801e377206ac00f1b91034e6cf8004819f381400240cd897a0012065c1910009031e0fc80048187509c00240c1a54a001205fcf65000902f686780048173491400240b7a1fe001205ad393000902ce8f9800481634bb400240afa6420012056c8bb000902ae7b08004815302b4002405b80b6001202cc0590009029e23b8004814b003c6ec40a3801e3752050c00f1b89027e0078b66813b003c6aa409b801e364a04bc27900090256054800481230a04002408f801e0f62046c27d0009022e0078dd080a301440024089815e0012043c0ab00090206747800480ff063c002406b83260012034c471000901762358004808b0174002403f801e376a010c00f1ba5006e7d180051d7a003c00d8003004232c4219800d000a00fc00d8003004210cc022806906b6109c20d857d00d60c3c0f58cd50d22332402f8cd280d7006c0018021008a3342034c00f000616b466f8cb6808b003c219801b00060084022800d03ee32c202fc5f515b9011621384330036000c010800d1992003c002801b00060084658835b199a11ac2138875007e0fcc219806b03ca)) (q (ReplayFast.packedGroup 6 0x44542f2400f80161dac002800901a21dc2005c0db0046000c1178efd0026006c02e876b01c2002c007831d06b6000405e808f01422ba435486ad018608d427a810d1731003e06d805d01c2000c11780230026073418a8001004202f2005c76b000a00c40e38003045e3bf4008803b00160c8400380090f160a4c3c6400d81b6017404380090036000406f81a903420b2c2eb400b81b6017404380090026006c3b5800101be06a40d08015059600342eb40098ed6000c00480c301b61dac0018009045e004c00d805d0046002c00b8011001e1d0c0868aa920aa22dc1b88b4506ce02540748fe300e606ca007c0db26ce00b40078749017a1b5c9ea400b81b61dac001802500124d9c011805d005a08bc1ad800b0002004c00d808700fe007400781c10e9202f445f80e505a60b2c06a812303461b8a00ec0db00ba021c03f876b000600940049367004600b4117800106b6002c009801b0e86043455486b709ea0dc41b386ad09220074824801f05961e843bc400981b60d6c117805d08a23ca445a920501be0022012c35b045e02d404c816f001100561ad86ed0049000e00a8003035e00e2001cf9b01b6006c01384b7002a000401080030cba26ac06d80010036326c661801300ba0b2c0a880df007a32e402d88be8007036c00d80011c2a036c00d835b0002009c0018e171ad213642ad8dcf0e521c946f382491c35009e00a80030ed6017407080e3007206bc0d481b100e2021a012c0f30861005600a835b00ba1dac02b877101b60d6c3b5805d00ae005400080a1004e12fc00cc01909f2270414b89fa80331dac1ad805d00ae13e43c4876f13f9005606d80010006004c00d805d0ed6005437586cf1ea63ad4192801912a2036c17382e901421d3c072838501960b2c4d3401981b60174123866e802b1dac02e835b00161792007c0db0d3e1aa43a4400d9dc21814241400ba68e1d140444005800a017402b400981b601743a787370c461342001c0090006275a004c05d0ed6015c002c05d0066003c8d7400393a21dbc3ba877d13aa274c9a789c68003000c009805d00562f2c7d18001000a0144026808700fe00540314005804a000c0158009000a36c41ad8e53001a15f40a48e0322a21f2c20d841f0016212471b9455015a02c4730817d0032397a002cbcb016a037c0028001005235f2015c00d0afa00ac01780df0086010421180690c7900be017825b000100be0158009001a15f402185cd084601a48a8815b029200bc6d1402b80ba0d6c0068051019e021c06f807f0046043435b85ab002a00c400e83590d5a13d2004c00306b60174725806700ae00ac01a808b0106012400440358056000c725800d0afa010c2e6806902b638c4017c0ff020100ae0018e4b001a15f406f804500a238c4021806902b50036001802f001a392c6bb825b0056000401a80df008a01447188043083e028c0378902806b000c0068e4b00ce00bc6bb802b06b6017401a80091c9a010c05185cd020238c2006c02f00060d6c02e800d1afa3e8c0008029010e037c0be8db1007e1fb4a318e6080530114028818b1c6d0036017835b0036017412d806700ae000400680df0052011402880dd0086173421183511ee627fc50489b50a72042a006c25b000200bc4368047015a2db4041817d001a002c0348f730e5a3532023c05d06b6019c01a825b000200bc02380430846240c7b980931ae1011e033805d00a2021c0be804b1b02011c6da404b80ba0144043807f02fa017c006803104b600040258b2d01f5012e1ad80471b5a07246d140478fda011ca09400980123932024c61d00a6029a01fce531c9635f46d8855b282500d630e8ec323a209641bc402f82d20004001802f001a00fc5e5804b006900fe03380b6806b4e9402e802d0046004c07780bd014a397c06b801501da031412e80b31c6d00be02e802d004600ec00985cd00862f2c024400386b60174317802f1f460004001800d00be001c7de87d30fa2155c766803f004600b402580350afa4e94027856f00aa1a7c35487510f4d0156009805d00b202f2027c0bb22fa39546fe8b171cc5012605e821527c900d60258fa30002000c006805f000e08d47f29463006900fe00d84b71f460004001800d00be001c7de87cb046a021401783db0096013c24e8b1b029e11144e589ab0092090401f817a809f042c9fa8d7e80073e8c000802f002601742c18003004600b40278235000e027c00a80bc809f004c02e8799187a0144026801500622cb41d980868007012c3178fa30002004c00d805d004600b4001822f046a03c404f80f70e0e02ba001cfa30002160c009879900a201340018015083603347108bd28093106ca2a8ea4805f00bc7d18000805f2ecc0118049000e08d4027926f0f6e15f40178fbd0f9e1f1c3e5808506b6004c02e8e4700aa033c04380df017a05f46d590531aee016610a93e280ab2ebc1ad8e470afa20e4003802507b6011400b8041222e38c40368459243607c4964848503fe27bc3fd8dab09ae00a41118088809f012420f804f04ba02cc718404f805e012420f80071f7a1f4c2d1835b1c8e106c0038e310162034c2d991e11c9900be02480071f7a1f3c4188ed50019000e01780f900050126026800901223932021c8ef001900b6046806b0111004e06d802d027e006c35d80430026) (q (ReplayFast.packedGroup 2 0x2c90280eb044a036c001822f000e002c90293010ed600140008efd0012006c04d901915d249cc1ba80c3006e21ba005c76b000608bc00280071dfa0174043800d035206940d0803b274a3c5c07a400780121dac002800b001e00c40e38019000d0046375831b0179003e001822f001e0734005876b000a) (ReplayFast.packedGroup 1 0xce036c00180010036387a001c007000608bc009805d004600b400286eb002202f419281ce800b1dac00280090ee2001c001822f0ed6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32459 : (runProg 6 (evenMask 217) (s32459,get4 s32459 0) p32459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1016 82),(R (R Z4863 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1765,Z6710,Z1765,Z1765⟩,⟨Z2682,Z7719,Z2682,Z2682⟩⟩,⟨⟨(R Z192 u72 72),Z3789,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1190 85),(R Z5775 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6877,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,Z2861⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z6134,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z7066,Z2345,Z2345⟩,Z3100⟩,⟨⟨Z738,Z4668,Z738,Z738⟩,⟨Z1544,Z6519,Z1544,Z1544⟩,⟨Z2547,(R (R Z7277 u44 44) u108 108),Z2547,Z2547⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1040,(R (R Z4892 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1828,Z6743,Z1828,Z1828⟩,⟨(R u101 Z2734 101),Z7756,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1228,(R Z5869 u120 120),Z1228,Z1228⟩,⟨Z2137,Z6913,Z2137,Z2137⟩,(R u121 Z2931 121)⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨(R u91 Z1427 91),Z6194,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2379 u102 102),Z7139,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3158⟩,⟨⟨(R u80 Z806 80),(R (R Z4736 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1571 27),(R (R Z6575 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2580 82),(R (R Z7355 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3303⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5176,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u37 Z1880 37),Z6820,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2774 u38 38),Z7786,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5988,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R Z6994 u44 44) u108 108),Z2170,Z2170⟩,(R u57 Z2949 57)⟩,⟨⟨Z676,Z4436,Z676,Z676⟩,⟨Z1496,Z6254,Z1496,Z1496⟩,⟨Z2411,Z7169,Z2411,Z2411⟩,Z3201⟩,⟨⟨(R u82 Z920 82),(R (R Z4797 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1634,(R (R Z6639 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2639,(R (R Z7636 u44 44) u108 108),Z2639,Z2639⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1156,Z5403,Z1156,Z1156⟩,⟨(R u37 Z1973 37),Z6851,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,(R (R Z7831 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z506,(R (R Z4020 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1374 27),Z6024,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2291 37),Z7037,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z704,Z4536,Z704,Z704⟩,⟨Z1527,(R (R Z6465 u44 44) u108 108),Z1527,Z1527⟩,⟨(R u104 Z2463 104),Z7242,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3258⟩,⟨⟨(R u91 Z967 91),(R (R Z4823 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6659,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2658,Z7674,Z2658,Z2658⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,(R (R Z4867 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1788,Z6715,Z1788,Z1788⟩,⟨Z2693,Z7727,Z2693,Z2693⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1201,Z5782,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z6883,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2868⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R u27 Z1399 27),(R (R Z6143 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),Z7113,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u80 Z752 80),Z4684,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1548,Z6536,Z1548,Z1548⟩,⟨(R Z2563 u18 18),Z7283,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1847,(R (R Z6757 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7764,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R Z1248 u72 72),Z5890,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2150,(R (R Z6925 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2935 121)⟩,⟨⟨Z642,Z4280,Z642,Z642⟩,⟨Z1446,(R (R Z6206 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2383,(R (R Z7155 u44 44) u108 108),Z2383,Z2383⟩,Z3174⟩,⟨⟨(R u80 Z813 80),(R (R Z4757 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1585 91),Z6581,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z7369,Z2584,Z2584⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1130 85),Z5190,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1894 101),Z6827,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2779 u38 38),(R (R Z7819 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z471,(R (R Z3976 u8 8) u72 72),Z471,Z471⟩,⟨Z1330,(R (R Z6003 u44 44) u108 108),Z1330,Z1330⟩,⟨Z2207,(R (R Z7002 u44 44) u108 108),Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨Z1504,(R (R Z6266 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2420,Z7177,Z2420,Z2420⟩,Z3205⟩,⟨⟨(R u82 Z927 82),(R (R Z4803 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1643,(R (R Z6643 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2645,Z7648,Z2645,Z2645⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1176 85),Z5409,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6865 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2830,Z7835,Z2830,Z2830⟩⟩,⟨⟨Z510,(R (R (R Z4036 u8 8) u72 72) u120 120),Z510,Z510⟩,⟨(R u91 Z1380 91),Z6064,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z7047,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u80 Z708 80),Z4552,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1532,Z6469,Z1532,Z1532⟩,⟨(R u104 Z2475 104),(R (R Z7250 u44 44) u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3263⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,Z6669,Z1726,Z1726⟩,⟨Z2662,Z7691,Z2662,Z2662⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1028 82),(R (R Z4874 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1812,Z6722,Z1812,Z1812⟩,⟨(R Z2699 u120 120),Z7735,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3817,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1212,Z5800,Z1212,Z1212⟩,⟨(R u121 Z2109 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2877⟩,⟨⟨(R u80 Z592 80),(R Z4176 u120 120),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1403 27),Z6154,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,(R (R Z7121 u44 44) u108 108),Z2358,Z2358⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 Z757 80),Z4700,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1552,(R (R Z6544 u44 44) u108 108),Z1552,Z1552⟩,⟨Z2568,Z7292,Z2568,Z2568⟩,Z3283⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3635,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1109,(R (R Z4903 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1854,Z6762,Z1854,Z1854⟩,⟨Z2757,(R (R Z7776 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5926 u44 44) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2162,(R (R Z6975 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z2939 121)⟩,⟨⟨Z654,(R Z4300 u120 120),Z654,Z654⟩,⟨(R Z1473 u21 21),Z6217,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2392,Z7159,Z2392,Z2392⟩,Z3186⟩,⟨⟨(R u80 Z822 80),(R (R Z4766 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1592 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2588,(R (R Z7380 u44 44) u108 108),Z2588,Z2588⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R Z5348 u120 120),Z1135,Z1135⟩,⟨(R u101 Z1899 101),Z6833,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7823 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z480,(R (R Z3988 u8 8) u72 72),Z480,Z480⟩,⟨(R u82 Z1347 82),Z6008,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2220 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z690,Z4504,Z690,Z690⟩,⟨Z1512,Z6272,Z1512,Z1512⟩,⟨Z2430,Z7184,Z2430,Z2430⟩,Z3209⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u80 Z1648 80),(R (R Z6647 u44 44) u108 108),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2649,(R (R Z7653 u44 44) u108 108),Z2649,Z2649⟩,Z3376⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1181,Z5472,Z1181,Z1181⟩,⟨(R u101 Z1997 101),Z6869,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2852,Z7842,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4048 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z7052,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u80 Z712 80),(R Z4608 u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1536,(R (R Z6506 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3267⟩,⟨⟨Z995,(R (R Z4840 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1737 u38 38),Z6689,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2666,Z7702,Z2666,Z2666⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z4886 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1817,Z6731,Z1817,Z1817⟩,⟨(R u37 Z2708 37),(R (R Z7750 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3823,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1224 u8 8),Z5854,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2124,Z6906,Z2124,Z2124⟩,(R u57 Z2926 57)⟩,⟨⟨(R u80 Z603 80),Z4204,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1423 91),Z6168,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R (R Z7130 u44 44) u108 108),Z2371,Z2371⟩,(R u121 Z3142 121)⟩,⟨⟨Z765,(R Z4720 u120 120),Z765,Z765⟩,⟨(R u27 Z1560 27),Z6560,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2574 82),(R (R Z7346 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z5144 u120 120),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u104 Z1863 104),Z6774,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2764,(R (R Z7780 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5961,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),Z6982,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z668 u69 69),Z4364,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1482 85),Z6221,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2401,Z7163,Z2401,Z2401⟩,Z3196⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4790 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1606,(R (R Z6635 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2618,Z7385,Z2618,Z2618⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1139 82),Z5377,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1969 37),Z6837,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R (R Z7827 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z495,(R (R Z4004 u8 8) u72 72),Z495,Z495⟩,⟨(R u82 Z1353 82),Z6012,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2278 37),Z7024,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z700 80),Z4520,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1520,Z6449,Z1520,Z1520⟩,⟨Z2435,Z7233,Z2435,Z2435⟩,Z3234⟩,⟨⟨(R u27 Z938 27),(R (R Z4814 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1654,(R (R Z6651 u44 44) u108 108),Z1654,Z1654⟩,⟨Z2654,(R (R Z7670 u44 44) u108 108),Z2654,Z2654⟩,Z3384⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3780,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1186 85),Z5723,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 Z2042 104),Z6873,(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u91 Z546 91),Z4080,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z6088,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,(R (R Z7061 u44 44) u108 108),Z2332,Z2332⟩,(R Z3075 u44 44)⟩,⟨⟨Z716,(R Z4636 u120 120),Z716,Z716⟩,⟨Z1540,Z6510,Z1540,Z1540⟩,⟨(R u121 Z2525 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3271⟩,⟨⟨Z1009,(R (R Z4856 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1760 u102 102),Z6697,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2675,(R (R Z7714 u44 44) u108 108),Z2675,Z2675⟩,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1018 82),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1773,Z6712,Z1773,Z1773⟩,⟨Z2683,Z7720,Z2683,Z2683⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,Z5776,Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z6878,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,Z2863⟩,⟨⟨(R u91 Z557 91),Z4124,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z6136,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z7067,Z2348,Z2348⟩,(R Z3101 u108 108)⟩,⟨⟨Z739,Z4672,Z739,Z739⟩,⟨Z1545,Z6520,Z1545,Z1545⟩,⟨Z2553,Z7279,Z2553,Z2553⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3603,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1070 85),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1834,Z6744,Z1834,Z1834⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7758,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1229,(R Z5870 u120 120),Z1229,Z1229⟩,⟨(R Z2138 u44 44),Z6920,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z622,Z4264,Z622,Z622⟩,⟨(R u91 Z1428 91),Z6196,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2380 u102 102),(R (R Z7152 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3160⟩,⟨⟨(R u80 Z807 80),(R (R Z4742 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1572 27),(R (R Z6576 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2581,(R (R Z7363 u44 44) u108 108),Z2581,Z2581⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5177,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z1881 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2776 u38 38),Z7790,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5993,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,Z6995,Z2188,Z2188⟩,(R u57 Z2950 57)⟩,⟨⟨Z677,(R Z4456 u120 120),Z677,Z677⟩,⟨Z1500,Z6256,Z1500,Z1500⟩,⟨Z2412,Z7170,Z2412,Z2412⟩,Z3202⟩,⟨⟨(R u82 Z922 82),(R (R Z4798 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1635 80),(R (R Z6640 u44 44) u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2641,Z7643,Z2641,Z2641⟩,Z3351⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,⟨Z1158,(R Z5404 u120 120),Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z6852,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2819,(R (R Z7832 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z507,(R (R Z4024 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1377 27),Z6030,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z7041,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z705,(R Z4540 u120 120),Z705,Z705⟩,⟨Z1528,(R (R Z6466 u44 44) u108 108),Z1528,Z1528⟩,⟨(R u80 Z2465 80),Z7244,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3259⟩,⟨⟨(R u91 Z970 91),(R (R Z4824 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6660,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2659,Z7675,Z2659,Z2659⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z4871 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1791,Z6719,Z1791,Z1791⟩,⟨(R Z2695 u120 120),Z7728,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1202,(R Z5783 u120 120),Z1202,Z1202⟩,⟨(R u121 Z2100 121),Z6889,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2870⟩,⟨⟨Z567,Z4156,Z567,Z567⟩,⟨(R u27 Z1400 27),(R (R Z6144 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z7115,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u80 Z753 80),Z4688,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1549,(R (R Z6541 u44 44) u108 108),Z1549,Z1549⟩,⟨(R Z2564 u18 18),Z7288,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1848,Z6758,Z1848,Z1848⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7765,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3858,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1249 u120 120),Z5906,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2152,Z6926,Z2152,Z2152⟩,(R u121 Z2936 121)⟩,⟨⟨Z643,Z4288,Z643,Z643⟩,⟨Z1447,(R (R Z6207 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2385,(R (R Z7156 u44 44) u108 108),Z2385,Z2385⟩,Z3178⟩,⟨⟨(R u80 Z815 80),(R (R Z4759 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1586 91),Z6585,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2585 82),(R (R Z7377 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1131 85),(R Z5204 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),Z6829,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,(R (R Z7820 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z472,(R (R Z3979 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1331 u18 18),(R (R Z6004 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2214,(R (R Z7016 u44 44) u108 108),Z2214,Z2214⟩,(R u57 Z2955 57)⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨Z1506,(R (R Z6267 u44 44) u108 108),Z1506,Z1506⟩,⟨Z2421,Z7178,Z2421,Z2421⟩,Z3206⟩,⟨⟨(R u82 Z929 82),(R (R Z4804 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u80 Z1644 80),(R (R Z6644 u44 44) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2646,Z7649,Z2646,Z2646⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3757,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1177 85),(R Z5412 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6866 u44 44) u108 108),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2831,Z7837,Z2831,Z2831⟩⟩,⟨⟨Z511,(R (R Z4040 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1381 91),Z6066,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z7049,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u80 Z709 80),(R Z4576 u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1533,Z6488,Z1533,Z1533⟩,⟨(R u104 (R u80 Z2476 80) 104),Z7251,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3264⟩,⟨⟨(R u91 Z982 91),(R (R Z4835 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1733 u38 38),Z6672,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2663,Z7696,Z2663,Z2663⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1029 82),(R (R Z4878 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1813,(R (R Z6724 u44 44) u108 108),Z1813,Z1813⟩,⟨Z2700,Z7738,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u38 38),Z3818,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1214,Z5814,Z1214,Z1214⟩,⟨Z2112,Z6895,Z2112,Z2112⟩,(R u57 Z2916 57)⟩,⟨⟨Z593,Z4180,Z593,Z593⟩,⟨(R u27 Z1404 27),Z6156,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,Z7122,Z2362,Z2362⟩,(R u121 Z3136 121)⟩,⟨⟨(R u80 Z758 80),Z4704,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1554 27),Z6554,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2570,(R (R Z7336 u44 44) u108 108),Z2570,Z2570⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z5083,Z1110,Z1110⟩,⟨(R u104 Z1856 104),Z6763,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2758,(R (R Z7777 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5930,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2163,Z6976,Z2163,Z2163⟩,(R u121 Z2940 121)⟩,⟨⟨Z660,Z4304,Z660,Z660⟩,⟨(R u85 Z1475 85),Z6218,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2394,Z7160,Z2394,Z2394⟩,Z3192⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1596 91),(R (R Z6632 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z7381 u44 44) u108 108),Z2594,Z2594⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z5359 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1901 101),Z6834,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7824 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z481,(R (R Z3992 u8 8) u72 72),Z481,Z481⟩,⟨(R u82 Z1348 82),Z6009,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2221 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z691,Z4508,Z691,Z691⟩,⟨Z1513,Z6277,Z1513,Z1513⟩,⟨Z2431,Z7228,Z2431,Z2431⟩,Z3210⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R (R Z4810 u8 8) u72 72),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u80 Z1649 80),(R (R Z6648 u44 44) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2651,(R (R Z7667 u44 44) u108 108),Z2651,Z2651⟩,Z3378⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨Z1182,(R Z5503 u120 120),Z1182,Z1182⟩,⟨(R u101 Z1998 101),Z6870,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2853 u120 120),Z7849,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4052,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z7056,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3052⟩,⟨⟨(R u80 Z713 80),Z4612,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1537,(R (R Z6507 u44 44) u108 108),Z1537,Z1537⟩,⟨(R u57 Z2497 57),Z7259,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3268⟩,⟨⟨Z999,(R (R Z4850 u8 8) u72 72),Z999,Z999⟩,⟨Z1752,Z6691,Z1752,Z1752⟩,⟨Z2667,Z7703,Z2667,Z2667⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1033,(R (R Z4888 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨(R Z2722 u21 21),(R (R Z7751 u44 44) u108 108),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3824,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1225 u8 8),(R Z5857 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2126,Z6907,Z2126,Z2126⟩,(R u57 Z2927 57)⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨(R u91 Z1424 91),Z6169,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,Z7131,Z2374,Z2374⟩,(R u121 Z3143 121)⟩,⟨⟨Z768,Z4724,Z768,Z768⟩,⟨(R u27 Z1565 27),Z6564,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2577 82),Z7347,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3294⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u85 Z1123 85),Z5163,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1868 u108 108),Z6777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2766,(R (R Z7781 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5965,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2167 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z669 u69 69),(R Z4408 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,Z6223,Z1483,Z1483⟩,⟨Z2403,Z7164,Z2403,Z2403⟩,Z3198⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4794 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1621,(R (R Z6636 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2621,Z7387,Z2621,Z2621⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1140 82),(R Z5378 u120 120),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1970 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2810,(R (R Z7828 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨Z499,(R (R Z4008 u8 8) u72 72),Z499,Z499⟩,⟨Z1356,Z6016,Z1356,Z1356⟩,⟨(R u37 Z2281 37),Z7026,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u80 Z701 80),Z4524,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1523,Z6454,Z1523,Z1523⟩,⟨Z2438,Z7234,Z2438,Z2438⟩,Z3236⟩,⟨⟨(R u27 Z941 27),(R (R Z4815 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6652 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2655,(R (R Z7671 u44 44) u108 108),Z2655,Z2655⟩,Z3385⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3783,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1187 85),Z5742,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6874,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u91 Z548 91),Z4088,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z6100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,Z7062,Z2335,Z2335⟩,(R Z3076 u44 44)⟩,⟨⟨Z722,Z4644,Z722,Z722⟩,⟨Z1541,Z6512,Z1541,Z1541⟩,⟨(R Z2537 u81 81),(R (R Z7274 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3272⟩,⟨⟨(R Z1011 u18 18),(R (R Z4857 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1761 u102 102),Z6698,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2676,(R (R Z7715 u44 44) u108 108),Z2676,Z2676⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1019 82),(R (R Z4865 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1786,Z6713,Z1786,Z1786⟩,⟨Z2687,Z7721,Z2687,Z2687⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3803,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,(R Z5779 u120 120),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z6879,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2864⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),(R (R Z6141 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),(R (R Z7111 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,Z6526,Z1546,Z1546⟩,⟨Z2558,Z7280,Z2558,Z2558⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4895 u8 8) u72 72),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6745,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u101 Z2738 101),Z7759,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1232,(R Z5871 u120 120),Z1232,Z1232⟩,⟨(R Z2140 u44 44),Z6921,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z639,Z4268,Z639,Z639⟩,⟨(R u91 Z1429 91),Z6197,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2381 u102 102),(R (R Z7153 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3172⟩,⟨⟨(R u80 Z809 80),(R (R Z4746 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1580 91),Z6577,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2582 82),Z7364,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5187 u120 120),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z1885 37),Z6823,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2777 u38 38),Z7792,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z459,Z3887,Z459,Z459⟩,⟨Z1307,(R (R Z6001 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z6997,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z678,Z4460,Z678,Z678⟩,⟨Z1501,Z6257,Z1501,Z1501⟩,⟨Z2414,Z7172,Z2414,Z2414⟩,Z3203⟩,⟨⟨(R u82 Z924 82),(R (R Z4800 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1640 80),(R (R Z6641 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2642,(R (R Z7645 u44 44) u108 108),Z2642,Z2642⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨Z1167,Z5405,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6863 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2827,Z7833,Z2827,Z2827⟩⟩,⟨⟨Z508,(R (R Z4028 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1378 91),Z6032,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z7042,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨Z1529,(R (R Z6467 u44 44) u108 108),Z1529,Z1529⟩,⟨(R u104 Z2469 104),Z7245,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3260⟩,⟨⟨(R u91 Z971 91),(R (R Z4829 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6662,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2660,Z7685,Z2660,Z2660⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1026 82),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1799,Z6720,Z1799,Z1799⟩,⟨(R Z2696 u120 120),Z7730,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3814,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1203,(R Z5785 u120 120),Z1203,Z1203⟩,⟨(R u121 Z2102 121),Z6891,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2872⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,⟨(R u27 Z1401 27),Z6146,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),Z7116,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u80 Z754 80),Z4692,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1550,(R (R Z6542 u44 44) u108 108),Z1550,Z1550⟩,⟨(R Z2565 u18 18),Z7289,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u104 Z1850 104),Z6759,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7766,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3859,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5910,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2160,Z6972,Z2160,Z2160⟩,(R u121 Z2937 121)⟩,⟨⟨Z644,Z4292,Z644,Z644⟩,⟨(R Z1469 u21 21),(R (R Z6208 u44 44) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2388,(R (R Z7157 u44 44) u108 108),Z2388,Z2388⟩,Z3180⟩,⟨⟨(R u80 Z816 80),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1590 91),Z6588,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2586 82),(R (R Z7378 u44 44) u108 108),(R u82 Z2586 82),(R u82 Z2586 82)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1132 82),(R Z5323 u120 120),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1896 101),Z6830,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R (R Z7821 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z475,(R (R Z3980 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1344 82),Z6005,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2217 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z688,Z4480,Z688,Z688⟩,⟨Z1507,(R (R Z6268 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2424,(R (R Z7181 u44 44) u108 108),Z2424,Z2424⟩,Z3207⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (R Z4805 u8 8) u72 72),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1645,(R (R Z6645 u44 44) u108 108),Z1645,Z1645⟩,⟨Z2647,Z7650,Z2647,Z2647⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3760,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1178 85),(R Z5414 u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1995 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2847,Z7838,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4043 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z6068,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z7050,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u80 Z710 80),Z4584,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1534,Z6497,Z1534,Z1534⟩,⟨(R u80 Z2477 80),Z7253,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3265⟩,⟨⟨(R Z985 u81 81),(R (R Z4836 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1734 u38 38),Z6676,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2664,(R (R Z7698 u44 44) u108 108),Z2664,Z2664⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1030 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1814,Z6725,Z1814,Z1814⟩,⟨(R u37 Z2703 37),(R (R Z7748 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3820,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1216,(R Z5849 u120 120),Z1216,Z1216⟩,⟨Z2117,Z6901,Z2117,Z2117⟩,(R u57 Z2917 57)⟩,⟨⟨(R u80 Z596 80),Z4184,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1421 91),Z6160,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z7124,Z2367,Z2367⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 Z759 80),(R Z4712 u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1558 27),Z6556,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2571 82),Z7337,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z5084 u120 120),Z1111,Z1111⟩,⟨(R u104 Z1857 104),(R (R Z6772 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2760,(R (R Z7778 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1254,Z5958,Z1254,Z1254⟩,⟨(R Z2164 u108 108),Z6978,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z665 u69 69),Z4308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1476,Z6219,Z1476,Z1476⟩,⟨Z2395,Z7161,Z2395,Z2395⟩,Z3193⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4774 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u91 Z1597 91),(R (R Z6633 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,(R (R Z7382 u44 44) u108 108),Z2600,Z2600⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R Z5369 u120 120),Z1137,Z1137⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6835,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z7825 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z484,(R (R Z3996 u8 8) u72 72),Z484,Z484⟩,⟨(R u82 Z1350 82),Z6010,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2222,(R (R Z7021 u44 44) u108 108),Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 Z698 80),Z4512,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1514,Z6280,Z1514,Z1514⟩,⟨Z2432,(R (R Z7231 u44 44) u108 108),Z2432,Z2432⟩,Z3211⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R (R Z4811 u8 8) u72 72),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u80 Z1651 80),(R (R Z6649 u44 44) u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2652,(R (R Z7668 u44 44) u108 108),Z2652,Z2652⟩,Z3380⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,⟨Z1183,(R Z5505 u120 120),Z1183,Z1183⟩,⟨(R u101 Z1999 101),Z6871,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2854 u120 120),Z7851,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4060,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z6080,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z7057,Z2325,Z2325⟩,(R Z3073 u44 44)⟩,⟨⟨Z714,Z4616,Z714,Z714⟩,⟨Z1538,(R (R Z6508 u44 44) u108 108),Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z7264,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3269⟩,⟨⟨Z1006,(R (R Z4852 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1753,Z6694,Z1753,Z1753⟩,⟨Z2670,(R (R Z7712 u44 44) u108 108),Z2670,Z2670⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3579,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1034,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1034,Z1034⟩,⟨Z1821,Z6737,Z1821,Z1821⟩,⟨(R u101 Z2729 101),(R (R Z7752 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨(R Z1226 u8 8),(R Z5863 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2135,(R (R Z6910 u44 44) u108 108),Z2135,Z2135⟩,(R u57 Z2929 57)⟩,⟨⟨(R u80 Z608 80),(R Z4240 u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1425 91),Z6185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2376 u102 102),Z7133,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨Z770,Z4728,Z770,Z770⟩,⟨(R u27 Z1566 27),(R (R Z6573 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,Z7349,Z2578,Z2578⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1124 85),Z5164,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1878 37),Z6778,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2768,Z7782,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5981,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,Z6986,Z2168,Z2168⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z670 u69 69),Z4424,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),Z6245,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2404,Z7167,Z2404,Z2404⟩,Z3199⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R Z1627 u16 16),(R (R Z6637 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2626,Z7388,Z2626,Z2626⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5379,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6842,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,(R (R Z7829 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z501,(R (R Z4012 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1364 27),Z6020,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2284 37),Z7027,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z702,Z4528,Z702,Z702⟩,⟨Z1524,Z6456,Z1524,Z1524⟩,⟨(R (R Z2458 u16 16) u44 44),Z7238,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3239⟩,⟨⟨(R u27 Z945 27),(R (R Z4817 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6657,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,(R (R Z7672 u44 44) u108 108),Z2656,Z2656⟩,Z3388⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3784,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1188 85),(R Z5747 u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6875,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,Z2858⟩,⟨⟨(R u91 Z550 91),(R Z4108 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z6124,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z7064,Z2336,Z2336⟩,Z3096⟩,⟨⟨Z724,(R Z4660 u120 120),Z724,Z724⟩,⟨Z1542,Z6517,Z1542,Z1542⟩,⟨Z2541,(R (R Z7275 u44 44) u108 108),Z2541,Z2541⟩,Z3273⟩,⟨⟨(R Z1013 u18 18),(R (R Z4858 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1762,Z6699,Z1762,Z1762⟩,⟨Z2677,(R (R Z7716 u44 44) u108 108),Z2677,Z2677⟩,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1021,(R (R Z4866 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1787,Z6714,Z1787,Z1787⟩,⟨Z2688,Z7723,Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1199,Z5780,Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z6880,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2866⟩,⟨⟨Z560,Z4144,Z560,Z560⟩,⟨(R u27 Z1398 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),Z7112,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u80 Z751 80),(R Z4680 u120 120),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1547,Z6528,Z1547,Z1547⟩,⟨Z2562,Z7282,Z2562,Z2562⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u104 Z1845 104),Z6753,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 Z2740 101),Z7763,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z326,Z3840,Z326,Z326⟩,⟨Z1238,Z5874,Z1238,Z1238⟩,⟨Z2148,Z6922,Z2148,Z2148⟩,(R u121 Z2934 121)⟩,⟨⟨Z640,Z4272,Z640,Z640⟩,⟨(R u91 Z1430 91),(R (R Z6205 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R (R Z7154 u44 44) u108 108),Z2382,Z2382⟩,Z3173⟩,⟨⟨(R u80 Z810 80),(R (R Z4752 u8 8) u72 72),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1584 91),Z6580,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2583 82),Z7366,(R u82 Z2583 82),(R u82 Z2583 82)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1129 85),(R Z5189 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6824,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7818 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z463,Z3888,Z463,Z463⟩,⟨(R Z1329 u18 18),(R (R Z6002 u44 44) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2194 u44 44),Z7000,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z679,Z4464,Z679,Z679⟩,⟨Z1503,(R (R Z6265 u44 44) u108 108),Z1503,Z1503⟩,⟨Z2418,Z7176,Z2418,Z2418⟩,Z3204⟩,⟨⟨(R u82 Z925 82),(R (R Z4802 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1642 80),(R (R Z6642 u44 44) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2644,Z7646,Z2644,Z2644⟩,Z3353⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,⟨(R u85 Z1175 85),(R Z5408 u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6864 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2829,Z7834,Z2829,Z2829⟩⟩,⟨⟨Z509,(R (R Z4032 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1379 91),Z6056,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R (R Z7046 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨Z1530,(R (R Z6468 u44 44) u108 108),Z1530,Z1530⟩,⟨(R u104 (R u80 Z2470 80) 104),Z7246,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3262⟩,⟨⟨(R u91 Z979 91),(R (R Z4833 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,Z6664,Z1712,Z1712⟩,⟨Z2661,(R (R Z7690 u44 44) u108 108),Z2661,Z2661⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1027 82),(R (R Z4873 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1811,Z6721,Z1811,Z1811⟩,⟨(R Z2698 u120 120),(R (R Z7734 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3816,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1206,Z5796,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z6892,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2874⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4164,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z6148,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2356,Z7119,Z2356,Z2356⟩,(R u57 Z3118 57)⟩,⟨⟨(R u80 Z755 80),(R Z4696 u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1551,(R (R Z6543 u44 44) u108 108),Z1551,Z1551⟩,⟨(R Z2567 u18 18),Z7290,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z4902 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u104 Z1851 104),Z6760,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2753,Z7767,Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3860,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5918,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2161,Z6973,Z2161,Z2161⟩,(R u121 Z2938 121)⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨Z1470,Z6209,Z1470,Z1470⟩,⟨Z2389,Z7158,Z2389,Z2389⟩,Z3183⟩,⟨⟨(R u80 Z819 80),(R (R Z4765 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1591 91),(R (R Z6629 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2587 82),(R (R Z7379 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1134 82),(R Z5336 u120 120),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1898 101),(R (R Z6832 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7822 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z478,(R (R Z3984 u8 8) u72 72),Z478,Z478⟩,⟨Z1345,Z6007,Z1345,Z1345⟩,⟨(R Z2219 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z689,(R Z4500 u120 120),Z689,Z689⟩,⟨Z1508,Z6269,Z1508,Z1508⟩,⟨Z2429,Z7182,Z2429,Z2429⟩,Z3208⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z4808 u8 8) u72 72),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u80 Z1646 80),(R (R Z6646 u44 44) u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2648,Z7651,Z2648,Z2648⟩,Z3375⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,(R Z5460 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1996 101),(R (R Z6868 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z7840,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4044 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1383 91),(R (R Z6073 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z7051,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u80 Z711 80),Z4592,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1535,(R (R Z6505 u44 44) u108 108),Z1535,Z1535⟩,⟨(R u104 (R u80 Z2481 80) 104),Z7254,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3266⟩,⟨⟨Z989,(R (R Z4837 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1735 u38 38),Z6684,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z7699,Z2665,Z2665⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1031 82),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1815,Z6726,Z1815,Z1815⟩,⟨(R u37 Z2706 37),(R (R Z7749 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3821,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1219,(R Z5853 u120 120),Z1219,Z1219⟩,⟨Z2122,Z6905,Z2122,Z2122⟩,(R u57 Z2925 57)⟩,⟨⟨(R u80 Z602 80),Z4188,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1422 91),Z6164,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,Z7126,Z2368,Z2368⟩,(R u121 Z3138 121)⟩,⟨⟨Z761,(R Z4716 u120 120),Z761,Z761⟩,⟨(R u27 Z1559 27),Z6558,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2573,Z7343,Z2573,Z2573⟩,Z3291⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1115,Z5101,Z1115,Z1115⟩,⟨Z1860,Z6773,Z1860,Z1860⟩,⟨Z2762,(R (R Z7779 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5960,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2165 u108 108),Z6979,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z666 u69 69),Z4328,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1481 85),Z6220,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2398,Z7162,Z2398,Z2398⟩,Z3194⟩,⟨⟨(R u80 Z826 80),(R (R Z4789 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u91 Z1598 91),(R (R Z6634 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z7384,Z2616,Z2616⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1138 82),Z5376,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1958,Z6836,Z1958,Z1958⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7826 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z488,(R (R Z4000 u8 8) u72 72),Z488,Z488⟩,⟨(R u82 Z1351 82),Z6011,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2276,Z7023,Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R u80 Z699 80),Z4516,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1516,Z6289,Z1516,Z1516⟩,⟨Z2433,Z7232,Z2433,Z2433⟩,Z3219⟩,⟨⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨(R u80 Z1652 80),(R (R Z6650 u44 44) u108 108),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2653,(R (R Z7669 u44 44) u108 108),Z2653,Z2653⟩,Z3382⟩⟩,⟨⟨⟨Z183,Z3776,Z183,Z183⟩,⟨Z1184,Z5661,Z1184,Z1184⟩,⟨(R u101 Z2000 101),Z6872,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z544 91),Z4072,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z6084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z7059,Z2329,Z2329⟩,Z3074⟩,⟨⟨Z715,Z4620,Z715,Z715⟩,⟨Z1539,Z6509,Z1539,Z1539⟩,⟨(R u121 Z2519 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3270⟩,⟨⟨Z1008,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1008,Z1008⟩,⟨(R Z1759 u102 102),Z6696,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2673,(R (R Z7713 u44 44) u108 108),Z2673,Z2673⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z1035,(R (R Z4891 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1822,(R (R Z6741 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u101 Z2732 101),(R (R Z7753 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5865 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2136,Z6911,Z2136,Z2136⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z615 u108 108),Z4244,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),Z6189,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2377 u102 102),(R (R Z7138 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z3150 121)⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨(R u27 Z1570 27),(R (R Z6574 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2579,Z7350,Z2579,Z2579⟩,Z3302⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3649,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 Z1125 85),(R Z5174 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1879 37),Z6819,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z7784,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5985,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2169 u108 108),Z6992,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨(R u85 Z1493 85),Z6249,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,Z7168,Z2406,Z2406⟩,Z3200⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R (R Z4796 u8 8) u72 72),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R Z1629 u16 16),(R (R Z6638 u44 44) u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2632,Z7392,Z2632,Z2632⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z5399 u120 120),Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R (R Z6849 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,(R (R Z7830 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z504,(R (R Z4016 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1368 27),Z6022,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z7031,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z703,Z4532,Z703,Z703⟩,⟨Z1525,Z6457,Z1525,Z1525⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R Z7241 u44 44) u108 108),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3245⟩,⟨⟨(R u27 Z947 27),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6658,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2657,Z7673,Z2657,Z2657⟩,Z3390⟩⟩,⟨⟨⟨Z191,Z3786,Z191,Z191⟩,⟨(R u85 Z1189 85),Z5750,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6876,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,Z2860⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,Z6128,Z1394,Z1394⟩,⟨Z2342,Z7065,Z2342,Z2342⟩,(R Z3099 u108 108)⟩,⟨⟨Z735,Z4664,Z735,Z735⟩,⟨Z1543,Z6518,Z1543,Z1543⟩,⟨Z2544,(R (R Z7276 u44 44) u108 108),Z2544,Z2544⟩,Z3274⟩,⟨⟨Z1014,(R (R Z4860 u8 8) u72 72),Z1014,Z1014⟩,⟨(R Z1763 u102 102),Z6700,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2681,(R (R Z7717 u44 44) u108 108),Z2681,Z2681⟩,Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32459 ok32459)
