import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743073) (lf 120959567364166) (lf 57349)) (node (lf 29139809902627) (lf 123155906297886) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329633) (lf 8191291194421656813580) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 756688309476966532) (lf 3424537) (lf 8707854098070271393852) (lf 756688309476966532)) (node (lf 97318121808009) (lf 123158724870216) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953868501719538221060) (lf 9298239982621621616704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130857387475110) (lf 8191237152325639897102) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 31338296188937) (lf 3375433) (lf 8781713149551467921500) (lf 31338296188937)) (node (lf 62125695672361) (lf 6420241642551826022428) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 8781532969282489057306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52229017165839) (lf 3359091) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 16711950537) (lf 7674539165976971395084) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 9445795903220870905888) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 141304359002337) (lf 1818718) (lf 1335443)) (node (lf 95119098552453) (lf 136350717116456) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 8855446057362144362542) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 8781713105571002810380) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 94568470126724) (lf 3227941) (lf 9445669822222513602628) (lf 94568470126724)) (node (lf 59927477723173) (lf 131955757547606) (lf 59927477723173) (lf 59927477723173)) (node (lf 126457260597382) (lf 9372081013107238862932) (lf 126457260597382) (lf 126457260597382)) (node (lf 13429788193594314408036) (lf 8707854072781503954958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 102815008792731) (lf 3359063) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607917) (lf 8855220867485170778140) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 7231970428395444469768) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731607728) (lf 8781650062872800903194) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 122608365609119) (lf 3416479) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 8781370831999322030092) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 8707655926492527198244) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074117765) (lf 9482770506747171569856) (lf 107763951239216) (lf 11074117765)) (node (lf 2751782947) (lf 102266258800686) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268288176160) (lf 8855401024664405458996) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106993846205060452603936802) (lf 8781370833098833657870) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 14161207443) (lf 3391797) (lf 114362497499206) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 136355548954736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 9372081032898448162936) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 7305631313796454940698) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 3318163) (lf 33537051025421) (lf 33537051025421)) (node (lf 134153036562613) (lf 8265006121918684200988) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832804037) (lf 8191345235418162102280) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 8117360113933724549152) (lf 2007157) (lf 2007157))) (node (node (lf 35736342749209) (lf 85772107743256) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 9150539916047970631720) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441811996) (lf 120955675049996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 8191345250811324891172) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 8781650074967428808752) (lf 13355835527)) (node (lf 26940786663461) (lf 109963645616186) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197695665) (lf 9150620990736868098106) (lf 141300197695665) (lf 141300197695665)) (node (lf 134705543946405) (lf 129751902421006) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5838675991) (lf 3350935) (lf 120960238452816) (lf 5838675991)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1941701) (lf 8117206978352254140424) (lf 1941701) (lf 1941701)) (node (lf 140203907735727) (lf 122056126218266) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386186381) (lf 3539303) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 9298122869240100470812) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 5903597691702104670220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 8117504229121800667168) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677893785) (lf 105563585773596) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138605) (lf 7379562415175108132908) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 8707709956493916209164) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824415) (lf 129754184122416) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 90119) (lf 70926889590881) (lf 130855172161606) (lf 90119)) (node (lf 55528894308389) (lf 138549069316126) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 9372026947921477763116) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 8191345237617185357836) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 900812294652502150) (lf 3277083) (lf 130854501072956) (lf 900812294652502150)) (node (lf 792726454291169416) (lf 136352864600136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15369674949) (lf 9372081002112122585152) (lf 15369674949) (lf 15369674949)) (node (lf 7449960547) (lf 9445615749340171108366) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893321) (lf 3195211) (lf 140752387571806) (lf 10268893321)) (node (lf 11216124826914795126824) (lf 7379472334386467536924) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716473473078771784) (lf 114358336749576) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 141303419363565) (lf 8781541976481743814682) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 52228882882575) (lf 3252619) (lf 52228882882575) (lf 52228882882575)) (node (lf 1414197357364871227) (lf 9150341752166807830558) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1117015867253227720) (lf 8707556834106585333772) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 108862657576996) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 73733) (lf 141304358969537) (lf 1949806) (lf 73733)) (node (lf 125905424130181) (lf 98967589650476) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 7379535397975390371892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101304993) (lf 6936669404126758780942) (lf 15101304993) (lf 15101304993))) (node (node (lf 9961593105863866925062) (lf 3424553) (lf 8781641078763290329156) (lf 9961593105863866925062)) (node (lf 90673421238059478307602444) (lf 125359358771296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 9298240000213807661152) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788193594314358828) (lf 8707863079980758712334) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86871888846994) (lf 3490135) (lf 86871888846994) (lf 86871888846994)) (node (lf 1080961229026328744) (lf 6862999529118679597084) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134419) (lf 8191237149027105013768) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 140747824168986) (lf 958547) (lf 958547))) (node (node (lf 122606218076303) (lf 3359103) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311931) (lf 8264925063722461151272) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 6936714439023520940044) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8117414159328276348964) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 8191246178216592326704) (lf 1006706695)) (node (lf 6912598055) (lf 131953073193006) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 8265006138411358617658) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 7231862345302922264590) (lf 1876069) (lf 1876069))) (node (node (lf 5704458259) (lf 3408183) (lf 8707854103567829532742) (lf 5704458259)) (node (lf 61026184060943) (lf 139654620758136) (lf 61026184060943) (lf 61026184060943)) (node (lf 936859236700815496) (lf 6493884492663606050824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 8781370839695903424538) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (node (lf 516119) (lf 7822320292945868685340) (lf 516119) (lf 516119)) (node (lf 52232641470535) (lf 9445723832432693313544) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 8191201133424225517600) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570745373) (lf 9298167911833444024360) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 130851279847436) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 122056797306916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 8781713125362212110384) (lf 40134926082057)) (node (lf 26940786647049) (lf 126456320278586) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 9372026955618059157562) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820014244) (lf 8117360104038119899150) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10268893319) (lf 3522881) (lf 8781650092559614853200) (lf 10268893319)) (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1941645) (lf 8781289765007005958152) (lf 1941645) (lf 1941645)) (node (lf 139654084812974) (lf 8117360110635189665818) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 121508719763613) (lf 3195245) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825541145) (lf 9150593952646429409308) (lf 3825541145) (lf 3825541145)) (node (lf 15101255881) (lf 7231763265011608305676) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040562678857908) (lf 8191345248612301635616) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 864779649745649816) (lf 123155772080156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 8191237151226128269324) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153061709118554302) (lf 108864268189756) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 286739) (lf 70926889394241) (lf 129756331606096) (lf 286739)) (node (lf 88255274414894044026257412) (lf 102265856147496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 7084360467899201519662) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976316379168) (lf 9445723834631716569100) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 221195) (lf 3490079) (lf 108864805060676) (lf 221195)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 8855464092651374805076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722712165) (lf 108861181181966) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 12416393353) (lf 3178833) (lf 140753327095916) (lf 12416393353)) (node (lf 97318524526761) (lf 8486276978811053899804) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271053890756680) (lf 129751499767816) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507191877809) (lf 9445669799132769419290) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521357615255) (lf 3449251) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528627387) (lf 9297942726354516951070) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867253129368) (lf 6493974566855176880140) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 1343524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 141304224751809) (lf 140753461313646) (lf 2483134469)) (node (lf 125906229436549) (lf 116559775957036) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862583857) (lf 9297996781644673400884) (lf 70922862583857) (lf 70922862583857)) (node (lf 17248821409) (lf 9445426598155821203470) (lf 17248821409) (lf 17248821409))) (node (node (lf 11678113926) (lf 3359023) (lf 8781650085962545086532) (lf 11678113926)) (node (lf 103915728511117) (lf 138553498501216) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142154308) (lf 9372081019704308629600) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16980517101) (lf 130851414065166) (lf 16980517101) (lf 16980517101))) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 8117459179931387346952) (lf 5704933445) (lf 5704933445)) (node (lf 1666398940121808978) (lf 90170691190816) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 7010483411371519295630) (lf 3473791) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 9150422822457658785832) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 8707601870102859120652) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768221) (lf 8117450188125295378468) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2617368583) (lf 3326211) (lf 8191291214212866113584) (lf 2617368583)) (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 9371810782835944980538) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418382426148) (lf 8781388847497343172622) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 5704687645) (lf 3522871) (lf 8707863110767084290118) (lf 5704687645)) (node (lf 11142328850567662002214) (lf 6862999526919656341528) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745539) (lf 8190984947447971807240) (lf 745539) (lf 745539)) (node (lf 69826438324271) (lf 7305649328194964455450) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51131384602653) (lf 3391845) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 9445732839631948070920) (lf 14967038163) (lf 14967038163)) (node (lf 7852564565) (lf 8117450185926272122912) (lf 7852564565) (lf 7852564565))) (node (node (lf 10625756967207516225564) (lf 138548666662936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 9372080988917983051816) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690034719) (lf 8117360102938608271372) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093889002893577404478) (lf 140748495257636) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 9740205152083657170950) (lf 3260687) (lf 107764756545596) (lf 9740205152083657170950)) (node (lf 10920724719606218145828) (lf 139650460008506) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602263833815416992) (lf 8265042170506912530496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1612345298024710182) (lf 8781442890692871716878) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 10671546503) (lf 3227973) (lf 140751448047696) (lf 10671546503)) (node (lf 1450033) (lf 6862945485923151052828) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 8707556831907562078216) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 7231970438291049119770) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 8117414157133615939724) (lf 3162479) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622761) (lf 9150611967044938924060) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 78074720927756) (lf 14430052505) (lf 14430052505)) (node (lf 206716776947768) (lf 9445723845626832846880) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 1008911880453079192) (lf 136349911810076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905906333) (lf 9298059827641410191404) (lf 139100905906333) (lf 139100905906333)) (node (lf 1144037465621446814) (lf 9445615748240659480588) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 1802332) (lf 1204357)) (node (lf 125905424130211) (lf 123156577386536) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 9445732841830971326476) (lf 15101321425) (lf 15101321425))) (node (node (lf 1206988890263601156) (lf 3244321) (lf 8117504248913009967172) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 138552693194836) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007083520135) (lf 9298239993616737894484) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930661) (lf 114358739402766) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85232590831888008332066826) (lf 3293521) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030849705) (lf 9371720694350722990108) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 7674638242969750470664) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 8781641055673546145818) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521357582479) (lf 3187075) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705696443) (lf 9298113863140357341214) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255152219) (lf 8117288045344570212364) (lf 8255152219) (lf 8255152219)) (node (lf 70926889492573) (lf 7231916400593078714404) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630814725) (lf 141303956119745) (lf 7305793455477668479024) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 131952938975276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 8855301945472603127860) (lf 70922862567457) (lf 70922862567457)) (node (lf 7181475939) (lf 8117288046444081840142) (lf 7181475939) (lf 7181475939))) (node (node (lf 188435) (lf 3178801) (lf 140750642741316) (lf 188435)) (node (lf 130304812884133) (lf 138553766936676) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9372081023002843512934) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 9445804900524521013262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51129505521691) (lf 3342685) (lf 51129505521691) (lf 51129505521691)) (node (lf 134702591025317) (lf 9150422815860589019164) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 114358336749576) (lf 7852433477) (lf 7852433477)) (node (lf 2056419) (lf 114359947362336) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843072142) (lf 10469531676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977629) (lf 9371810772940340330536) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 103363488743436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 108862657576996) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 8707854091473201627184) (lf 11208302727)) (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 9150539925943575281722) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 108861181181966) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10182981059645553131524) (lf 3473723) (lf 140750776959046) (lf 10182981059645553131524)) (node (lf 131403519221927) (lf 9372026936926361485336) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810641) (lf 9445363544462503018504) (lf 1810641) (lf 1810641)) (node (lf 110621361578709332567638062) (lf 107762474844186) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51131384569869) (lf 3408231) (lf 51131384569869) (lf 51131384569869)) (node (lf 104465954029718) (lf 9298113862040845713436) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430036119) (lf 8781713103371979554824) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 9445615759235775758368) (lf 16712114389) (lf 16712114389))) (node (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665309) (lf 9297969755648862617644) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364451359) (lf 7231970430594467725324) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985967) (lf 114361021104176) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92919001325701) (lf 3227925) (lf 108864268189756) (lf 92919001325701)) (node (lf 97318121824421) (lf 136352327729216) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 9298167925027583557696) (lf 811075) (lf 811075)) (node (lf 131407143297191) (lf 103363622961166) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253401) (lf 3162439) (lf 9445732885811436437596) (lf 1253401)) (node (lf 35737416622121) (lf 8855193845887406506012) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 8117288043145546956808) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202545) (lf 7674728324857902694426) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18144022454287) (lf 3309935) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 9298194926834138529820) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 5903651734897633214476) (lf 15101239449) (lf 15101239449)) (node (lf 140754200461496) (lf 129753110380576) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 11208532131) (lf 94568603549726) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 9298113870836938735660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 8707754992490189996044) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 1605700) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155653) (lf 70927023743041) (lf 122059079008326) (lf 155653)) (node (lf 55528088969251) (lf 125354929586206) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 114358605185036) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 900803497552822404) (lf 3473689) (lf 122058407919676) (lf 900803497552822404)) (node (lf 101716168319113) (lf 125357748158536) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940559313576148996) (lf 9372026958916594040896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330428900450345598984) (lf 3457353) (lf 9445804943405474496604) (lf 10330428900450345598984)) (node (lf 62126769446957) (lf 6641602571436743295004) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 96766150443016) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926083956785) (lf 9445615755937240875034) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 17044242358287) (lf 3391859) (lf 17044242358287) (lf 17044242358287)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101141145) (lf 8117261023746805940236) (lf 15101141145) (lf 15101141145)) (node (lf 8523833435) (lf 96768029491236) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 89070240841860) (lf 141304359002305) (lf 129757271130206) (lf 89070240841860)) (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 9298276001523035996206) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 9445795892225754628108) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1171471) (lf 3309861) (lf 8191345268403510935620) (lf 1171471)) (node (lf 59926403915789) (lf 136353804124246) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789254) (lf 8855464099248444571744) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429734148749317144620) (lf 8781641049076476379150) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607913) (lf 9150368772665060474908) (lf 132504104607913) (lf 132504104607913)) (node (lf 102157552558725185994768402) (lf 103363220307976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011597390000) (lf 9445732849527552720922) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 87421577519247) (lf 3441021) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 7822194198753371848744) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961242) (lf 9445453618654073847820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8781442902787499622436) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221798021) (lf 9482770506746634698944) (lf 8707746005082144538672) (lf 13221798021)) (node (lf 3154452519) (lf 105564793733166) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 8855446060660679245876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 90169483231246) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161240211) (lf 3473717) (lf 8781587036667273412678) (lf 14161240211)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 5239505895649074839560) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 8117288053041151606810) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 51129237069837) (lf 3342687) (lf 51129237069837) (lf 51129237069837)) (node (lf 134152768102564) (lf 9150449837458353291292) (lf 134152768102564) (lf 134152768102564)) (node (lf 16443416773) (lf 120955406614536) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 96767761055776) (lf 8389599349) (lf 8389599349))) (node (node (lf 53328528793625) (lf 94568200896536) (lf 53328528793625) (lf 53328528793625)) (node (lf 33538661785629) (lf 9298113868637915480104) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218709) (lf 122055186694156) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 120957285662756) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 129754184122416) (lf 13355901063)) (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695649) (lf 9298194943326812946490) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820260036) (lf 140747018862606) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5838725143) (lf 3375425) (lf 8781641085360360095824) (lf 5838725143)) (node (lf 131404458745999) (lf 8264852999531353325596) (lf 131404458745999) (lf 131404458745999)) (node (lf 1613965) (lf 8190993954647226564616) (lf 1613965) (lf 1613965)) (node (lf 140203773452463) (lf 1261594) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 3441003) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543145) (lf 9371909845535072895004) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 6051171644292049518604) (lf 14430150857) (lf 14430150857)) (node (lf 16443547861) (lf 8191291205416773091360) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863938201) (lf 109961632350236) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138589) (lf 8265006130714777223212) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424395685918) (lf 7305793435686459179020) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824383) (lf 130853695766576) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155655) (lf 70926889590849) (lf 120960238452816) (lf 155655)) (node (lf 55528894341157) (lf 139648580960286) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 9298276000423524368428) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450695248) (lf 120955675049996) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 900812294652502148) (lf 3326235) (lf 140750105870396) (lf 900812294652502148)) (node (lf 828755251310133384) (lf 138551887888456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276696404100) (lf 8855446071655795523656) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8255299691) (lf 7674737325460087685134) (lf 8255299691) (lf 8255299691))) (node (node (lf 101715631349897) (lf 3260747) (lf 8781713150650979549278) (lf 101715631349897)) (node (lf 11216124835161333678124) (lf 7822194192156302082076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513262256791076936) (lf 120955406614536) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192107185) (lf 8117504225823265783834) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52231030431759) (lf 3375481) (lf 52231030431759) (lf 52231030431759)) (node (lf 11585104751533025091610) (lf 9297915704756752678942) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1008923978503880856) (lf 8781343810401557757964) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 114360215797796) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 2097280) (lf 2483101701)) (node (lf 99517413499013) (lf 102266124582956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7896044232040197341236) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 8117261024846317568014) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9961593105864873598986) (lf 3457321) (lf 9445723865418042146884) (lf 9961593105864873598986)) (node (lf 103915728511141) (lf 126458870415456) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 9372026976508780085344) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091621) (lf 8781650056275731136526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 102265185861787) (lf 3539287) (lf 102265185861787) (lf 102265185861787)) (node (lf 1080969475564880044) (lf 7084360458003596869660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 117661972979858) (lf 107761266884616) (lf 117661972979858) (lf 117661972979858)) (node (lf 1007715) (lf 8781713113267584204826) (lf 1007715) (lf 1007715))) (node (node (lf 122608365592731) (lf 3383707) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504365) (lf 9297942731852075089960) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 7231862344203410636812) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 103365099356196) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 108863462883376) (lf 2617319431)) (node (lf 11342766243) (lf 136351119769646) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744829) (lf 8486367067296275890234) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162520133) (lf 8191093037137563779086) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 3557007385) (lf 3424567) (lf 8781641079862801956934) (lf 3557007385)) (node (lf 61026049777679) (lf 139654889193596) (lf 61026049777679) (lf 61026049777679)) (node (lf 745551) (lf 7231754255613330292744) (lf 745551) (lf 745551)) (node (lf 62129856897071) (lf 9445453626350655242266) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103722518) (lf 8265042150715703230492) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540282755446358038) (lf 122054918258696) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389566565) (lf 103364830920736) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 9371954888128416448552) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135030266232471708) (lf 140746884644876) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872510601273245884) (lf 8781650068370359042084) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9740061028098481635332) (lf 3162383) (lf 7305793462074738245692) (lf 9740061028098481635332)) (node (lf 31338833158153) (lf 131953878499386) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595545760) (lf 9298276008120105762874) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 8191147080333092323342) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3547567) (lf 9445732879214366670928) (lf 14429659287)) (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1062970472298741900) (lf 9445372551661757775880) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1144046262788341934) (lf 8191147086930162090010) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 846764701413228684) (lf 3244397) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639529) (lf 9298167905236374257692) (lf 8120639529) (lf 8120639529)) (node (lf 16711950551) (lf 7305550241306580729868) (lf 16711950551) (lf 16711950551)) (node (lf 206716776947828) (lf 120957017227296) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1008894837821505688) (lf 125354795368476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472861) (lf 9371810775139363586092) (lf 139101174472861) (lf 139101174472861)) (node (lf 139653010940118) (lf 107761535320076) (lf 139653010940118) (lf 139653010940118)) (node (lf 1153061709118423230) (lf 120958896275516) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 548883) (lf 70926621089889) (lf 130855843250256) (lf 548883)) (node (lf 88255274414894044227608580) (lf 105564391079976) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96114251527134608856825886) (lf 7084387489496965791790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321437) (lf 122055186694156) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155085) (lf 3522847) (lf 8707755023276515573828) (lf 1155085)) (node (lf 33538393350181) (lf 126458065109076) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 9298185950421209350228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 8707754993589701623822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 828750302635278472) (lf 3211601) (lf 140753461313646) (lf 828750302635278472)) (node (lf 106114751783085) (lf 8855211860285916020764) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347153) (lf 8191345245313766752282) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88521357615247) (lf 3473785) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393243) (lf 8855337962174994251806) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867118911640) (lf 6936696424625011425292) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889607261) (lf 129753378816036) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4630618117) (lf 141304224686273) (lf 7231970450385677025328) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 117659287601196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 9371783757939645825076) (lf 35738222010401) (lf 35738222010401)) (node (lf 141302345375905) (lf 87970459942926) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11678236815) (lf 3440943) (lf 9445732872617296904260) (lf 11678236815)) (node (lf 130304812916909) (lf 139653010145376) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101424440460528091144) (lf 9298240002412830916708) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104396091565) (lf 140747018862606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214830107) (lf 3244381) (lf 2214830107) (lf 2214830107)) (node (lf 4094074917) (lf 8264979100320919928860) (lf 4094074917) (lf 4094074917)) (node (lf 64327672045637) (lf 108860778528776) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056437) (lf 103364830920736) (lf 2056437) (lf 2056437))) (node (node (lf 8191075032088930599054) (lf 3506559) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860077) (lf 9297996775047603634216) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 8781388846397831544844) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768189) (lf 8191237164420267802660) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 114361021104176) (lf 4764852231)) (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 8855337977568157040698) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 9445471634152094990350) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10182836931263069306884) (lf 3359035) (lf 8781650087062056714310) (lf 10182836931263069306884)) (node (lf 91277957943850287122137102) (lf 9297996766251510611992) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 76974940848136) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 8191093043734633545754) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4093878285) (lf 3424613) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 8412670146501176623132) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 129751499767816) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 8191237162221244547104) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756967207516209176) (lf 139648178307096) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 6862999537914772619308) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 8191147079233580695564) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093889002893577273406) (lf 103365904662576) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 8781532987974186729532) (lf 9740205152083657170948)) (node (lf 10920688686960707141640) (lf 109964048269376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 565315) (lf 8412616123096857378880) (lf 565315) (lf 565315)) (node (lf 1612349146650951718) (lf 7231970431693979353102) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 14429708439) (lf 3260741) (lf 122060555403356) (lf 14429708439)) (node (lf 26941189365801) (lf 7822176177757792567324) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 8781343808202534502408) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 8117414153830718210074) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 990895282651873420) (lf 3211631) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 9298185919634883772444) (lf 12416622745) (lf 12416622745)) (node (lf 16711868569) (lf 8707502790911056789516) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 122056528871456) (lf 17249018101) (lf 17249018101))) (node (node (lf 1008911880453062808) (lf 138548935098396) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697964) (lf 7896161321232462676012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139652943757470) (lf 8117459182130410602508) (lf 139652943757470) (lf 139652943757470)) (node (lf 70927023841401) (lf 114362363281476) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 116061638510497148122693696) (lf 129757136912476) (lf 1335429)) (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 9298023799943902789678) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 129751768203276) (lf 17248821471) (lf 17248821471))) (node (node (lf 1206988891270258698) (lf 3277089) (lf 8191291225207982391364) (lf 1206988891270258698)) (node (lf 59927477755949) (lf 139652204838996) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 9372026969911710318676) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722662957) (lf 9445669792535699652622) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85232590957989897477251082) (lf 3342673) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607919) (lf 6862972507520915324956) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430984) (lf 8117360100739585015816) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011731837136) (lf 9445723842328297963546) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 122606352326807) (lf 3219847) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126004373065261210) (lf 9298194927933650157598) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869851) (lf 8191075021639542636556) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 7305703376888051138596) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 9463472261) (lf 141303419248833) (lf 7674728336952530599984) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 9298023803242437673012) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181492323) (lf 8191075022739054264334) (lf 7181492323) (lf 7181492323))) (node (node (lf 221203) (lf 3211569) (lf 8781713136357328388164) (lf 221203)) (node (lf 1062946280693858444) (lf 131956831289446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 110514274869385) (lf 9298276037806919712880) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 87971265249306) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946378253) (lf 3162463) (lf 1946378253) (lf 1946378253)) (node (lf 134702859460773) (lf 9297996768450533867548) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879364) (lf 8707800026287440527368) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056403) (lf 120957017227296) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 8412616109902717845544) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 107761535320076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 8707755005684329529380) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 8781641067768174051376) (lf 13355786375)) (node (lf 15503515783) (lf 138550545711156) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 9298113878533520130106) (lf 141300197728433) (lf 141300197728433)) (node (lf 125909316706469) (lf 114358739402766) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981059645553180676) (lf 3522875) (lf 8781713137456840015942) (lf 10182981059645553180676)) (node (lf 105015240155279) (lf 6346391615862070296604) (lf 105015240155279) (lf 105015240155279)) (node (lf 1941713) (lf 5682236760618164142088) (lf 1941713) (lf 1941713)) (node (lf 110621361578709332299202606) (lf 108861986488346) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88521223397517) (lf 3424615) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 9371900838335818137628) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631495) (lf 9445795890026731372552) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8191246169420499304480) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910169) (lf 95667980976156) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399599773) (lf 7084387488397454164012) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364418591) (lf 7305757406889440149516) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 120958090969136) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187370117) (lf 3277077) (lf 8781541995173441486908) (lf 110511187370117)) (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 130857387704518) (lf 7305793436785970806798) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 2214797321) (lf 3211591) (lf 129757136912476) (lf 2214797321)) (node (lf 62125695688745) (lf 9150341751067296202780) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449862223) (lf 87970057289736) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 8117450182627737239578) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 52229017165851) (lf 3441009) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 9150666010240467468316) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 6936669403027247153164) (lf 16711852233) (lf 16711852233)) (node (lf 2056315) (lf 130852622024736) (lf 2056315) (lf 2056315))) (node (node (lf 15235063971) (lf 102265185058846) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 9371900847131911159852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690051105) (lf 8781541968785162420236) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808625) (lf 129755526299716) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 286725) (lf 70927023611969) (lf 1622086) (lf 286725)) (node (lf 29140078370853) (lf 131951999451166) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 53332555735073) (lf 8707800028486463782924) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900812293645844612) (lf 3162395) (lf 8781650081564498575420) (lf 900812293645844612)) (node (lf 101716705222793) (lf 126457259802696) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 9298276011418640646208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742819) (lf 8707745986390446866446) (lf 7315742819) (lf 7315742819))) (node (node (lf 88520954929289) (lf 3490121) (lf 129757271130206) (lf 88520954929289)) (node (lf 62126769446953) (lf 6862963500321660567580) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 107761266884616) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242032) (lf 7674737332057157451802) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 52228882915351) (lf 3473779) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 8191048000041778364428) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 103365099356196) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1089541) (lf 141304358969585) (lf 130856782774366) (lf 1089541)) (node (lf 99517145063557) (lf 139649252048936) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 9445804899425009385484) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961448981879698046982) (lf 3375401) (lf 120959433146436) (lf 9961448981879698046982)) (node (lf 59927477723149) (lf 138552827412566) (lf 59927477723149) (lf 59927477723149)) (node (lf 126458200121478) (lf 9298185957018279116896) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429788193594314407980) (lf 9445723835731228196878) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 102815008776339) (lf 3424599) (lf 102815008776339) (lf 102815008776339)) (node (lf 864788446912544936) (lf 9297942725255005323292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150867) (lf 7305793433487435923464) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 129752707727386) (lf 1007733) (lf 1007733))) (node (node (lf 122606218076311) (lf 3473789) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738222026797) (lf 8855211866882985787432) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 7231970443788607258660) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 882795696314450053) (lf 9482770504547611443392) (lf 8781532981377116962864) (lf 882795696314450053)) (node (lf 6912548903) (lf 109962840309806) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228420168508112928) (lf 9298167918430513791028) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15504007331) (lf 6493992582353198022670) (lf 15504007331) (lf 15504007331))) (node (node (lf 115459056910483) (lf 3522869) (lf 8191345269503022563398) (lf 115459056910483)) (node (lf 26941189316623) (lf 139654083887216) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 5903588682303826657288) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574827) (lf 87971265249306) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51131384569883) (lf 3375457) (lf 51131384569883) (lf 51131384569883)) (node (lf 134153036538020) (lf 9298023790048298139676) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269653364932) (lf 8707854069482969071624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131109) (lf 8781442900588476366880) (lf 8121131109) (lf 8121131109))) (node (node (lf 35736342732825) (lf 105563317338136) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 9371900844932887904296) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218653) (lf 1146892) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8707854084876131860516) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3260685) (lf 130853695766576) (lf 13356032135)) (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197630113) (lf 9150666026733141884986) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062975421309026468) (lf 7231916388498450808846) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10268893331) (lf 3440961) (lf 9445723872015111913552) (lf 10268893331)) (node (lf 855780697969049742) (lf 8412426952121298173980) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1941725) (lf 78074452492296) (lf 1941725) (lf 1941725)) (node (lf 139654084813030) (lf 129752707727386) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 121508719730843) (lf 3539307) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543129) (lf 8412724189696705167388) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 78074720927756) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 114359947362336) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454621) (lf 116558702215196) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 8855301941074556616748) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862871) (lf 7674728317161321299980) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 140749300564016) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286727) (lf 70926889525345) (lf 122059750096976) (lf 286727)) (node (lf 88255274414894044227608610) (lf 94569274638376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 9372062976718496792620) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695200) (lf 8707854071681992327180) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 106507) (lf 3408159) (lf 8117459212916736180292) (lf 106507)) (node (lf 828759099802173576) (lf 139651399532616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732130) (lf 8117459183229922230286) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10805780617) (lf 3293515) (lf 9445795937305731367006) (lf 10805780617)) (node (lf 11216124835161333678120) (lf 8264916049926136627228) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513271052884099144) (lf 122054918258696) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141303419363537) (lf 114359544709146) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664234464075638292494) (lf 3408249) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1414197357230645274) (lf 7822194193255813709854) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 1117015867253227672) (lf 9445426597056309575692) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816699) (lf 120957285662756) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 130857722298476) (lf 4630585349)) (node (lf 125906229502117) (lf 105564659515436) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260897) (lf 8264979113515059462196) (lf 35738356260897) (lf 35738356260897)) (node (lf 17248821457) (lf 84671925010446) (lf 17248821457) (lf 17248821457))) (node (node (lf 96217938911367) (lf 3522857) (lf 122058944790596) (lf 96217938911367)) (node (lf 97318390243469) (lf 131956428636256) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 9298276029010826690656) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 9445732842930482954254) (lf 16175177957) (lf 16175177957))) (node (node (lf 102265051635858) (lf 3539291) (lf 102265051635858) (lf 102265051635858)) (node (lf 1080969475564880040) (lf 7084387479601361141788) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1744981) (lf 8707745983091911983112) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 9445795899922336022554) (lf 1007699) (lf 1007699))) (node (node (lf 122606218043535) (lf 3408255) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504349) (lf 7822257249148155150376) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 8117306059743079727116) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 8707709969688055742500) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 8781541988576371720240) (lf 4764803079)) (node (lf 11745435815) (lf 139649654702126) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 8855301948771138011194) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745918533) (lf 90169483231246) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5704491033) (lf 3473719) (lf 9445723866517553774662) (lf 5704491033)) (node (lf 61027123585039) (lf 7084324427007554584600) (lf 61027123585039) (lf 61027123585039)) (node (lf 876623) (lf 7305541231908302716936) (lf 876623) (lf 876623)) (node (lf 69826572574767) (lf 6493992588950267789338) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537319477261) (lf 3342691) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 8855337961075482624028) (lf 1564857) (lf 1564857)) (node (lf 1540278906820018198) (lf 8707863076682223829000) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389566549) (lf 7305793446681575456800) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756950164884652056) (lf 126454038577176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714816837451367415836) (lf 9298275998224501112872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143286557491204) (lf 3211535) (lf 8117450201319434911804) (lf 9740205143286557491204)) (node (lf 31339370061833) (lf 136351925076026) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595480224) (lf 9372062984415078187066) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 96766553096206) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10671546515) (lf 3178821) (lf 129756331606096) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 6346436651858344083484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 8117261021547782684680) (lf 5436465223) (lf 5436465223)) (node (lf 139654017630382) (lf 96767358402586) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 990879889489084556) (lf 3309933) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639513) (lf 9371954881531346681884) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 8117206980551277395980) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756607032) (lf 8707854082677108604960) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 8265006124671624773784) (lf 126454307012636) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103915996946589) (lf 8412616112101741101100) (lf 103915996946589) (lf 103915996946589)) (node (lf 123160269340830) (lf 8707745985290935238668) (lf 123160269340830) (lf 123160269340830)) (node (lf 1153061708313116862) (lf 1540156) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926621089857) (lf 140751448047696) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 8855274920576303972398) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212113) (lf 8707863078881247084556) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 24740957888517) (lf 3178785) (lf 8781541999571487998020) (lf 24740957888517)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 9150621005030519259220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478821) (lf 9445624756539425865742) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269787) (lf 3244369) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 9150359765465805717532) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 140746616209416) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347121) (lf 120956614574106) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 105014166282395) (lf 3506553) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001528610971) (lf 8855392005370522796062) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376104027) (lf 7231844329804901122060) (lf 6376104027) (lf 6376104027)) (node (lf 68727732019293) (lf 130852890460196) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 303109) (lf 141304224555201) (lf 103365904662576) (lf 303109)) (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 8265006135112823734324) (lf 35738221944865) (lf 35738221944865)) (node (lf 9445746397716005126304) (lf 6936696425724523053070) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 95668115988614) (lf 3457327) (lf 129755526299716) (lf 95668115988614)) (node (lf 130304007577741) (lf 131956697071716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477220814650114056) (lf 9372026978707803340900) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177901) (lf 8781713106670514438158) (lf 16175177901) (lf 16175177901))) (node (node (lf 18143888236557) (lf 3277149) (lf 18143888236557) (lf 18143888236557)) (node (lf 11363716799950966136868) (lf 8412553052910864777244) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241820741) (lf 8707754990291166740488) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 107762877497376) (lf 2007267) (lf 2007267))) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 9445471633052583362572) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 107763145932836) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 8191345257408394657840) (lf 9597689991)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 9298059835337991585850) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604253569890156580) (lf 96766553096206) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10182981046451145162756) (lf 3391803) (lf 129755660517446) (lf 10182981046451145162756)) (node (lf 11142328850567594819598) (lf 8412616101106624823320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12175328519692063621130) (lf 8707493781512778776584) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332567834702) (lf 90170288537626) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6241361933) (lf 3457381) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 8855392004271011168284) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 130851011411976) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 107762877497376) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357631641) (lf 86871887822876) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187741) (lf 7084360466799689891884) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 96766418878476) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093889002892771967038) (lf 107763951239216) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 92919001325703) (lf 3326223) (lf 9445615774628938547260) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 123158187999296) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 8855446067257749012544) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 8117414147233648443406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429642887) (lf 3293509) (lf 8707863122861712195676) (lf 14429642887)) (node (lf 35737416622125) (lf 8264898035527627112476) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 9445426594857286320136) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946225) (lf 103364428267546) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 990895282853224588) (lf 3260783) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622837) (lf 9371972895929856196636) (lf 16711622837) (lf 16711622837)) (node (lf 15101239497) (lf 8781289767206029213708) (lf 15101239497) (lf 15101239497)) (node (lf 16712114361) (lf 8781650066171335786528) (lf 16712114361) (lf 16712114361))) (node (node (lf 6644080675) (lf 139648446742556) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401697948) (lf 8265096202707324796972) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 8191246158425383026700) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 120959433146436) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1204359) (lf 116061638510494949099438144) (lf 130856648556636) (lf 1204359)) (node (lf 125906229436579) (lf 126455112319016) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 8412616113201252728878) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 130851279847436) (lf 15101321377) (lf 15101321377))) (node (node (lf 9887652997285959254020) (lf 3326241) (lf 114362363281476) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 123159664394326) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200129735) (lf 9298276022413756923988) (lf 126458200129735) (lf 126458200129735)) (node (lf 68727060930605) (lf 8191345238716696985614) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85232590957988797898440714) (lf 3162451) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751766697) (lf 7822203199355556839452) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 96766150443016) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 122056126218266) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 105014166282383) (lf 3375485) (lf 105014166282383) (lf 105014166282383)) (node (lf 137451571470490) (lf 9150666011339979096094) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087635) (lf 87970325725196) (lf 6376087635) (lf 6376087635)) (node (lf 70926889361469) (lf 8117360116132747804708) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11074084997) (lf 9482770506747171700960) (lf 8117450194722365145136) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 9371810779537410097204) (lf 70922862469153) (lf 70922862469153)) (node (lf 6913024035) (lf 87970459942926) (lf 6913024035) (lf 6913024035))) (node (node (lf 1812127763) (lf 3309873) (lf 9445804930211334963268) (lf 1812127763)) (node (lf 1062952877965025420) (lf 136354877866086) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399367) (lf 9372063014101892137072) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 6936696432321592819738) (lf 16980484269) (lf 16980484269))) (node (node (lf 4093878299) (lf 3211615) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524836) (lf 9371783744745506291740) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804051) (lf 8781587002582412951560) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 122056528871456) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 16107044875) (lf 1318945) (lf 1318945)) (node (lf 35738221912093) (lf 8486457129393218813992) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861148) (lf 108861046964236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 9445624768634053771300) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 122057602613296) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 139650057355316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728417) (lf 9371900854828492554298) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081079461) (lf 120955809267726) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1237015) (lf 3309885) (lf 9445804931310846591046) (lf 1237015)) (node (lf 131404458762415) (lf 6862900449926877265948) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712269) (lf 5903597689503081414664) (lf 1712269) (lf 1712269)) (node (lf 140203907735783) (lf 114359544709146) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 103914654638235) (lf 3457383) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 8265105201110486532124) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 9445804897225986129928) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 108862389141536) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954585) (lf 98966515908636) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021037) (lf 7822257251347178405932) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664186958) (lf 8117414146134136815628) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887615) (lf 122057602613296) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110512261111941) (lf 3326229) (lf 114361826410556) (lf 110512261111941)) (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 9298194946625347829824) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 7674728318260832927758) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 3825475609) (lf 3227975) (lf 130856648556636) (lf 3825475609)) (node (lf 62126769446959) (lf 9297915703657241051164) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989263) (lf 90169080578056) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186193) (lf 107762474844186) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18144022421519) (lf 3457393) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 9298239962830412316700) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 7231817308207136849932) (lf 14295834777) (lf 14295834777)) (node (lf 8523849851) (lf 140748226822176) (lf 8523849851) (lf 8523849851))) (node (node (lf 15235080355) (lf 109961766567966) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 70925010329681) (lf 9445624755439914237964) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 130855037943876) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 548869) (lf 70926889590897) (lf 129755660517446) (lf 548869)) (node (lf 55528357437477) (lf 136350046027806) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 9150666019036560490540) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313249) (lf 9445669791436188024844) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454317793297612932) (lf 3195163) (lf 129754989428796) (lf 7379454317793297612932)) (node (lf 828759099802173604) (lf 131954818023496) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490495621) (lf 9372062987713613070400) (lf 13490495621) (lf 13490495621)) (node (lf 8255283307) (lf 8781532962685419290638) (lf 8255283307) (lf 8255283307))) (node (node (lf 10805780631) (lf 3162443) (lf 130856782774366) (lf 10805780631)) (node (lf 11215908654132681343016) (lf 7084324429206577840156) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323012656) (lf 108861986488346) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 52228882915343) (lf 3506547) (lf 52228882915343) (lf 52228882915343)) (node (lf 1414164371881811994) (lf 7822176178857304195102) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711753881) (lf 84671790792716) (lf 16711753881) (lf 16711753881)) (node (lf 8255266875) (lf 107763145932836) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 872488965) (lf 141304358969569) (lf 1933420) (lf 872488965)) (node (lf 125906229469349) (lf 95669054717996) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 7084387492795500675124) (lf 17114325151) (lf 17114325151)) (node (lf 17248821469) (lf 6493947546356924235790) (lf 17248821469) (lf 17248821469))) (node (node (lf 9961593097067773902854) (lf 3408169) (lf 8707854102468317904964) (lf 9961593097067773902854)) (node (lf 11068532865974057410596) (lf 139652339056726) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1646665) (lf 9150666047623862812768) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 122055320911886) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8855301943827497320616) (lf 9371729701549977747484) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 8117450172732132589576) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 130852219371546) (lf 958563) (lf 958563))) (node (node (lf 105014032031887) (lf 3539325) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 7822203205952626606120) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 6493992581253686394892) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 7305757420083579682852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 9482761497348356702400) (lf 8117459201921619902512) (lf 1105927)) (node (lf 6912532515) (lf 123156980039726) (lf 6912532515) (lf 6912532515)) (node (lf 106115691421873) (lf 7896071256936496496698) (lf 106115691421873) (lf 106115691421873)) (node (lf 126459139874978) (lf 6936714440123032567822) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 1946361875) (lf 3359031) (lf 120959567364166) (lf 1946361875)) (node (lf 34637904994319) (lf 138555109113976) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399305) (lf 76974940848136) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929839) (lf 8707583863400931000346) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214830093) (lf 3440993) (lf 2214830093) (lf 2214830093)) (node (lf 516153) (lf 9371810766343270563868) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 8781641045777941495816) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 8117414157129253093408) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810909) (lf 8855446054063609479208) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053717661) (lf 129751768203276) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513899808129212) (lf 8781641061171104284708) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122313) (lf 3293453) (lf 140749300564016) (lf 1122313)) (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (node (lf 7121298999747529801888) (lf 9298239979323086733370) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099004218327990436) (lf 7305703364793423233038) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10671562903) (lf 3473729) (lf 122059750096976) (lf 10671562903)) (node (lf 1071961176731410598) (lf 8855148809891132719132) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810573) (lf 8707502788712033533960) (lf 1810573) (lf 1810573)) (node (lf 131957436235950) (lf 7674638252865355120666) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 103914654638221) (lf 3178861) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120705081) (lf 8855446047466539712540) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 6936615359831718608908) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 9445669802431304302624) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454617) (lf 117658213859356) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 9150449846254446313516) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862815) (lf 8117450174931155845132) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153061709118554334) (lf 107764756545596) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 548871) (lf 70926889525313) (lf 1704016) (lf 548871)) (node (lf 88255274378863047984037892) (lf 95668786282536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450596896) (lf 8781641047976964751372) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 122891) (lf 3440927) (lf 8191246189211708604484) (lf 122891)) (node (lf 828759099802157192) (lf 123159530176596) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 56630687899719) (lf 8412724220483030745172) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 8191246159524894654478) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3342667) (lf 130857722298476) (lf 12416458905)) (node (lf 11216124835161333661736) (lf 8412490002516081475612) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271053890756686) (lf 1114120) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363505) (lf 8781587012478017601562) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572614550798358) (lf 3424633) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 8855211861385427648542) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117010369560772760) (lf 87970325725196) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139654890217658) (lf 122056797306916) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 106501) (lf 141304224751857) (lf 140753327095916) (lf 106501)) (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356162593) (lf 8486340042399976734772) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101206689) (lf 8707556835206096961550) (lf 15101206689) (lf 15101206689))) (node (node (lf 10604372102) (lf 3457325) (lf 8707863109667572662340) (lf 10604372102)) (node (lf 130304007577765) (lf 136354475212896) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 129751902421006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102265185853586) (lf 3178845) (lf 102265185853586) (lf 102265185853586)) (node (lf 1080969475564863656) (lf 7379535384781250838556) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995625029) (lf 8781532959386884407304) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 7231862355198526914592) (lf 811091) (lf 811091))) (node (node (lf 122608365592719) (lf 3441023) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 8855274917277769089064) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 90169349013516) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768237) (lf 7305793448880598712356) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 8117504237917893689392) (lf 1543626759)) (node (lf 11342766215) (lf 102266661453876) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 9298023806540972556346) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 8707601871202370748430) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5704687641) (lf 3506487) (lf 122059079008326) (lf 5704687641)) (node (lf 11142112670088899641358) (lf 8264916047727113371672) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 647179) (lf 8117197971152999383048) (lf 647179) (lf 647179)) (node (lf 61030076833839) (lf 7231862351899992031258) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 51129505521677) (lf 3375461) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 9298059818845317169180) (lf 1515687) (lf 1515687)) (node (lf 1540282755446259734) (lf 8781650052977196253192) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8389566517) (lf 7674728328156437577760) (lf 8389566517) (lf 8389566517))) (node (node (lf 87046201075363972919820312) (lf 131951596797976) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 95509714830349899516968988) (lf 9372062974519473537064) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701915) (lf 7305703363693911605260) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726687) (lf 130852890460196) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740205152082650513412) (lf 3244303) (lf 8191237177614407335996) (lf 9740205152082650513412)) (node (lf 89462576903014139050622984) (lf 138550948364346) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9445602264933327044768) (lf 9372080998813587701818) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1612349146651181094) (lf 8707655914397899292686) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 14429642899) (lf 3195205) (lf 130855843250256) (lf 14429642899)) (node (lf 1071961176664227982) (lf 6420223628153316507676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376005711) (lf 8191047997842755108872) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 8707655920994969059354) (lf 1974385) (lf 1974385))) (node (node (lf 990895282853224602) (lf 3342701) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526453) (lf 8855464061865049227292) (lf 12953526453) (lf 12953526453)) (node (lf 16711868617) (lf 8190993956846249820172) (lf 16711868617) (lf 16711868617)) (node (lf 206716307144760) (lf 8781641058972081029152) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 1008911880453079196) (lf 131951865233436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971869) (lf 8855337969871575646252) (lf 139100905971869) (lf 139100905971869)) (node (lf 139653010940062) (lf 8781532961585907662860) (lf 139653010940062) (lf 139653010940062)) (node (lf 1148555359906676926) (lf 129754989428796) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 122060555403356) (lf 1106053)) (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 9297996778346138517550) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 8781650055176219508748) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206980094170578948) (lf 3211553) (lf 9445624786226239815748) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 136353669906516) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9150666041026793046100) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930565189677) (lf 8117504219226196017166) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 32437673631771) (lf 3260753) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 9297933718055750565916) (lf 106114751783081) (lf 106114751783081)) (node (lf 16175079633) (lf 7231916385199915925512) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 8707854079378573721626) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122606352326811) (lf 3539321) (lf 122606352326811) (lf 122606352326811)) (node (lf 104466222637210) (lf 9150539910550412492830) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869907) (lf 7674566187574735667212) (lf 6241869907) (lf 6241869907)) (node (lf 68727732019261) (lf 140748495257636) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 565253) (lf 141303956250817) (lf 8707709976285125509168) (lf 565253)) (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 8486367063997741006900) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 7231844330904412749838) (lf 6913040483) (lf 6913040483))) (node (node (lf 1204243) (lf 3506479) (lf 130855037943876) (lf 1204243)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 1477224663142154248) (lf 9298276032309361573990) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16980484325) (lf 9445795893325266255886) (lf 16980484325) (lf 16980484325))) (node (node (lf 33537319477275) (lf 3293533) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916265447589) (lf 8855274910680699322396) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852499029) (lf 8781541966586139164680) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 108862389141536) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104910) (lf 3309953) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977645) (lf 9150449844055423057960) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 96766418878476) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 8781532974780047196196) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 120958090969136) (lf 10134560903)) (node (lf 11745419399) (lf 125356405981236) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 8855392020763685584954) (lf 141300197728441) (lf 141300197728441)) (node (lf 13134604257418382180388) (lf 107761669537806) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10182981059645553180690) (lf 3440955) (lf 130855172161606) (lf 10182981059645553180690)) (node (lf 97318524477583) (lf 8855446045267516456984) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712325) (lf 8781280757807751200776) (lf 1712325) (lf 1712325)) (node (lf 110620845065368920025317422) (lf 96767358402586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6241624093) (lf 3359079) (lf 6241624093) (lf 6241624093)) (node (lf 1368215) (lf 9150539909450900865052) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 140746616209416) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 8781532972581023940640) (lf 16712114405) (lf 16712114405))) (node (node (lf 106113677910173) (lf 92369446043676) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 8264952087519248678956) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 8707655913298387664908) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544365527102) (lf 108863462883376) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110511187370119) (lf 3195157) (lf 8117459208518689669180) (lf 110511187370119)) (node (lf 10920724719606218145800) (lf 131954281152576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 127008828350631) (lf 8191201123528620867598) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 8781650099156684619868) (lf 7895918115861830975622)) (node (lf 62125695688749) (lf 8486258964412544385052) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 7231844327605877866504) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202577) (lf 8781496940485470027802) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 16711950549) (lf 9445372553860781031436) (lf 16711950549) (lf 16711950549)) (node (lf 17249018041) (lf 9445732852826087604256) (lf 17249018041) (lf 17249018041))) (node (node (lf 1306097770557636643) (lf 92369580261406) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 9298023808194401632412) (lf 9150539918246993887276) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 108861046964236) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 122058944790596) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335431) (lf 141304359002361) (lf 140752253354076) (lf 1335431)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 9150539919346505515054) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490641) (lf 140746884644876) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11611119757) (lf 3457315) (lf 8781587035567761784900) (lf 11611119757)) (node (lf 33538124849165) (lf 125358687682646) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661167575174) (lf 9372062998708729348180) (lf 117661167575174) (lf 117661167575174)) (node (lf 68726792429613) (lf 120955809267726) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030833321) (lf 8264925057125391384604) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 8707655911099364409352) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 8707863086577828479002) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 122606352326799) (lf 3391869) (lf 122606352326799) (lf 122606352326799)) (node (lf 137451705688218) (lf 9298239963929923944478) (lf 137451705688218) (lf 137451705688218)) (node (lf 8255168603) (lf 8707583855704349605900) (lf 8255168603) (lf 8255168603)) (node (lf 68727329235005) (lf 8191147092427720228900) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221568645) (lf 9482770506747171700928) (lf 8191237171017337569328) (lf 13221568645)) (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 8412616116499787612212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181459491) (lf 8707583856803861233678) (lf 7181459491) (lf 7181459491))) (node (node (lf 10403111059) (lf 3375413) (lf 8191291226307494019142) (lf 10403111059)) (node (lf 1062952877763625100) (lf 138553901154406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614601) (lf 9372081028500401651824) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399366828) (lf 7231844337501482516506) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (node (lf 1098981675520925860) (lf 7379562406379015110684) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295916741) (lf 9445669789237164769288) (lf 14295916741) (lf 14295916741)) (node (lf 137455329886418) (lf 1310752) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 18144022470681) (lf 16107044931) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311917) (lf 8855392010868080934952) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788973043740) (lf 114358605185036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 114360215797796) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 8707863098672456384560) (lf 11208351879)) (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 9298122885732774887482) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 1163278) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2080579607) (lf 3211583) (lf 8191345275000580702288) (lf 2080579607)) (node (lf 131403519221903) (lf 7822131141761518780444) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810629) (lf 7305550239107557474312) (lf 1810629) (lf 1810629)) (node (lf 132507192058031) (lf 120956614574106) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506840682651) (lf 3506535) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 8855401011470265925660) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 5682236762817187397644) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 8781541979780278698016) (lf 16980549845) (lf 16980549845))) (node (node (lf 123708011454623) (lf 102265050841116) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021021) (lf 9297996777246626889772) (lf 139100906021021) (lf 139100906021021)) (node (lf 105784551419033653416149022) (lf 103363488743436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358756543) (lf 1441840) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110512261243017) (lf 3375385) (lf 120958896275516) (lf 110512261243017)) (node (lf 101716705222821) (lf 117661166649416) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940565910847266882) (lf 9150666030031676768320) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 127008761233574) (lf 8117450176030667472910) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 3825410057) (lf 3293511) (lf 140752253354076) (lf 3825410057)) (node (lf 35737416605737) (lf 9371702679952213475356) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 6493992579054663139336) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186161) (lf 8707745992987516633114) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 34636831121423) (lf 3482023) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 9372026939125384740892) (lf 16711622825) (lf 16711622825)) (node (lf 16711852185) (lf 7305604284502109274124) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 8781713116566119088160) (lf 8389615707) (lf 8389615707))) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 8855446056262632734764) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 8117504218126684389388) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808577) (lf 140750642741316) (lf 70927023808577) (lf 70927023808577)))))))
set_option maxRecDepth 524288 in
private def p40182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc433a86790e7e1f647ba8841108a1e443d9925d0e1e39dc8bc8ea91d3a39ac14d85bf0d4a48ec49b4f7588a2118c1ac4f5ba2521a925f8c4a11c2e3aac87b910b005e055404b886911c224e42df87910f42421422e8841108e2fc438f867d01621ce416d87ee97e309640584bef8bea441c25c849f0ab2154c25084df09c619d433c8f5b1eea1ddc3b9925f06b21cfc7548e9d1ade11445f886e910860b743d98e6b057a0a745f74bf19ade3aa4387882f1cd61e3c14e83911cee0af43d08bf09eeb164c087835908a2211436f8ea7248602d27adc7d90fba1cfc1ac8773021e164a71dc4ed09de141428184f109e649843028f5b1eea38ec25c806124c74974250525f8eee0d643ee82e3016a497c374526189be43ca92fc82f0eee1dcc1ac873f083e1e3a92ec0b10dbe2a1a92dc4ef2159494607c81c9010e097c187524f8eee211a926c4ef09c242b492d925109c21414281924d249e1c24543525b89ca138427684ef09e617d492b9259215639fc846860924963d4292cc4ed09e617d430186051d12425c9258f58a4af42cc30190a2a4a313842779251215949563bb858ca4a7250445e525189ca138427684f30bea493492787090fb617bc37284971cf642340cf86051e99493e27684f10aaa4252926c4e509c213c427985f50bda17ac3ed8f57a1523a1c302819f1ead492e2aa9249833e17b2923c91b1272142c26585baa3fb00cc8fe5245811a00bc0a38096a48706640ce8358a483091488b523f8c0a144291ed1290d4548ee4a0896ca473010c245519f8842467a91bc03f098a122a91ac37f051948ce3be87f50d9a1f42918c373068148be036886b90d6266442b522d86a20d340dd490f921e1352915c8ef122548a6019922781324896285922390d2238448d5221883e0e5a8e5c09910c601bc42dc98910b526a68e589a8a43f21b490ec99b12d1486e2c8858b104a48663ac91d6a42f106c415846ea42b15b42f95213822e0e2a908c351069a06c2471c8e3241f26ac4d4520d8b42061c08c520b86aa11ba904c0bb0231481e8fd8098a40b21b4477c99b11dd480e05d8097240304648ffd12d10bd47f604b848123f721a447088f690df23f44c4886ea3f324ec4cc891091d323a447589a691a726ac46951f7869a0a1a8fac42305c947ce0718920a3e3429477e81431bd547be829904b095241028f6c2510cfd47a620b91e8a3d7038c28f854ca3d3093418b82e4a3cf043404151bb8e9246ea8f2c5550bd9478e08681eca3770d848dd51e18e761f128efc37f232d477621286e6a3b70d4c1a6828ca3b30ddc20d832308d1475e1bf877892431d1c893876f2396248289dc271069644ec45251d581c6449a462c13d02a6055c6c146438c8619ea429c8531189474e20d87eca3a31e243f3491f9342247a8e7c3e506de47363b08340a39726ac4c551c586d647128e4d1c104ed22ae4bf88aa90ab215446948c78696231c42ac85513161dba472c8e5131f26444c751c78286363a8e2c27723871dbc8e0c8ab12fe264a8dfc36f068146f64c6876ea3771dbc19a81b7918226320d9c1b306aa06da8dcc13f1af146de0e691b590c246ce4cd88968ebb1d7435586630e721f0a8d8c7610f8946be42988e8a35b04ec70451ab9e2a382c09a8f6aa33346640814881932222028d4d127048a445c493c92712bb25fc4ae51a78eb60dd43bc51a590aa46924c0c85513021cc28d2c921224d468e1a7834d0fd21ce433e51a18c8619fa460c9a11181467e3c687eaa33b2154463834aa3372394454c9911151255e4d58956a33322044c888e4a32f1d543bc497d92fe25f28cac7890e7d464e3b28342a32310943f6918f85b20d628c6c10d010d462e3c487c305661f128c4c0f706b1461e3c6873ea30b3e0c7f082a31b6d460e1528fd2a303101c8bfc781071144863c69120a2fb081c1384bb992ae26ac45242eb93562482174c2e906a60baa3e5c7cb01a921ee0fc825c8f9723cc3e3c97710f519a60ca819106b119963e587330f8d0e763c5839c8c8b110c1a5913b11c5095612a86450cf911c633287350cd111b6238834d08d92ede5dc8bb50ffa2eda655cc7b19562054657517b98fe32ec3fc8cbca2f335bc74e81591ced45de3b18662a2eb20b48b9c41b0fd545c61be828ca2df1f74422444f88c2113c1ac516d8aaa127a8b5c96b11e32624478516986ee0a348b3c35308d145961bb837d03e122d64bf88b4a2c703b4892428f84a21a02144c289069e0a3a8b0c25922bf190c33e515d80620a5404c915b86124566430899b1175455e05780b1010a020c079842306fa4492427c09910c6213c4788482a2ab16f48a9c86522a325dc49a514f88e6193c241514d88e6193c01c848291472504451514b8592451a107c031041e02660468098a29300e413484ab009a01ba8a3c08f015145161be8286a2870de423751418a9644fe39889231342260a47cc99911f144f637a86a2917f0d2c45f913b9356231a89cc2c30dde0ca289bc281010944d602980a8a267217c898c99910d544be0828358a25b2664442512b910e266c436512992da2504433420f841e22864318989114125264a58948a24f147c2a5512584a20d62891c3a5070d4486210839ea23f08641148022a23b094433e511b8ac203ac2c951198c6e194288bc6370cdd445610a82210045) (ReplayFast.packedGroup 6 0x238445e893906160b0c720928b1d6d3906265879d1c73181c2de4d8ba57e02f444292b11b1610d44b492b105e238e40d48171250e4a5a6c5c2f11eda367c14c8d8b035205c4943846d0cca3e0421b879d1689362e6cf82991eda0bc478c846d0cca3e0421b879d1c8125a614c8dc6817b2214958900509ee13e4178829b1b1610d495f8ec9017a3dfc44292b10e1a1f6c30f90051b164afc764843505360bc4266928b0dca0b0c21182591e56119c1bd883d0f2225a2795c843108a1d543e487390cfd02f60bb843505360bc40d48171250e11b43328b450f361e8470880bd1e353b2621a829b09f20bc47648f2b0c3e3dfe23686651d963902795c5ef0fb611b43328a7b1d971e6c3d08ea49d9310d414d8e3985e21864932846d0bde4a4c0594d8b85362214958900509f20bc426692bf1c723b240bb81a902e24a1c23686651b162d1435284371d9649f46d14e39899e13346b08e771c713b2675f8ec91e33187c9324ec9899e13347648cf91cee3312764c29b05e211b43328d8b1e06368c21b8e41857a2fa26c5c79b0f423dc2442d2b1200a4a6495f84f909ee13740bb88851efe3ad471081a91e5522160bb84cf099a0a6c720888503524af46ba48858536133476487a10d4a259c4b689991282221443382d52412362a764ce0f017a3c62720c177099a39046d08f6f03521e84764927d0d493cae05e8f2aa5334ac426e92bf200a13dc27c84cf099a4a646ba8eb5257b39dc7515299a00a13dc88792bf200a13dc94c829b25794a6614d8ebf09ee0bc426784cd0f423dbc7078d47086a026c433894112da22f4351830b061e1924161825f04d202d494c8fc6a57f136495852bd9c3a1334352896d1282219c16a52bb821a07c295cc10f03e1256e4c8895aa56f07bc0f5837908d14ad600b924c9307260c39852b3803e08da926c01f04653a5600e80ae9123252c44849698d4a25a44cd924c85ab133c04d40bd826e10d426784cb05323a54433885f10c225044cc899b117a221444b830b061e046408d81cb0486101c05e836905a94ac680284ed201d4abe3ed870d251e4a2c372819b04b23dd2956d203122549e64b4899b122521de42192790dd101ce4cd887680e301cc0008070a55706a40b852a986aa119a953c8651136074a43cc98910f14a964c78946a54722144cc88ec924b264449252a1839622144cc8894a53f0e041ac529d8f42431a847c7db211d2276470889ca53710d40e85299802e007c15e8236a52f11b415e8b06a1874a5486184fb217d4a5627884ef21a54a4e37082bd17c94a4669982691f714a3e3119264a51b1f942f7528b8e1a4a263ed86e8a50f1c3415e8b12a50b107c941c78b07314a061bc8466a4ff17e42de527d899e132c4b3896d1332250444288670232000c04e527b9eea07c2904c4cf0996482293cc2c308560c2a93bc70d24eb0af451c52738f1a0e62938c055016149be14d82991bf1497e4708868a4b303e40364e95899e3a5244dc9771135493645d830aa407266c49842d59196264445982d49197232c1a5509384be0202847c61b0bdd3d663ed86170bdd3c0e0138cf69d7f01540574e95829a026a746c0270131378e929891899ef133471d4bef8eee468a282c09710be21844cc899b110a216408c800b00dd140e67b8bef1d2a378c282850309e213cc2fa8ebf1d1a497a75fccf717de378c75cc0611e9933de5f784df1d2a13bc8794bef9d2a378c27784f3099e132c5f7860919ee42b271bc16903e533de2fa8e3719ee018472b4e378aaa17b471b819f1ea2139c6ca4e379cfe139c6b44cf78bea33dc2aa85ed033e3a0a67bce370aaa45b42f684c102ee06a467b8ebf004e04ec9014bef9d2a378c5f784ef09e6133c26585f521563a2485984e71be2492c7ac85550bda05dc0d4925d1e053a566f18bef09de141428184f109e6169430186051d2a496492b4e958bea3a540308eb91eee3d3625c916c9d7317d492591089d2b3ae47568e8d8aaa12e42f5849d0dba2a1a6f1cbef09da378c30190d89bc73a345f7924d09da13bc282850309e213342fa92712126423c84a9097211a18242738f4d1bc6067c2f785ed0fca155c0578017003e011c02a805f1a4a0d640878e952072117c0f84e95804e0a7404c886710c225044cd896d10b21a94351806f0f36192412f826920d63a547d74f57804e01ba74ac33704713a365f784ed09e639ec74a84df0c063a325f7cbef1eae49bc27684f109e649c430290090bea1f6c2f78e59033e3cda938c4df09da431a92ec13524b949be7ab84ed1fe1497692280bb240122264bb88889eaf49747ab526d8e1e1ba27abcbef09e217d47ab84df09ce37bc935c7db24d315542f54f5797de15545f784f109e617d42f685eb0fb63d5c2718d750972499e030849e9eaf13c42798f56a4cb1f6c2f7525d97de493427884f30bea497493247bb8f661eec39f52658aaa17ac3ed925f00c245b425c90b6a4bf3a1c26f8ea2a4bb024c27884f30bea14042d2860509d6155425c85eb093a127c3ed87df04b601840318e4106b2043c92dc7770b2138ee7ad809897df493427684ef0a0a140c27884f3099e1334265850124b638ec5f790cf00c23a9a8bcc2ab06492fbe5f790ce9cef1e84152815917e31a94894809a97df137c27185f50972127c25085530ab22fbc29685650a86)) (q (ReplayFast.packedGroup 6 0x4b960fc8022a5c71194387832c936b236c4da52e182aa026a96fc6a525bb134c2de46618cb6198439f52db8a6a121296cc7db10854b5e082899ea5ab25e436b52d3807e016c25d8084a5a344b42cd811900262322967c59b0176047247fc6d712f223fa965c03d25954b3633587cd0da94b2e1408080a557113495552c9804e025a95cc2df01614aa60cd8358a52b16844b252738092029a92ed2ab0101483614e8e8ca3fb0b7c05951b38092451a8abc8e90f4d44ee03080b4a2470264000914683ef07dc44f4f818f1a10841cc49b7859244d24d5c187129a002c05349a18d060b2436c499f84fa266e142835893330184057499188be4ae24c4c04910be44c48a3498783ee241a4c2c0272275260e02a915692ff02348fe497181224972427c033109d2596017920092c713b4939495589da46ca4a9c29b12d9254623992a8929b0244906448188e61202242c473090911fe239847e890711cc241449588ea125208ec0910239046e048811a892711d4249411981220462055c08f0155029604780a4814f023c053449188ea12424a5c4072245025e04680968137023404d409d811a0272475cf8109da4a5246dc8eb11b522b647588ac912723ac44948cb9322232a470c99112a52146470885091172384445487d91c221f243ac8e110e9233e4cd88ce802b266c00a4929929624a2482c94b120907de4bf81f6928325fc4aa48af92fe22ba481c97f120524ee4d08982925b26844cf491d9342254246ac9a111a922c64d588b0921b25044db48dd92822372426c989109923f64c488fc8a47266429148c993322322424c9991091242e4cc89709213266449d4731930e1cc2483c9850e611a364b2868c91bf258c3464641929a19022d1c92d0b45148e48e852289ab242c26a48cf92121352466c90d09a9232648384d48827237c209434b919e0d2a44fc8cd0695212e464834a83ef227c0fb401590960052428c8510029213642680149093212400a52c782b604a289ac4f9011e44d2919c40f2465476641591d892ef20bc8ef493f92ee24fa900c08d027602ec900809ca58b130404152c391de2162960c28504fa19a295fc2d706b125e64a08978a57b1f3c36c42018402034a957c10d03e54aae22f92868153014c047847510b221b447d806d00de029c054849101c21034121913aa55300cc151864f109d4a66047885910da01b405380f9252f05dc0f5528780ae4a1a949c44d05ba0cb2939c08d24e54a1e02c8358a4fb1a0c36c513b9eae01b41b4913aa4ef19243544bb9977209c293ad16b0d454996254803324ca1432939c02724e52176470885ca4e746cc932c91310c2025a8d9c4ad0a1943a684185fd20f93e162fe850e81170a8c7c240898112005c04550c38f4216f211ec04d1ead08d611e801b046941d602f82e1016141b60d183589f03430c27a84f721d102f605e900e9e57262c3b548d1869623ac46840bd817a13b43809006910f266c4434ef3935e3b264c7876a926b074c498d1b3126102f649a80bd200a13e473c4935817a401427a9083126a04c405e92b105e23b2426e81311b7213646bd4db983523caa6bdcdb91b2635ec09c8ddc9b7336e409a814f1de536e67a381431d7925b614e8db8926b02f4802893512d9362e42c8861933621824b6c4f5210524d695884dd017a4ac480282f11b1624d44b682bd1b7228e414e8fee9b1702f46dc80bd1b163fba7bfc29d24e9362e14e92b105e2362c28b92749b174ac414e9005017a4afc49a82f11f0219946c58869035205c47bf89f29b170a746c54f81a50e4aac9324f7fa1161e6483f4ecb887a422a5f8d06d0f3241d249ac4f721110b5607d806c817b401416a80bd09ea13e475340bda562137405e48bd82ae04f471540bd817a0b54958900509f213640ab81531ad902f695884dd0179133e49a897711e502f616a900509f23abc05e900525620b5427c84cf09f235c2267c29b099e133426c8ecb17e102f680284f909ee4ac405e82d51d621884386851b255e22f27b7c37703e53cae74a81289b0b3cac70481451b093cae0a081591e253b26310819f016607ac0f78417256e18842f785ed105615c428d42d5a00a0b5427a90209c831e843524d8b85e249d2282c0270a090b5695884dd05a925a65e68bc90ffa2f4249bc53521690b5695880bd05e20b5415e896d126e25a451c496d8c42067c4344937853628e216ad00509ee443c95880bd09b2067c75f900509ee0a6c87e87a11c3a3c0c68940bda57e02f4958900509ea0b5449b814d02a2137470449379ed2056426e8d9a85ab4ac426e9005017a362c14d900509ea02f495f8f731d9225b44a08867126e0b547048e411c313b2614d900509ea13dc05e92bf25623b2417892769e331f7417186e89d93133c26690f7221639dc70b4e3f86f2368695481128737107c1cd496d853613344b686a50f3644226c5c4f5220902f6958900509ee13e405e861909b2362c6d08e3d02a23a7a6d0c1311b4213746bccd79029a04dc0a88d829b4306a409585ef251a49ca6bccda102b205146bc4da19b3205047614d8b89ba362c7b781591b41362e0a681511c1d22f638687db108a15bc2f540bda562137405e488594fa29d43fe8a7890d302cc37085ee817b2214958900509f202f495f8d8b1ae63a8471f829905aa10d443388691282) (q (ReplayFast.packedGroup 6 0x116419554b38342066c4cf54b182be04a2a57c053092152b60cb85eca95700fc25d93f0a9534b3c06c83af0b7d529e3d085bea643166c99054a5895e4d42a51c4cf0b7d5286318845d03e5527e4458938a93b1204a4dc4cf0b7552660c980aea92f488c2875495804e01248d980a71eae01b420680df05e6090c4c254938952509aa48c001014d523e0178155012d52360268490a91748ac24054898286521e0198096a90b11cc019853502aa025c42f886310ca232447891510d2b1a5424254839156241aa40c4c1010e51fe2b9849ea8fb1d143b5547b8dbe51e612c867ca8ef093414354758046094c1ac519ba336110aa39c0df0386040aa38c017003e08eaa37c2e328db0674059546b8952142aa34c7850715519e3a685b70f4d519603080b0a8c71df43e8546180b6127c2b68082a8bf1fe4202843ea8bb1b743f64403880610faa2dc3ef24610e6e090839a91cb100c40583670eda239421f5459899a245428654578e022552a2ac4f30a1a50ac8a354418f121faa93fc59524fd453e431886111e2453ca208482a8a700c4a28c2a30131513e0008096a89b17dc28448fd91fa2552a25c14f283e509aa24c4270fdd511e30186f70a115116382897b2887256c492866f0e5e152aa20c04d10b223ec036806f09260da49d9493b927649028a0c04d0b2a4502461c35d04120cd413888ab1185229e13888a70ca124760cf81f0914f247445342d580520b52a1fd43d2446509aa1ec0272877053c04b5439a84a142aa1bc10f020e0d62a1ad31b10ad135626a91510b7150ce8e78234a863067c057542f88ca065c0f7542d88ca0cbaa15c875123550a64648910a84f1814285542590ba246aa11c7db0be150860269363804e4d8a47ec8fd1229507e9118096a83b4ae402f9410a83744a404c5419a4460262a0bc59b119d50560cf91fca827067c2f75411a3fa0b7c921845f04fe0c92a07c02f0131503618480ab117344c445c540b89fa06040555409a26250029fec01d010d48169028482a5ab1d949fe48cda5aa2332a03d2bf035b06b40575405801601aaa01c0390c9e1212a00c05309f2029a9ffc559093d45062cc8597005a12ac248806d01c212042418491092614cc31b9140a7fb08b419f53fb9d7e108c93853f98bbe4fde2a3849ea7eb0b240555285825a4a1409453f389824fc602d84a11306127a9f7c05b098245b28a5c4ff22954fb629a935127d7133c99a53e98f32181c2e053e786c21db29f2c35705cd4f8e47988f70f8e21749f0c0d5001601b29dcc0bb27714f7e3c684210fd14f76024803705aa4b0c9a8c03726a14f6e48485dea7b306a475f53d780ca4f5633e849ca7a7454426a53d1a66a4e8443a8938a27b1a0c89e53cf822204241ac53cd90c249129e5c4fb11914afe05792bf01614f2617082e306b14f1e02a92caa78b06b40d78358a57f108c95f53c3807a015489b53358bf64cd29e0c859277f218496453bd843a008a9ddc34d03694ee60bd85a1023108061008848a6c7051c9b182d4a76f15641ac53b580ba017c1ac506d834e41b29d9c2451772490298cc59b02f24c6408c53b1803e08e29d7d19d114a09da9d6c181039921c69d081cd113621c29d5c03d01054ea60328358a74313f49d053a782f24e9690480a6a74702ec06a53a18302029a9cfc41f07314e7602984f902f204d49cdc0a72266025a9ccc6830d961a8a9cbc04900d94e569be8096a72717e42dc5391a3f64b6a9c7c7c710c94e3614a8098a717061c4b25389a6f644d29c3c4fd030e02aa9c2c21700454e0e0cf8ebea70341d49218ebea6ff0434965537da3f6120a9bdc86d10c202629bcc0bb027625329bbc493058619ac37353758aa614aa9b9c57f03e54d6e27e935aa6e3008411b5361852a09a49b0823c90df124c4379134a6df0a54134936d9d1a362c7ab536b801a083a9b4c061133202c416b924308be4d9e08781f292b318dc122866f0ea2256448e8650a6cb04ec98b53639b16025a8a4c29522924d866c58e8ca6bf055429a897ea6bb23bc42d932fa65e3a329adc187014d4d668999134a64b00fc9925357898a020a9aac7b70e7d4d4e01f810d26494d4629a8480a4bb0abc92e534f8c62211a9a6c177085607c29a5c85f01394d264238845268f1e243f7534588421e343f753438ca225044835341903e1f1299fc95d113d4cf6057805d06b14bce27f92f290a311cc02684ab10a223dc240533b807a01541409339821a020229fc53f0a861cfa99bc59b0239497601e870b05020ca4949832f05b244bc92e53358b2a16ea897c10b225d4cce92f8096a663156407b532f806612ac11e932d840e120a995c4c101094ca647d8861012d4c2e9859320a64f010415680a0a5eb00dc97a53258976016c04153238fb617aa990c0bb027e046298fc359263b03b40788022a63744c40535319911221c405353178176046298ac6ef04be0cb2989c0cf00d54c463b18544a61f1e6437f86a8a61b192c0fb46958d2a16fa985d2a325b54c2600e8082a60f23b42cd88c8a60b1e6437f86a4a607159c24f53018aaa127297fd2c309054bf62558480a5f7043404452f9925e16ea97bd28701014bd6351916b25b54bce024914aa5e3050c04d52ef88ca07a2976c46503e124ee49d8958a5d718742f652e98dda17c4335854709294b9e03082c30169) (ReplayFast.packedGroup 6 0x1ba298dd31b259158963b696238f4e5886496898cabcb13fcaf25451806651448fd940291432284108561f8f762102b0ec4252881586e3c287d2a783009c02493c100dd58661b88765044e0d0ab0bc7850bae1f4a8cdc363233609c2b0ac3750681584e1ba875b067d4dde27c93769167232c45982d0ac230b0c19648a9915209c26d0c37903c23682963c1931d2a4b1ab07c4bd0a354566185915901391f7e3ef81a10bdd576eaed85de90eb21d44a1560d86fa0d62b05c3e708d9378e2878de3061558260c98ebeac0f053c04d5605807a0cdc1418232ac0717d42f7560180765702affc30906c60c2a9c6c29902b2026a3dcc03127191ec63dc87b0abfb09a414a830eabf7180cadb55f98c2a17baafbc5592beb19e41ac554989fa552245cc8b9061157ce302850e8f631ec439f55f18dbe1c7aaeac04d095a5752af7c0611332127c0bb85470bbd5756aea89549dff429c9908efe867b0dcc19e55b580c22464ada897909a61b52af2d5e5228d57b62a384a4a55b4ab42de55eb85be5192a14d4290a1157a6027817d014d50d6a1a806cabcf15142c952b3802e4acaaf2c87312f21b62af1c01f04aa1282af0c4f72b2123fe27b88ff2b21577e25f95dd80b61282aedc94310ea029aaecc0f90bea07c2aebc4f300921434aead42500dd574e28694251ead57462568955284a08f224ec5550c3212742f685eb223a109c39c87e8ab9f0b24ae6d15b0135572e2cd8964ab9321b4430948e9c6f116471b55c782ce0ac405055c5817e064409455c386e20cf2ae0c167014156fe13d81f9046556f68a9809aab770a0419755b98cba196439f55b7a92e523aadac919122225e448485e10bba05dc2a380b5094a0b0c33586daab6707644cc55b18bee252e277850e8a071434281851091b313c427790b0854f0bd44a582a7115e2362ad7c03f091556b63d086831eb5511e27893512456511aad5c40911a156a612286370ce1569e1f48664ab4b018433a84a0ab4713c4379850eab4313e4aca52bb8c5e4aeaacfc4f10a194d0e341868b26854dde029913111f24ddc8a3559d846e08d40fd833b0e7d566e19883850f220fe2accc1510bf6165486154b9805a12bc24053fba4e24feca5c5597806612029fcc595121244c42fd93a10302011c9fc559591f244c402994af014e151ca6f559385b60b5ca1b924303e156460268492ab1f0a7404c558d853a33daac5c62d0a35562639a8544a66716f49998938ab0f03e40f955858e7a1cd426b8544ab07156cac0c0c30a5555fe0cf8998aafb01848b6557b8f7a1afaabcc4532aef09fc19754d9a9b2026a9d4c063275155d60178097244653e2ab9c357051955c61be8112aadf26ac42f556d83a646d4922556b828226aaab4c04909e650e6a1c806caac312f4ab05567a2361622ab2c04d095601b2ab1d1c304e155862aa8588aabf245c2855225a44a025a463c265118d557609a9486aab712bc6a9555986f211aaaabc4af0a154ec600b93b0aaab13c437d850ca73f04b49cf8128aaa7008411c5551874a2942aa7c4f9295d55364e089dd019e2792aa5c4f30a1555260c39272aa8f054c04b554593c6279423e89eaaa872a04547847d155155063a3876caa7f109c3f6553d9c9a3a0c3278eaeaa7728d42838a2eaa73296453b83a314d554de1de83c30762309a5e9cbd32a6a2c0c1d18b06aa6b2f4c1d383ad17a954be152952eaa670124a1a806eaa63409c5edc2a51fd92226771938b2041047605d802f111204725e9cb0517a60ee45ed55198532460c7f04de19bc236c6a8c8db09bc337848c18db69bc337846eb552d91ce54b46e3952f853e3e4aa96c8e705420a946d248e791ce2fa45ec83a317bd239e4738bdb075e2f52473c3a907762f4a45ac8b511cd54ae01692ff2a4554a622e81eeaa4f03a40728022aa4b120c915850aaa4712bc016806caa4300cc04c551f89e6451a917c049245e451aa8ec1692a371efc2e55519853a37824d5d12d226213f44d5539590c2244c286520180664e5281bc0ef00453eb69008f2491132224432809c9f431d9c1a14de19bc240dc14f8fa09bc30a6414a8fac9b6336a46f082931b61545e0768022aa2b36bc3278e1aaa2701240525511881e4672a87c77d28c61e9ca86c92d1359542e2e99126aa13483c4a2550789e602aaa82c4f30a19540e915850caa03143401b948a9b530a7414b829b1b514f9e3a493e690a7214c4d354ff91a62672a7ecefd1d0637ac9c590aca9f700cc9038480a9f313b428654f7805653d6024806ea70f050404d484f88e6213a629c13d20f92e4e8989134969b314c5a68117172525369c3912b129953ce9438086a9e3006400b80f6a9df158424b8592a9db14b4a7254eb8d0613c446454e98e02143aa73c69311914c6e024931b10bd539628886a3094e1924245526d8fb649b2a71c1770a8e178aa70c29d0dea1a92a6fc1770bd9537601d8082a9b70554a4794d9a2a616eaa6bd4930952535648994d391de4d42a68c1a9015d4f6e2ff85a102f64f6c42f54cf8c3649aaa66c05b093d532e2ca84ef119d53269f78fb8a55f119495754c78aca127aa62c4f324e5530e0298492a98351f44f854bfa92a3a32a5ec42305cd524643091312922025a078c0f101ce020aa5dc033287552e60418085049a4f3aa5bc37d05153d6e7ad809ca96b)))) (q (q (ReplayFast.packedGroup 6 0x5cae91d86a6ae5305ec2d085de9097235442556ef829614d499a54bd81225bba94dc999297a51924c1c983094e4a6c7018de327f743042558d38a537129c25784a91a6637dc6f1c05500764fea4c1c4a700c2127c2508de32536380c4c181ff051211ec23890ed20a634e4327826914354a6e25384af1a1e0184250849f130637126f1cde32e56129c03094651332108c24f80f31c063efcb9480412dda028494d816103695cae25397272e530184250849f27e2260c01e8daeae4f12bc6874de38522129c030899928ca0b0cb959727057a4a6c2578d5319f65bd46918d1d09de17fc21a87011bc54a6e0bb907d2dda439c2738f6521da414c87081510bf65664498929aae4f5c9c257972919a55c9eb938e02ae570184250849f27e2260c01e82baae530adc6805727856e3efab92c14d03a15c8e16d80b308320caa761c13b028e055476153bd84624ef2b90c235239e0cba9b8c01926e15c7e79c900d27da402ab8ed153013906b602e81acae370534b87571988b20feab8bc35700be4afab8ac2db01655c4e030899903324afab88c19302555c3e0aa81531e8d526e29a949b26a15c36aac90d72e131304b84570b813a47ec2405709821a5c12b83c2db033a02d2b82c07d011133be2cd859519dd4a8e9a892a326415c0e27884ef21ed34de27884ed1a6d5c062fb86031aa15bfe25490c6adfb14d47e1567dacfa4d42b7dc0332833506428656f989e213b47af56f78bce17a42c64f778bee180c7bb551782aa3daa03ed46505b6266402a82852a2e01f4250849f01e64492a8bc28528ca0b6c16b89992ab201549f896c3094a0954a8b56f5a2da352a698cd412afa34c2b79c14f26695bc627b948caddf168446456ed894e34e4255957d21815bae07d82d50016034ab74c27f2d99501e9e38111280d5b9e27884ed2195501e02a9406823716840bd811aadcb16f42e084cb08fa142ab71c5ff0c1243e2b70c4a90a195b7e25494f8adbb0a0c04056db873e1074058430d85860c324a5c5ff12955b5643096d4adb312049158510adaf129c8b656d5922656c2b69d497012d5b462a9873ead9f067c05956cd866e08d2b65c765067d5b261f996c782ba0e7a333c7330e72199ab62d6c309494cf6921933cad8703cc1ac56c187e604841fd56bf86520cac1bb828aad7b242c48852bd89f64af2a8bc055133e01f4a8b56bb88be0cbab5cc7cf15895ade01984a92d4a53e2b5ac14f24015a6e241922b2cd9591e32487910d7d56b6266969aaa6f0a94ad653a782664e9a428c02d10a14c6609c9318930700ec4c1530b806e4c2a968c09125a13d268e88f48aa6b1d2cb23512389e6448a1b2c1c106c910fe405843e854f0e94153552baa6e54d2a49c4ed292552be257952aa903016ca40538b8b424e2a08ec13b023923963a188e4a8c31304a3049a18dea268273bc08d1ced0d8627c94ae836f0d840db47df8c461f7a474c80711d1551e01b9546ad671d143b755618c3255829c3c2a5270d54661d09518a3070a748c1408b854a022a9afc47326bd190623c86408a4711dc29152db806e4b6a9f3c41927cd56fe01e95beac571014b1554c389f2530ab0dc40b2c355476315951ca8d3102ca3456b1832e4a3a967c13f259d49d693a8482ac670f94b194fa186e63e82a2dc76128b55abe3ab91d6ad5b2b2453e880b15955aaeb52850cad53116419756a780b612fc89b56a5a456120ab51c43d06155a8637a86d6ad3f16542ef46d18da21782b4ec6cd0bc15a6e2ca85f70d8e1b44ad891f90bc147768ee86e4ac5f00f4b175699832a11340f75697821a38da9c8c0332722523ab4ac6030a1d5a4e239897ead2314d4a01568f809a548ab46d4d5284d5a2e27684ad2b214fb60a593ecad1305741c78195024d4b5eb44808325ae0212b44c05900ae44bc4cf8088ad0f065c0ae8128ad0b17ecb41c59529b544de01e9136ad031c44b26567f85924572b3ed1fb25c159eeaf992232c0d479e02a91e6acf357141ac56778d222322b3ac98f11ad59ce254914cace31d242f0529980924a62b37c06d081a090c06f8984acdb13bc2fb850aacaf13bcb2b566b80924e82b34c5950b791e9e4c0899d0f4d599e023966582ee02ba9dcc1332771598e4c0899c90fb1814257802d0a6a03ec0a5924710ba21f49f0566182664e8ab2fc4f10de61432b2ec4750b2a13d4464555f8b7613bc8a8955eacb713f49fc565991da23dc478913110ba24548a3806f05f61432b2bc5ff0a1552be25594aeabb7060427e85fb0b2a576ab2ac1750255594e2aa858aaca313cca13564f8a5a565ab26c62f0a354f2e2ca93caaab3015495c5313a626084a438c18110e14f9e0ed95588e93102c3c28389136a1f420dbc749036e4f9a972c06525c91226244866309ca15127a4c7ed233e106c1fb4ebd9d7a061c7a4563d8f021e9a6bdc74b2c7935e66bc8d7aa3ab17548ea564b8ece48c2b24c2490d96445ab23c3bf2c8b1a7c3d256438e8a59061b5876cac7f082c19a563d8d3e1e041d987a4ac770db4aa0563986d61dc2b0bc40b2c2d3b2676489a2ac6f019c1455635931e1db28ccc2eb1339100e07981ba86cb037c1b29199080523a63a1876c887f0d9c3a183a90f0210fc47487a48e931d2419a563386de58c63b0833eac5f0a0411b562d884a1fb2b15c7f92c531df43e95627883a) (q (ReplayFast.packedGroup 6 0x218448995550a1a13bc8838701098201549314f5f9fbe18e401990270e020a74ac7884f29f6217c430864d0c9614b489689132aaa53e428685110996563405e85f50f2216c41d095c11ebe5b9c30485cb02ca3c24298811d2c7a1e04b3155c18bea431c90485cb02ca3c1a904c4ef1eba433c304813521b2423c0bb9208a9ab182428854d3857628bc7c9c2951f254c2e2cd930aa93f0104ae0529b80c21284a3282592535496601e91e69a0713eca5e46398c72403a4c1c19f016918e64c18dc51a0618e2466c68311993ef6886949f26413bbe34186d69a0712bc2538d030076343a681d1e71a1d18e64c18dc50c72340a68fcf7503dd18e67de86391a3e496427792c708e65d44bb497431ddd49667de86391a3e5da47f186f309e2535428485f51fba067cabf94312d9e017c17384250be2151ca6988fb2de2412a7dec6391a3e3ef438084ef0a1a244c477891108e64b1c2739351203a1a0ca5e8ede9f7b18e4a2c8fbd002e0104a188f8e9f7b18e468f8473258e139c92c8fbd220e55544888de31dc13ef631c8fbd29aa555292cc701202e067cabf861d28625b3cb73804700be14341738915082e216c0f880f92a4518e631c9062a35317dc7f2d351099e443276bc57d03e518e668f92c709ce3b5cb9f84ef0a1a2444484901b0bee18e40308fe48c7316547729007012218e27f2c99928ca4a6c0bb82592bda5a7a76bcd1f005a408cb9f819f2afe1874a1896cf21b6011c02f82e70a1a105c48a81f110b6496268fcd1f2d7a46a4bc7978b00ba4b1c83a946f2f261bf4a1b8ed71fca5d047c15793ad7a5da2bc7c4e7258e415c2fb944d12263b5c901910ca3534174bc5805d20ea51bc0cf91a90dfa50dc7c18fe4a3535e2c03080470d8246a47eb578ba58e02bc0bb976925463b5abb4c4e720ad5af668f96bd00825da2b5ecd1f0e021b04bc88fbd2d7a0184bc786c12f16433ab5ec7012f1e02bc0bb86c11f7a4b1cb5e578b809a5e2a7ded4590e0217340cf957f0c3a50c4023978b29aa143428880bd0c06059c05081ef056e11747de579189ce4062bc5c701235300b427689551226244448a88ef11f2216ca5c91a90905347e68f8fe0a21b166c29a813f0b753e0e318927a9a3f139c9638d1f0e0643ec7c1910d2eab5354b36510da0ea51bc78f910d286e4cf4318846303e25d060bb92a29f07139c87d957f0c3a5d0486a84ed1f055d0647693509f07067c47c948d0a8e17c43ed902e9a3f1b0468f8f832e825e3c8825741aafe401a7c1c4e721f5347e01695d512aa09a44ac4d0393063714bc58d0313063714bc590631a3e4e0c01d84e7258e479c2608f82a09311c455a4f83a0925d0c239975120ae4174777d44d2eaa244268fcd1f1a3a41d4a3780552706043401d84e71d7e479c0408177033213048248eef20ae17dc2ca8f83122624f428485e10dde5d043e686311eea21141bf93809f0723bc8a6974b1f053bbe75f81772c12139c9c1905525463baa68fcd1f09ce3afcb04905902ee4a8c77755c1856e5702bc5d0272f16343abc6c29b0f421aa2bc5d78b258e139c380978d1e2a5e3ea6a944caf1b3afc0bb84e725464062bc5cebf02ee4b1c273938321e65af69518f1ca4fb5af493e57898c061442bc3c7eb0dd95e1602691a9805a46a4037534381c2449a8d4d48d09265a3c07091a88c7313bc01684730a1a5754489891104d223bc46788f912b252e42418639291a1d442a49342af071a249a15781894a1b8c2f8544d89de5132bbfd64b06821d842e5577d807a042cb6e577b882e11a24c1c983201d5de6241916b0d4d5dde34193caab331e442e549358bf656640a88934a54305ec95093b8a28311cc47c914111915dd634184f711915dce34184f7119d5d9e494854aa7c700b407d93510a6a052c9f15241907611b24c1c9832ece37125dcd50322990406920824502022ee2bb8c2c30dd55dbe0bd85a10bc15db610d8022aed719e42524959809a13b401689131222245447788f910b652e4241959112b201babb3d7671e7d0c360bb81c106195da6a2c8f90aecf343c273887d20310c36186913a9bc702446f1576580c25d8e2aa84a4aec31a0c35252df85361e840a892deaebf1f843c7575d804208ea424c0c9109151663809458aeb71d4488cd119222e255c4a749839306403abacd2a31e195b660fc8238a62f134c98b4de38b3653aa4c1c9831bc63714b6c9026a7cb0d549f2575791ea48ec3544f318c9e3cc2b6cd6d91e7d5d56a5e8ed6aea702fc01151c1a3821db2824c4ed09de4122b6cd6d91fbd5d463418fe2ae9f189c556574d8c0a43cab6cc70109ce5d3427690c70c0a00dc29a96d8ae9b5a3480c50db89e213b486d420b841606dab51c7032d455d2e141827b06b12ea617f82f517515d260738358ae8f06a46cd522ba4564532a2cd14d0072193c14b88f128b249d2ba2c68324e9378e6e284c11bc55d0e3799064ae831bf4833573f8df6443ab9ec30b25cf05dc973573b804208cab9cc2e32275390614d8e409d2b06a474a812ea62f04cc98b4cfb80c212bc25396f51aa633ec68e870112955cde2548df69263074c49885c0ae6b10f430081d0aa370594313951aa5f316542fd814b0a6a4be2b99c0910b3657ccb98d4eb12215cbe19b8232ac071a0c48989732b46580c36c572d817e04bab01c7cd2c05) (ReplayFast.packedGroup 6 0x54c9c5809d1eb6439c431879111e2120429687df021a4bdc97687772dee2102bd4c4f328315e9e3159696af175814bc55293a5265b62bd2c2a31f215b664a88f90a527029423282812b760cb41488e5f2526403ab4cc281007a057c0f99699021644bcbbf96d8a5270b0c1408033013213cc42f973f226240a48a3929305b2011c89792caac2359f474f40a5ac22029438c900e930b13fc024885f10c644c442d80a7228e261403640a59cbe5844052541b8066506abcdc84710861ddc3ee9769a75257de24f95f70941544ebb481f2814b544c052518fa75245b2052d18f052211948078633065e0cac12f82c31a1e01249e08f570262215c0f791310149463e8c79513894e59dc807518facfa11940199513094e59dc69c90e11d1a18c442f8863226244b442d80492f3603e4083810f00d6097c19682c3231e46cc27f90eea31f4a4c8c7579b83e607c4098815f02ee4e94786551388ca5e6c319951309b2350aa89c0331d1a0124a89579b88ca00cc69c90e11d1a0124315951390be218c898885b00da01bc07c825f2a255da607381eeacef1c64bca561188ca397cb3b9611054634042579768ac2359dc0198e5f05e20264433923b2c225e942578d552f363402bd2c03312a259bab08d7270e1e00cc04c886109e611944a896111a0159de72f81ff2cee5e94b9382a5006613cc232808d08e65da46aa8d230d061bcca82891310c223bc4678097090216b4296951d1a855da627997690dde541448889152262216ca4a57a59cbe59dc0ff803305e25c9cb3757a3877628a2b37c09910c6216c42f913109e65cfc6aa80492366029cb37806eacef119438797a31a1e12bcbb445a780660264430891310be13cc239850b29f6213cb3b85a720315e8eb9380330132218438784f308ca584468757a1895e3392bcfc7bf108516be04688f511da23dc91d88c924be1a9c2d7809caf3b1a0c37986a4af37193cbccc6830de61a8abcbc2a319f95e56319851aa917522c2865793a5063e04421578f869e0bbabc5d12f25ed5e06155832eaa6f0564a9b57798b562322b3bc08d09e659dca82576980920a44019920505860c9c12f95d700de1a6c97f5205809200cc279945523661a6c902527dacbe13c4379927caa2707c419681770586544a4c2c0df081a0b2c4c2411d80660472b08c04910b221b47ab91b304be5842ba8c2c3014b05dc05252f5806623dc92f809d11da023423986832eea16bcbbc46958066055429a92f50d2a4b82ba1c14f1c711a56269886522a2218c47886949c731e6471c57418276025aa81c6f309e2540ab9fc6f309e250629a5c13b1a064d2ab34c5fb2cd15be612f833104695b9e3188842ad7b057c09554a78a6a1654a5356b788ba05740f643d7882a0f5c941566782aa1e647ad5663895608f2af6c5470b192126424806ca9e3439c94a8f0ca7673f3451b524b83f6008a7e6c64f1f7d1a2e30d9422817b02f4807459f8d16167c46445578aae53c27afc6c50bb902f67ef80bd0e02409a67dc9a90fa118e62928560817b18e405e84a9095e129c019808d08e633ec7e6924b00c212848b6866b2bda563c433885f10c225e44898f5f276554263e995090c194ece6aa8d4b09e21a0ca7593b32b453d7e2538061093e15648b684a11a9619e4277850f0bea17f46ab8f7528ca1b8c36f8f5f108957b625384a91f9a556a925c639017a12bc25384a919f634cc7e6c03324b20434044825f24965194161915d1f9a0a748add15b2b1d492e12f80550066435414e958f10ce494c18482c3016133ee31c80bd0066409cac788611226492c67d95ec9ddf13c477755eda49602f4ae0c4a9095e34ca925d24b1e7d4ece2e786d4a49718e401990272b1e2184489894b24964d769f79020a49702f4904c4a920093c264b196b729f23c2448a959710b621a2842c4f12df53d7e2ac80610ade1ddc25086791e320d62784c8ed11ee23e442e968b047a5a3c1b4820727652566489891526ba25624c1d243227502f605e8fde90d30334b47411d89da453a05ec639204e1c04019958f10c2244c288829d29f61434ac685b10f2217d427784cb29f2555443392530a5a21a44c180bd00c2492c87b85cb1a6e057c05890851e420b0c08e83a9061502f605e8d372195260e2fa84ef1e12408403089829e131e442fa80bd218e34de0b485ca90d318e481387010066563c43089130a220a74a7d850d2b1a16c43c885f509de53e4aaa886724a614b47af88691a6e5194161830b0856204488394651332108c03081ad0aaa12942f5871f222609644238bef06b134de2658d37017a5be486585cb02ca3c249b1966712e121a638080332b1e218448985110a1a17d427794f910be44b423d886900c251948108555094a1b8c2f548698bea13bc26490cf24122a1c78381a910d1534e22e961e9f770a547dd50db82763c924c1c19f0aaa5e044c14fad86de0d627afcfdf1ebe043402a863900663eb4380829d12a2563c433886124a6244ca7c80b105860c2412f80890102130401e8fb89f5b18e47af8fad0982496404994d29f5b18e47af8fad21b60434019871f2e7e273c286891327e321844778097019a565a7d6d38300663afc0bb819327023e4c79291050b423eb29c0c0552efa4e027afcf5f1fbd498e260803d27e13d7e7af93ef0c7200cc81387012b1e))) (q (ReplayFast.packedGroup 6 0x5564b8493c32e1a5c1c38d90cf08e25eac65a424184821bf40528cfd05be5194b6786952df613b48674cfd99fa1bf40528695123a441a67ec6fd2109090605282a3048204349e38f9084830a8c14880a504823c24689941d19f93c2612082a305221bf43f880a505e21a3c23d8f092ac61324543871b20ea50447c45563a8ca0b7c81442418fe21a3c360871b054a0a4437e80a508f62a1c264899900c209047f681992af24afa91ec25f064945e615596e8a2d70dacab1491da8621874b67805f05b650dc99e845f12393f0e12f95d092d71e64019808d08e61a0c37897ad1eb6259c4b588c911e216b424046a18066120c8b586a09f2b50c40cf86212d9e06b400b801f00be4acc16d823906b20c4c1b981f09a6f11648bc469589de5bea24ec5a12f790906151957f28ca3e2c7ca8f8f05861f3c93e40a58482129c34a96810482129c91e92931f861a54317851b0dde34dc24e80a5006602342398d5722263acc74686832a6e13fc433885f2116232491d82ab0d4a16a451a523d9a6e029488986950482129c317851b0dde12740528d3724795ebe6ab97a18956436291ed23d2f17193c7e851fba5c247ec96d553d832e479269bcfc30482129c69b92930d2a18bc28d87110dde1274019953d1aaa1a0cb33553d893a3a34433923b1f861e6434a8241094e18bc28d8711093a5f327e1d01909b21a5269bc6950482129c317851b0e221bbc24e953d0482129c24e86950c5e146c38884d90dde00cc69b810d25f60c8c0f98131013a219c91d90fd1f861a0c32786a29a6f0904253849d0d2a18bc28d871109b21bbc6a190fd1a6e3f0aa9ec7992a7a1a0c7c2941ba8361aa2a9ec7992f5d48f6341941b0d453e163278fce9a6f3a34341923c89ab13ec26a4ca38f325eb234ad00f048212bc34a84a72f152ff615583268d2b403c24e8241094e0294347847b095212bc23886952f5634cc86c810d0dfa28dc044831f15691a5624e80330d2a0264430891310c623c443388a3247613cc347847b08e2090425784a7014a2ff432794030a5a328c08680891396097c06782129947355c37e86a90f221e6c3cc8d231a6e350a5fecd011fa24fbc37e8f851f911a56347847b08e20904254849d094e0294a9e97bf1d223accbd093ef021a3a9c04485fd0d2a3a7c3148ca3063e2ff2bd8c6f121e148f6327923cadef007cbe94cb58f9e1fb465a449d85460904347849d2f625bdc3888f912a62343c1408696adef5ec4253900f09523e4468796f720095f4e00d8082af63129c2579681201d1276152849d1fd95e5e3b29230a6ff016c9bf449d8482129cbd2849d2f174a4c687449d814a0904bc597a50522129c2558e5f205240ac80284ff09b240649c884d50c9240848b6849d25655e2e22c82a305220294347871b1f2256ec6878241095e403ab37d1510b7d128e02d84a289ab1e64341808d08e617e42ca93cb09aa259c8a7c47d0d412f6e39d87c2930b5e5c15184af1f1509061208bdb05e200ccbc589850d821c4426c96112cfa41fc0a9809d0c5e583c28d90c7098e453c6a14985af1609045ed96d903fe029417880332cde5ec488989851aae0a0426392faaf6359f4bd886f109b243f2bd8d0292cfa00cc34197b12f6b136483f578b97b6029472f902b00665ecc807566f9d663ac4bda8e78a92b0a04959937e8b4f097c34b424197b60904b3e90188483136472f96d905562f6c05282f100665254b3e978b2cde09040b485a721c15e2e155845905020c9416c82dd2fa65e2ab37cd392f66355a120c1ff0066023423980491d1a4dac42794fb10be218c324864d10b601bc12f8369046a469c0668849162a0904ab15495855611640ff82f10d1e1c6cadd966f1a7226148774bdba92a2f6abe9d12f003e4b2aa4ad6d903fe397c052902b292a403cbe8d35f2f97136480c549589e65f2c9af8911122a4064898885b292a343cb4bc6292d2d5e2e01e82812f154c1e9839350af9f4ea42af84a4af9b5eb481457cb8dfa5412350c6830de21a82be4c15320fd50d60249434af8f348c0ac8d42af8b5f0442757c38b2a16e2be0c64f1f215efe37e8eb2af7b0234b98d7312cbd34de3148d36af7717d4aa557b989a616e2bdbc79b1585453e019914eaf6b1bc434197b0af671bf4bd457578c9e5d5c8a657b18f36054c7ad57af806638eabd6c6f12ec15d163789744af03054c04e514f89f2453a9b5ce8d1b164e5a4c2c9851d193b563cd81411eb51a5e22c9780814b029434b936b05460a9476a56f780b644da76ac4a708ca00cc318810d011207cc9768281026205dc7d580971c6e057442f8fc31daa5a668969320a6d71a5c0528e5f021a119425396772d3200cc044825f0c6207cc9768131013a217c89896f702ee5eac80784a926d63ee2bd5c64f1f9a5e9e2548fb8adef05dc12f93ef2dee193c807936b89e64dac05356f79f924e2c9608ed4ad33129c949c28125f51a5e34b80a5098e59da34bd6d925261c3c37780a51cbe5a6414882a50d2e41f4086828108ca0c94965801f2c0a18c49768423250d1a5e140846505220c941618033011a11cc27995051226244443088ef2262025c2418481015604c434b8177119e07bc2d6862b20315a6601997a921de5a6483e97a72cfa4382b4cc0330d0649d432497a9050200f423283a12a6e438431596991e1a) (q (ReplayFast.packedGroup 6 0x565486c4617adb20aac4b58281183a213c32492b30c2e34dc74c4617983a5844019809910c2244c34a96572e7e12747538eb11d661f6c30b870f08b65e7a60ec96b183a5e949e184c72f4a25ac60e9559014a3cfc7cb900f2052401437981472ae93e5e26093c29f0b5b0476ac39f07e534de26391369a0705dca004c738e32562a60ed7d10d2a397c60e900e987f0b741ac4c1d828e00cc04b920110c21a6c489950497db594491194ba977744d436594c292d70474687490b8c32146a08ec11d12d659f4be5466da90609c2169c0fb121504768078d0f05e200cc4b5866d013204741698bbb28ca40125ddc96b00661a544c28e5e95ab18143d096e49313186c991498581322184489885f226213cc9b592730386552a4b5d6d905221a54019814701f6491490088630c92216c43c890b80e25be4b754695814a3cfa169c0a505860b4c79f8e5f05be1a548144165855605949b8812891ff192495948b588b60c9a34ad65f0b8f4f3448941bf89e6244c488891510c244c442d92c924e606fc9cb449d8dfa535218fc61b23c90b4e01984f3240a262404c42418f9a22143ff8805155d029605282d3094e0c7c120844380aa5c1c05a81992ac50906052831f28ca0b4c25382412b824fecb3b97ae863f029416984a7063e0b6c16b92fb050a4cf218fc0a505b60b7c16b82d3094e0904049831f088659dc26c862f0a360c54bd782db05be0b5c4cc80610942064c0cc916106b24da4b7481728887129c34797272dda4fec4cc806124ce12840cc85530cfa0d64a1b87350e72117c13f87ef21e218c43bb936929de21041c183ef0b8e1f2218fc2d3094e0904347847b08e2110cb3b978b063e18bc28d8315146d110e05282db05be0b5c169824108861194b9396ed27f618c44cc819906b21ddc9a482d3093a1a3c23d8471062a5c9c9d9449d930a0b4a221cd15095e4052169c0a505a64cec05282d300aa5c1caac97a50886127434a44439a06110a34ad7a5014a0b4caac896b2025127605297a505a65564280896b20510c7e1518f9685a7029423d849d05be47f483a946f28ca5b3c0cc82d309b21c4437386e90cfe1cf439a87390ac24cf43f5863325c60df41bf85450b190b4e052849d2572011c16f82d30e1e4b8c485825f0066472c68742d3814a127416f91fd2d9e41d412088b505a60c7c3778fc31f9a0cb218fd0f10d2a4422169c0a50482127445a82df28ca11ec264907523fa1b0405181bd0d1e00cc238978b09062fb460e88f724be02741698fc3065a0a2c1be837115aa032c61f42d385e20c7c1908bbb05a631ca45ad07505220a8ca088f968887029412080331f0a120c47b925f013a04c481884650c6659dc38c81ef03e6067c2c3934885a71004121836305a622d4221449da052029447f8d37016202cc02f849d1daa3f3613f92429dab029412080b30162017c7e1832d0e3240aa24ec0a5048200cc24e88ff1a6e02cc058805f1f860674b6794650d063b5426c832d05160dfc7e6863326913f36019868308e65e2c86c90ff090613dc2d74fc388be490a7cac15902823c2a47fc49d0482029404982d705b634dc6818f9509b23eac23286331f725e4c47f93490eee4cf27dcc2ab2af24cf27d5d67d21fd3e560528d0300661a0c12084730dde0c5418c871924ea19247ca92b3221202bc9a581931e51340e052868308e613647c897c1229a23b480c8d0325ea4012681d57f1332064c7718d0320413b5637787192f1649d269bc49d0cda403a680c6f32f6125ae42780332e7e3f3247fc19f1d2a05cc0f746a188ca18c4ac9466d8de6421224ed029054a0a8c1488241014a127435080b100be23fc059819d0162017c33648ff92d61c647e846a1814a1274a3286a1054a3fb46879005201e34dc3798fc28d43029424e946504820a4415182a500663eac7df8d011f723f4422e86f3247a575224ec2a50546090405282f105860b5c16d849d1f2219b61488fed20564cf438c9578893b11ec24e84c90d060a9415181bd1fda343c815900f200a1174379927d2ba223fc539866d080a466a24ec4732afe26640c9900f20421274771424184821a8425396811da9558e4cf92faa83b5f0451b4ed59daa40a2784cd0f0956401276ac0a504821a8426c901909aa33f648e9020996b131c9e146a1814a09043f886a105be41d4a37871128ca5b3c37386e90cfe2f9639c87ea92d70cac194845f0515242ea37907505be0a44195845f26791a8681486a1196a029412080330d061bc448596cf0166064c4b582ab17ca54dc76a84d91e292f96019868308e633f24b5c0a5196a1a8448580b3033a02c402f80332e8a192478492b2921700ccba286490de2029412087f10d1e11cc16d941d0fda242c18a82ab09b225ac332879b2a6e32fc3e790f292170b0c3788be5015e064cab1879b12152f963f892b328e20c6418b91a717ca30243ff8c06aac71a0c0c98199015a33f4b7492bea83b0b6c16b8f951e1309fc99e496ba10641fc27d896a99fb420c9a58ef492171bc434197ad1eb6259c48592bd02763c72350d029196a0a9405286a1016202cc02f819d1fda4cf413f8d368d430a9414880a505ae0b6c7f6933d08b25ba419b86490d421e443cc83fb02d2406265ad7a5205200ccbe097448483403c3f880a50d1e11ec37e8241094e12a4b9380552706) (ReplayFast.packedGroup 6 0x2454b2f942721f55bf61b9977e8cdb0d7433653c3a786218ab7cc1a90bd921a6489891510c223bc42d92c910d252e2b76c6052b6d5ba63798d52ab3f4f1c70d4e399c72403c79f84ad009a13dcb48959f1c360b5442d8915284e5b962728e0aab3f12b4026959eadc7245442d82d4adb3263ca3e56a78c121bdc2875691895a5082acfc6f305aa5094acf5681895a4272b32c4ab284138e603e8d0e8c83166c09c8e3883eb07d4320559380fa3422aacc36b04e1540e3d085c095b31f3c56c43458ec20d12a40c03f098a479a9dcc4a72bdd250e4a193b8a5af00fc26292d692875ca4445c88b1285511e304850e80fb01f4938805505ae0b6c01f84c5288d01f603e8ff8a88f4f3c0414fb59bd60a8c7da4fbf9bd64294ae58efc9f2f00bc01a8daa9143054c19988a101391a86bd38fbe80fb01f43508f909edb12a486b407d80fa5564814407d80fa00ec02a8f6d094e021413e80831f2e49c27b6c07d09ba3db49e3900e9edb3db481353c7aa0645329e1c8f109094ceeb9b8e02a3c318142fb8d9a80fb01f46e2508189e213bc70b4f6d80fa3b0e2748dc4996b0cf4044499b9bbe04dc6ce407da786042403e90268fdf053c65a468187f65b040b6407d89b601f4340431182aa420203ed00f2ab211ec03e831127060154b83810d278e1fbc4cd8311021a4f1ca408f908fdf1164b4b87ef2786556499d47ef8e2a1fba4cdc31100aa5264188938300aa3b8c4cd966512c9266e2d0902092ff043431892ec92d71cdc8f0431186221a069e1896a86231a849e1805509ca0c44805971f015e05dc0d497588623139493882d706223cfc16d93c3012611cc02a9681035a02bc0d4816d1d8648044bf86811336275a340c2072df90c463508055288e02bc0d48311056613947b64311a4e20b5caac807d09821a04a238055015e06a479f93c300ce00cc04982f1028e05ac04e886311e2120c24084e513b20c443a889d713da09148e296fd13e20824b0989dca88f3cfc03e93c32ab21304475900f245218142ff8fd189ca43ca7b6c0931d8605b44ec47ef8f7a3db433387ef1086160441f46a1a78e3f44938444381ce06d203ec07d0886403c9e192fb050a5564ac986a10c524cee814902b288e4062221c44300f90716097812902ba0e6203ed3c324e24cec03e8f3f062e0b6c16b8033201e4f3c80284ed138e29cc0e281c924494cee93882db05ae4ceab40d24510c2244cb2b9020abb30f7409653c3894e5764b4084db2786136479f96912f4a409ab48c1470066027443188f11f224064b489026ad03129c93882d705b648249e79704aa7754ec51c4f89a00e0a8c7c456538c0a5b8ab28c60721bd3b060a3813b1d8159261dd8b16a9f3525c04c408b811653e2ac9c3172b255766aec97092413482480756118a6a4062aecc0a52b2b136c8135575a20a3c9487d859512c955b64f789e1100627d2ab1d65b1a9954be02482d4879710e41e554f9aa5e3fbaa6ac1970c4207baa64c27f04f20d62a35c195071e5af29b4d36928d5520e1ea812ea9030a7c7f6546ba6be4062a08d35111e645443e38535254602ec88681772bb20352a03d35f21c14f362fe8f72a767422437b908aa6d313944b5534b80b612fc24f533ba79e0222997c20914514bd6276946aa48751d412b8358a2830c9c1a7924292b313b4aab84ed006602344898911122a2184477885b265e2564241848122824afe3a8852f2f0549f60a3956ca103054c8405275a3ae164a30ac6152b41490e1a682ee9a835c046a085fd1a9119a63348128a47b3a9c9f78e90a40b00cc0ac971d22dd472e301879d2dc945be3ce927ea2731874b294fcfa9f213b4b4597850d8645027e4c1a506b13db6159957a9d8f30fc3734e4d89e23aaa56ac0330132218c478848310c2244c42f88f9226253ecbd48ad52a9534de89888f915a9322e30c91e498e3322c4078c70996b04d478b4c1d9eda050c7634ad59776445a4b5c109204d1a5602494f509e654148a3825f22711a1e89891b28c2f215c11e4273828638ba084c69504e625ac0848c1d00663f240a6809d10c623c4240914d196a1364b7e4273983a25ac084861700ce0294019809305e21a5469b81ff05025a9c56a814d013a219c42f8863247644c447c88f109061204326864b1c9a401489a94c32a9e092428f8fcf02ea275c13988a512ae2604b2486870f2e1a927e7c8f92a9e151c898940102ee014c9d090210c2a17b2726cc1d02121364b084ad5acfa5ed224ec18128010426807896b0212556460e80330d2a254404c973f1f9e21844899657280e441a084d00f0d2a30744b5803312a2026442794fb2e7e217c4328861226223e48a889132cae12747268fc9029a2b540848e5f2a96445c8024109807a0a0402d84c127de4eac88390f32212042438786272902128433c93cf089e45ba7e4c6171fd93936b2b8e4d1f92552c88b94c8a33719acbb85117a986553ca0091350492445c49391d4a10b106c3744fd185ae3e5e16d93ce987f0b6461f4617983a213c4b58d370556185c9e386492dd2015408492be9a6f3074be24617983a25acb6c82810556213c32492b30c2e34dc8074617adb225ac14082ab183a1a5430b803301322184489885f2262595cbd497b309e6552c37785f51f2e116c19382c3226a3f368108fc3a7de40127cbd10927de))))) (q (q (q (ReplayFast.packedGroup 6 0xc649384c7198e23232a27d60f0dba17aa4a6c0bb027e25329fcd3f92bb6217ca2757fb83262662bd7c4ed2f5e26dabfcc1a9211d445e89888f9222d21be02987db0dd21b94161866b10dd5fde27e808f2262232400793a0afeb41d4a37933ca6cf118c9b34eef8de63bbabf9c177030e5dd62f79082ad431a0c27d96a0aafb11d4bba54e5897a55f28c1d4d910ce2184296923b122653927f7d1831fdd5fc623296e695ab12a456a5303a60656babf7c4e92d0507ee0fd86750c8d5fb6447818ea9ef09a4a7b54258a1a50949cb57eb922616a4ad144b1896202f2996c02d10b623c499694f4930b009c4c2533584d24cd2a1cc4ed095a50e290fd13d243e26da8eed1dd05c9538634194e0afd312ac9bb53f589fe4fd2bf3c6df22c15f9603180bf093e03cc0945357807e4d5abf1c7990f42422aa08c03728213eee14e8fbaa61300649844f93853a3e4abf0ca39147a1a6451b57df88fa28c28aac15522aa4b82beed0b520821bfc85c57db853a4e2abecc4250fd15f5e00c801d0109006e00f801b01093f1614a829d1f895f56bbf82e6afa7105c21181f0afa35efc8bd97cdaf7e5f32be2d7d122f65efcbe257d18ff6200c3fa8c84af9b203c66057bf902a1ffcbdf57c58ff61fcc64057bf901632fabdec7f718ed41be3f987fd18f13bc66ec8ef1252a41ba18cc10d098e18bc044851b2f7e0d441bf85930b22149426c84d706324e0c02a85610942151439a947a863318bc263810d0112146c18c824d2f7a0b929e1c03327860272bdfc10d098e0224317851b06320934bde947724b20b92bdec41708464aeaba0d22d22c922e645c9146a8ef0c64a3b53d188aa07ca9b2d6f3029e4f4449c800123ff497ca1d492f805e4d948ff9740922f051c8db924485fb06042fb85950b7624bc49c91512262227448b80ab03a20bf4ad857b58a5a567abd9c5610b19529e0ab94a6909300a442452e385be4b8abd8c6490d7d5ebe37d9131122257cabd6c03308e602342cd97ae91f721b447d89132f595ebe464885f2e4d5eb65dd9504af571a0c37a8e40af4f06a42f752df8c0a1c04af989132406487496f57a5853a581c43388652476454498284d32e8554ae0a192c8a5bb1bec278850ea067015405a4bd38136219c432923b22a24b74353493b8c6e24ea596cb2d05320a547d24b2da0660a7c7cc4b2b96fe2dec3fe8b6696532f4ca958b2d16520e945954b2d876e0eac596579faf3e5e9463b8803195d3f4e14f8fd2af4b200440c8c86af3f205440987fb18f503a607380e9015d5e663f98a7aaf27090455954c78af6531abc2c6fd21155dfe0588423015d5dc6bb895171b395dc60a581471c155d663c28388ae8b197c0218236ae6f00f411b83712e964a1cba957278286025ab8fc4ad09da50fab8ec52901de0312b86ca1f14260bf450748fd91fa5a2ab84c41b082a1e3ab7ac06109415bae27991b2a65f28349978a36ad1b12bcaaa942b25e55a0e03e80bcab3f17dcb415593950a1b2454651239226244443091312245540e03096d6a93b181401b968d0a6a132ca4e54d789525162a48c4ed29ad502656091bb14b14cd638095d485ab12b416a4a5194a2297c1d78a7aa5cf134c2df526192265244488522589524da26d7d20309e6023c30281390b3657cc46786930b7934cea04885e9a6312bc9b44d25935e24942a64ccb805e48925a2cb45075e2cb256cc74f2c79241e5328a55074629d244ac9df13ba0e8c4f047958546514c2efd1292f3114de2ff90ac896312bc0844479912a073223bc6490a5a122a08ec1512a05012e9e5885e801304742848009009637dc37984f12dda0b4e26f90c6823b00240308f4d023905960618660823b047402580090a1212e403e816519a217fc26f8ccf0b2a568c03084a10cd6499c2a386f309e22464488897912123bbc97385de82cb12e437984f100fa4914b7688611226252c26f8d30823b01840048f4d0012012c08e80fb00c212e4250866b09be0594169814b1c150b4e37995a31232246c44e8979039a4b9c77741658c0a17fc704411d80c21bcc27892452dda2184489894b1e9a4982025d5930a1243040258e0280e317ec27d80708097047403080091e9a11ec28490e70096438208ec4df001101ce481890680e30734b4f89091129012e0a3924510ca454442f808d0d064f2c99a966908f2003c23b85370f2a4d8c4c0890109610026284807d201e1bcc004804b19963494922806110c2244c4a5965f2dae34a2025c07d1a661bcc03e806119a6042492284a710c25bd4489894a8013002428490910012403c37984f11bd6491443089130a1a252c253957d2159002680786f309e21a0c34785090d8201f41788473095e00b408e959f0a1a37dc6d78913122a018407d887d11de216c038806d1c1652e4241825f001214b429c85310c92192c467804b029204cc6ef8d8722f20594a8d81a329a2044c0d3871b1c3e1fb456c8e1280971bcc278850d122a216c4898073243a012c169877f05225e72336c14b1bcd012e16a804b01f601c433696eaae0b009cb9f57019bc624422d1c8d10b4554963249524add304d477d45ab8b565e7271cc4e31ff1118623088468a133cfc71c84e709c613a4807807d2e0214242548d2a8a135c04b7484f71a861814284891311de4d44682570189ee013425682d510b6) (q (ReplayFast.packedGroup 6 0xcf2c32c58302a30dcc0a88340a38760f4c32986730d2470c51883b114c561a651d83b114d9619e52083b1144d619650683b114216116121916ab07b275c4f289db13e2470e121955906d61d1c8e14d01906e469a5a4c14102b23c52597d0711a4612bcc13415182a21d843b2984506460c84c21964b06e60cf468091c124724c9c9b88127118a2d24597983d1ff12d2691c8b48918b2314c2acddf02aa41fac22c76502a20c8c190984306e60cf468096fd2566079c89b8112b07b613423e8ef482a3054419e4ef596162cc41d98b58969355148384311862229bc1d88a3c86230f241da8a2a84b754546f54151a4621d94c21964b06e648e4c228d01264e05440f3985482a348c43b2837330863404c22964b0e6e61940ed8151025603120a8c3732c96610c91887610eb61d94c22986503b611347d694c908ca146c680932724721ccc07c812704b644dc5a4986706260b6435f8151165660f47fc415182a261a477a80a5062161a69b48b4cb0cf07e4194984b8456008a5a4c51b0fd20b64194822b1691096e1b9984324621d943b0875b1a02592cc22986503b6049c2268fad2992119428d873501f2005c02c825704b64acc1578b4930956196680932724726156bb893fab07b422c888983d21fd6116b25923930860dcc68096fd264e079c089807d05025f5cc2f812913364fea680c1e102260a0401e8bd92fae44dc20c92b3055a61525a4d32727ce5324972984530ca0ca4148822d247234045758d871bbe05145a4584b8dd6612c7d6986584f24b94194936b045a122ac25d327169a54c4a648fad0652611411692391a034da4c258d2a969b361c70d8e1d1a022d322edcab3153a176c5005785a10e5e1483e4ef599a612bc701499b9dea266c6c34ef5b0ca3bd40a68ec4b0cb050409a8f4a97e361945f89086b0cb1e743cd90a6ad032df45c087fb17092cae5958b4b101a1fd45b64b4b9702204c5b54b4996922d3c2d88b4a826f04dc7a58ef5027241fa09bc1371d8a05147b553fbaa8a3fe29b5d3fb26d65a0484841519dfa42940a29070826f054409b8f14965f2d3c59783b31611617e20c985eb0c717c4570908284b7096c33f849b0b1160de295878f0e7d4f9e20d8faca3834f9c0ed844f03f260da137c36b238209bac30c41704b23eb2c2fc12d0361614ec298b80b0bb0784089585b850261661b98112b0af48dc0895855825e05aac29c5f115c22c5459c83b3210561461a087370189613e5998b390ffa2cf2c26cb73166a0ecc587584b96c661269b48e82a6d74fec6954b63804e4daa5aec5b70b6a2a3a575d0e11c16431c91290a48fab0dac3ea4ae3882a0e62570cae115c62d742ed8b6c95c7175c2ea8b6295c32b8c57085d315d5611e02f80aeb08b017c16b80b4b0870dcc20a83410e660e62c20d83f13d216c44f2583f93e62a642d98ab0a13f427c82286f32075427e38086f5213d2486071836b124160f63d081570a6a2d62c1dcb0d162e16c458558398ae212842b0583786e60d0408987652c5d092e127824aa2ff23548bf5835a43617aac19c10d098a0222962c05b021a4b12c18c595305f17dca6d45b98b2a17dc29a935111da23cc478965d22a224542dc8693289947fe086805b098253720dfc027037d24e68ff8938b05b1654af7569d83021654279860510da244c49e80ab2d3a57ca93fc79924fd4fe627e93f8a9bf44c4a6f80a6b05744cc9d0537b80664dec9d058298d865642c13d3691bbd4df6016937d1d194a9ea1e814f254d36be27981792632029c009886d226224446d7582583024fd2b06c05520ea020c042977f01d25832c11c4f311da23c489888f9122a5004aa785d50a155e2e10f978a8497092c01158218ee227c23eac6cd0ff6103c3b689a90fa9602e327980aa9b714d4a6d54b38bf2536aa08c3930f1d177e25481088aaf04fca0842138bbe026a106d2fb29664bec08681f1255611340418557133d001610980050419607e7c8905704d2350ac0ec64f21493cc67988f78b0371b4c8874b91973e2e443668ba09d7b1e143e84e359d7a38d24d8c97d1361605e1048f909a6f5a4c900926510c234dcc0b5819a80250ac97a581792264bd2c0ac19b03425d2a994c0272652530ac09c4fd029e4fe2c08c17b026a46dcaae537980a65ffa895d37922565522c07c155199554f630e953c91174c84445969ea8730134a1c580d8a5a59823cac64f0f295216046859509fa5212c05c2a3278534de69b885ead0b14d4b424bd98112021402c93ce97ab2f645ea83c9078630ea5eacbd917d20f1c5ea4bd9877a0f041dc8bd8a2ef1d8c2a2873d22ed60263c087a5300f53fc1c5517d84860bcc8be578b86e258c23d6d1112f1642e23d4c7a90e4a1eb2322c363048a1912c02c37106b1600e20c81df03714d1e2129346888b10248bf4441888a0d1c2205801878a0ecc6134c31874a0efc1db8c30af7f5e7c8bdd75922f65efc64157ffacae50ac9d057fda74250ac4a557c584d23e42a8cd7c120e14d9e31893669fdf54647f757598f9a5f12837c7ff20dd2b661d78ad89fa70a547e955c1837a14229fdd5c127f53dde3028f76aaf30aacabc571b87425c6a21fc3ff087d268627f89a083f719640fd55db88165d62474c36b11d102a627c80a8840300d4100450581221412adac4fb2b694f8601493e0a4e3) (ReplayFast.packedGroup 6 0x5ac09b8fad08320a2c9f38151308624d43248fed12420ecc0b181e7165611b435f87f113622c5c5be869b1fc126c64d8869f1fde375a4d8cb1916261b34919869913621c120b1d64b1dea1d442e5816315d216c47ed4ae996762e1417e89a917023f742b985f08767610c1458137013e01dc0b581511fda2484b258ef515d20a6417b83b31656172c0b18dc10b6227ca4d4c7fd13510ece5be83b3166d2ba609b809f00ee05ac4ec4adfadb226ba4b6d03512da421a56ec9f313ea1fcc4f84ab585e6275a49acfed013e01dc0b5813730860dccc2687650681248658d8b2507662c02454c7470e9a2e0241ad20f2c3505ae0f0816a80ef139c03b427586d6090c13a48338d3e42d23eac2f330890c461b5954080ef04dc7d6841907fa0a2c9f398432c960dcc03b876128b658c40ff84e90cca1f243f88835106220cc3bd8921126a1f541888adf163a2d6c5ab8b5515e6585c121836b05f622a44d7493596da2c7c5a88b6916ce2bd43a386cd19f65902490c3732c620104a2d978b01410c4603b84e90cca20cc41888351f5a04dc20c828b27ce0c423eacadd167a2ce42eb87d3135e263ca3e9639166a089c578431186e658c4a2d804101425e2c4f8874713b627d455389ef0faa275a03bc1371f5a10649f3815100ee11b40f0964b13ca11b40f081e706e60d043ad85ef13d227cc2d88311117b20243fb8b8286232a9c87c42fd96d62ba42eb8b8482df2e045748afd16c224845ac416396662c345b5407786e6027c7ba816f30a204dc19e811302c6010403b8023043602820b1c37306821d94b2584e327f5027e09b8fad08320a2c9f381513086592c095812f03c2516c918976d08da1d6c3b2833d246e027c0ba862709ca17bc15e937100fe058c51a8a2f146227e451f85d7215a11f451b4163aa62386c6ea829b1bbd027e00e80b503c2030c07c816309ba13a404f937100fe2ad4843923708da10ac45e861b18a60c4449a82fd21f52ad627484dd246e11b42158ab5191e22f641e85ef0b121bbc45e911a991f10ac41d861b2fc20a6c6294ab589ba11b4215903520fa1c04647883b15862ad434f97e0991f137441e8feb2eea1bbc83e85f72b62246c44e81d31e6522f66478311117a24d480c82fd9926441449b90ed1ef213f417e4c938f420a6cb088bf8926b3abc74f8ea7126a38f245ed07d1fd622f473c4c8fa06a314e7a1906320ae24d482e4b5d8a6a3a7a595c1e724812a9e4f489d50bae27d2505cb6916662db44d4c76b1352586a188d0711eaa42b48528935216904de7d68419308604c409581510622079c23686270622079c09b49ff93fe16cc2da8c9293ff323c2db8ca489d7437ca2c90f486230544275846d1f5a10649f39843239e0c4245ed0832b622444b2d8f32862317bc19e8373022600f409883410eb61cdcb2583110142086c0959851307a01dc02d95668623592c2ed837306821d6c41e87350e6e04c4b7e986f024e007418887090cfa60e416b90832e363822275c1311f5a106414593e73086592c22891cf0bb604ac2754311857a0c447f544eb82625bf446284dd016613aa2edc13116ba60fa275c5db09d622f473a45db98a63c2a275cedf0bde04f484590832fe617f45004487a06a04f477442d78bb60b5c50585d313fd0c866c29082862743a484542d78baa175c553428b882e3eb2127c0af05c9054614584171f5a470414598670636105c0a8857130ca610c189985105ae617c2f6824f0b0e13ac253837304a651d4c1e8487239e11948c88b2b30e50a2e19e828b06a608fc0a8857130ca610c8e0831330a20b5cc2f85ed049e161c27582f106e607fc0fc827910f6008cc1e8341239e08ac2328741065251748b59852851705442b8986530864704189985105ae617c2c384eb05e2592c9f3986305160c84191833d03fe470a145c15106e658cc03f828aac674f9cc2191c10626614416b985f02a215c4c3284eb15c217b412785870652113c7d6844d307a086cb199878b07b0dcc011833d007a044a16bc24f0162105c16b8fac84af076c20c81b4849f095c0a891c1067a07fc127858709d60bc4b25983c84af105c12b8fac849f054403b8373049e0a2e1458fad089a616ac28c37330a161e65959108b0bf076cc2f4b0d87662c32c3bc7f316d95dae032976ab0eb42e49b48e1eb0e72b842f88e1926d242cab40d681100e1fcc5bf587190122df25a5c807169545ae8b58af115fa2bb457a83b31012422ac2ed3691b89470618981e102de139c0b5431382a2610c189985d00fe48c43b2833d055a4704c36d371025d617618998672edb0dccc2e431382a2129cb258373067a0d043b2986d30ae044c2c18571007a01dc26384c106264de42f6811f2eda47029bcd86b30e24da47aa909d215a4de484858719b3a380c70993791bed61ae03e98491ae10c4e1b9986d02a2044c03f964b06821d943ad833d09d6610c18991c130d50c4e0ff82f1062660f2c36d8431337076c0f0812a89d70544c218373026213ac4cd9871067a0d048e0986d2ee21d9422694c930d561c60989866933704c4c33899b03ce61be09896fd118961b62c196fcb0d7049c9b8833cb0d307e411b44eb826213ac0f398672dfa610c27581db118a04c409544eb82620544b258373067a473c0899327045a0abc26392370b06172c2755867a64e))) (q (ReplayFast.packedGroup 6 0xf8401e8a0b142309ecc344a0b80ee0f8c1f285cb0a7a4f9c7d083e107a21e3c505812d0256008420c9736941700f403b83e1018a08deace8075807a01d49c2407989ca13a411b8a7106e601dc1f283d107c60f8403c93e71416284435f812d0256007420c96c30bd606e403e846f01621c241734a71846e0dcc03b83e507a20f8c1f0807927ce282c50883a114e22b944ea8aa713e6277c4f589d913ea27a43c084090e961fdcb22950d0fa52ba6b088ff895cb01dc03c8a0b14220972538c4192d8617ac0da43b3876628042048a64876728045588aaf14ca2acc08b87430fe6602212ed1ab04ba361c0a78ec4846f01dc1f283e10d7e20ec03c93e7141628441d9841909b608da534ca410685298e0c38fbc84bb09748d54589ae3a03142938588948300f49598084942311248974a0b80f201dcc2c89fb88923eb24d8c949090d0ece03c8fac846f485431a407980ee0f841b9823708b201e40fc962f022501e603b83e1046e0f8c274845900f213941d949a9add23d4212ec139238d08de03b83e507c21afc1f183d106e6340411b825d09ca13a435f835302d6044c0ed845d0256266c78a85db8bb661024cdc487129226544f289e913e616c487f425d846e01dc1f283e10d7e34041f1837306a605ac03c83d11f421d9c0fc974526e2044c2b381db08ba049c27285ed0a8a1cec3f582d71e3a121c4a49108846f01e403b83e104ba3e840fc803d046d097603b83e507c21afc1b9835304ba1c24086846e932b04fc09d8e10929319ec49a811713d220244f9493594de2024532467b94022024504448793e229b408b8a06867b20244f8425d80ee0f841f184e506a60dcc94383e50d7e13a403c868f07a20e84086846f242e1fc412e848730d20cf41a187370e82031408a97710c2327cc4ef89f508166022243c03d07673e44bb889d713d6081c4ec425da46e0dcc03b83e507c21afc1f1835302d6043490b84e509d20f4412e801900f6617c2f79771154e0eca12ec07707ca0f8435f837306a60f8c03c816b021a11bc389921709ca4a1c27483d130d202141a184c10ae21cd433d848700420ba412e4487b0be04b42f782d70c22176c243461193d23dccba690e6867b0d4c19e44879ed2382409a8f12876b052c6ca433da8ea02c20a8c155291e4e3c06d407980ee0f941f086bf0646054403c8225051105460a8876709c2139412585270a890546272815120310a2e25796fa82a301dc1f083e306e60f9435f8353064605ac0a8984082d7079c41d846e82a301dc1f283e10d7e0c8c1a9837302a211bc41d85da82a301dc1f281e70bb5027e5b98b530b622d9203bc077013e0cf4112815130a2092a0a8d84302a20dcc03b83531336119a04fd1cf06e605ac1b9815100ee0d4c23381e103ce592c2e5984305160ed4537984314da027cc218487142118363be85d708225422243c37302a201dc1a9846703ce610c532984302a20dcc03b835308d2119c0de81db0b6e27ec3a687f103c20c444c5898d132a255c49689490c2218342eb8935117a0454243493586e6054403b835308d21fc411f984314e220ac535870105f61bec3d18a410e5661843378a68876b0a2c1b9815100ee0d4c233809f08d21fc40ed89350b6e1d341da878105fa268c4ce898f11a626bc4d4815106e601dc1a9846703b6281a4d7c409242526a61889541068e0e2c08b89f6926b0dcc0a8807706a6119c0f38ab106e6054403b835308ce076c504809f0516045cc21815106e601dc1a9846703b607840f3964b0b9616cc0958ede917b04ac774428bac962a641b9815100ee0d4c23381e72c962a3c04f837302a201dc1a984690fe2119c0ed98432c9616d41458b9718b2102408b83b50f020e2c46d89a706821d0417e428b813e16d41b9815100ee0d4c23487f108ce076cc21964b0e8622f41454921ac6a268a45ec7f10b6a1d0cb20898d125a298c17ec3b52c790a2e5c38bad0812045c1da8781300e58f204fc37302a201dc1a9846703c2592c4f2837302a201dc1a9846703c2079c17e8791051611a43f881db037a610c454809f105627a445e89f10b621dac4ca89490c2227bc4ea85070baa278c2b889e6917b1e4445487f1037a16c44f8876b254a183204fc9e913e21e44454809e85fb0a2c0a8807730860dcc1a9846703b611a40f081e72c9627cc41189e9026e26c2145c37302d71d6c1a04163931e58e203bd1cf00ed04de4f2874713e1027e55389af13bd01de04f807702d604dc7d6841927ce610cb25837302c64b54145892105fa2cd45728b7516a62dc45b285d7115226a217ec9210516027c03b816b026e3eb420c93e73086592c5058935309e0bf445e987716d12b7e5a8880916ad24d6b258137013e01dc0b58921126a282e3a2875116ad24d6b25984327ce3eb420c8137013e01dc0b5828b124224d44d8c9df154e27c44d7c9a913e924d65a88751154e282a17ecb8505fa2dac4d48b8092430a2c1b9816325aa027c03b816b026e3eb420c93e72c96584c2c38573247217c457083b3aa8a42b2145c163013e01dc0b581371f5a0a2c9f381513086079c595846d0fe220e44ed83732c960ff496a83b312422dd45a98b6f16e248cc4548ef2924327bc1b983fd25aa0ecc4fa9233135e263ca6043b396762e145928b7316fa2e043c286cd15be1f420b1c09f00ee) (q (ReplayFast.packedGroup 6 0x615c41a89ff13f61a7c34e879915be112c59ac44720cd2b7e03b83e307c20dcc245811316a2615c2438adf1b9a05ac29a8c9095bf0f8c1f08b5108b6372a4fdc3e307c22d441f28adf088e27ea56fcdcd1b2214d40a58b5893f73eb411f83e307c22d4403383d107ca252448f899f068600643a0812713f62e048e28afc93f7052c8dc448b80ee0f8c1f281e70bb6122a44cd185052e3692245c07708b2073c243813509163704a4f8b34891701dc0ed848700f604d41f083e307a222644fd8de70916006451589d913f204b408b8d8293f728bcbef8a369133138c4fd41cf826a01e403b81cf03ce22624fdc0a1003204b44fd489987c60f942ed901a839f121c03d813500f201dc1f083e307a20f94215837301f20cc40899857106a2d446cf8e0d1bda2d3401b853502962d4c06d8adf10f217d444c8933039e44340bb812b1b112d4601d80a0969b367c7068ded0a6a052c5854b359fb60a5c7c64b1d8ed62a9eb10963c90671d342db878106d61fccb1247ef82aa051c7a8453b8fde30720a8c02f02a1121e1b9848703ce044c03b83e507c60f8429d8a0b00f601e4ad7815513e627acaa28832941728f44ec85b71461266e20c84172065247e223899f17b1195625581088a77121c0f3813500ee0f8c29d89eb028e3cea29dc37300ee0e841f283d107c201ec4cd84870a7604d403c8655163a2b1a32ac74506e601dc1d083e507a20f8403d899b090e14ec049813500f22d3414e82a30d3e1a6c11b8a991586247c32a83230ede0dac511491f954e48e481e453b83ce28ec5178a37147a28c43a2847d166a1fcc4038a3f147215b490b8a330646147c506853b06d6247c8de4487933601dc1f083e307a20f941d08487141628ec51b8a3d0c4b28d44048b510c49121e03b83e307ca176c2434adf96b22cc45ab8adf1af62d46b10947c954f29147ce494985022902243c07b026a2d6c243848b1fe9121e03b83d100f204d403d8b5b20360a8c14e8b5113360f8c1f283730032049c5b08aa71df6116c243894921552d8691c985708b23e725a8cb5b133604d403c807707c60f441f283a106e6076c20c8b5130ae429a5a8c2a316c22d444f54b618d3e1a6c5638a9915861d1432a876b2d661fc41b5846f0646288a32ac993131a250448f86550e5e14ea5a8caa9156e2a445338b5115712d6e4cd807b00ee0f8c1e883e50742550caa28237169a1a7c55b8a9114ce2d4640487430f020bf44d1899d131e234caa0834707112d3609a807920352c7634f901a933701dc1b9899b02262bae22e91a6954f429c14e903c93f728bc51b8a2b13b228c44fc847d022e3bea4cdc07b106b0dcc3ad834300ee0f8452091a708965d2a03dc58700f513ae20586c92a1d01ee03b83e307ca160c2ed807709d6116403d83e107c6028409a8835246e131c2608aea906b01dc22c985889d701dc27589fb00ee0e841f283d107c2160c2b883e30bb613ac9f38835154e04d403c837300f60284522811300fe4dc47d68419089617c416b812713363c4a41aca33147a28ac51a8a710c4a28fc4ce85d3106913ae03b83e507c6160c2ed8aa7026a01e41f083d107420dcc1a984eb00f611bc05087f1163a291451b8b35947a28ec312874b1d912c7603d807707c20dccc34807f022513ae1a9807707ca0f8c2c185db154e15c4253813500f20f841e883a106e6076c22e84eb163a43ec14e8e0a96670a7480d4b1d946628f45158a3b13b228c451a89f90f022024a33919923a913aea4f84e30686137439985ed0fd60b5c85184eb1f8101ee1b9807b02252a9e2c1813500ee0f8c1f28aa6961b13cca124ae5817a410a553c5db20ad27fe1f183e50bb5027e4ff809e941760ec5538a0b18052a9e2db85b517e929c640487f7181929167e28e0d052e36b2505c5b317f1189651e8a2b14761d0cb1e423795322ae423e8a8a826b01dc1f08a4509ce282c0f3857909be0f941f185a500f20f441d0842b06e603e409a801d004216142b685830c4e1894309849f094604ac06287370e760d0c8ba962f08de1c8c1fe84170dd208dc5388aa7169929c6572954521b629a614e8fde89471064c01807d08dd04d6505856d026908de5138a39147a28ec51f86cd0e861fd4a87413580ee282c0f38237083629141b9882d08de04d44cf83e106e6160c534423780ee29142738a0b03ce137c1f185f500f20f44215837301f208dc39a833b0b06189c31286131f2204d4237872306a6106420b81270dd219f42518b0d150e2d3453897dc961b2a9c9048ae4826b01dc19d837300f2282c0f383e3148a137c2c186250c260f841e88447250e04b424f813495cb3d548568efd15ca4a8209ac4e726f204d4553d33b1bd504d67c88aa713b23b0457284a91e1a04d47b24ae5828e3d52553c2a3241242d211bc07707ca282c2bc8a4507c20f441b99837046e0d0a542cf93230929c64a88f25220a60447bc41fd9f5a4a1c0fe8022846f1ce439e803d046d29165058a1583ce6162505c07900ee0f8c1e883e506e6172c7d08a0b0226150429e857f0afa159c0ed84492d7a031450a822504963eb250ac4491f5a0f84959845d08b207fc1f2823f09b202bc24f8a1530c20ba4360872326d62a245458a83150a28bc54387430d36446250ad36b142a2a245458a45145e1d0c3ea4a0b80ee0f8c1f285cb1f42) (ReplayFast.packedGroup 6 0xc04474869d16ee2e0c36487048cdb2c544748b1689d72674907837300ee0e841f283d107c60f8403c85790fe2112c41d882d055213ac57e8b85224a102c3c287d10d922de2275c99d11a601dc1d083e507a20f8c1f080790af21fc441d882d055213ac4ce920f06e601dc1d083e507a20f8c1f080790af21fc4225883b105a0aa4892866d16ee2e0c20586c928c519b64d1898f059f1d0c3b542a9960a2cdc59d8b3d16622ce434e877d11523b243d240a190761fc403c807707c60f441f283a10142282c15482cf166e2cec59c8af10d3a26a447442cf8552282c050882d107601dc22d87f10af201e41f183e5074219b446a88db135a269c16798610c4e19cc2938aff15fa48cc577467396f62d545be87472c790b3e33688d7131e0aa4505883b0fe215e403c807707c60b3c5bd8b5506222be2336c2a9141620ec3f8857900f201dc1f183e5074219b45bd8b5516fa223457c466d8552282c050882d00ee116c1f183a10c4e149c275d5db15fd0b3e1548a0b105a1fc42bc807900ee0f8c1f283a1059e2bec57b8af315fe2bf43a384ea859f0aa441687f10af201e403b83e307ca0e8416788a916ae28445ac42cf859e59044c5898d241e24b4b1e8b79170a1b242058ebc859f2ddc5c084eb17050aa605080770fe20e8448f87a9059e1d3433987812c7a268c4ce89a5131e234c90788af135e0aa4416883b0fe201e403b83a10cda2e744ff8cbc8cdb1fc4b204407880e0e22154c3010d3a028403b845b03ce17d403a83a108560dcc07c919303fe189c33682a88ce71ea4167874d123e0284416883b00ee112c22d87f103ce17d403c807507a20e84215837301f219ccc308fad047e464c08981ff00ce189c383826f106a3194274869d20b11c1e18082f3182919ce3a6867318da31a4b20869d135119ce3a6877d28ce268c4d2898f12fa59046308c650d920c0434e8704859f1ea448f80a1105a20ec03b87f100f20f441f282cf18ce31ac637840f86020dac188898b1326255c45888ab12fa103c60b986118c60914364867304ee1c1c256858318a9103e18086cd0486103c16842cf8f52247c050882d107601dc22587f103ce01e41f283a1154e234c90788b11556330465f83110602264c4558aeb184a090c20382cf070e028c08a811703622e82575c07900ee0f944168cc1107632fc050830100ea0dccc308cb9048a556456fc1ff23252aae03b83e50742102c3c289af28d2586c3e881150b9a095c5c88b9f30c21b245cd4aa78f52247c050883b00ee1fc403c83e513160c4465d830100ee116c3138fda8f53247c41680770fe215e403c83d107ca0e843d48c5b194232744fd898b2c7127ee3c288d3241e26bca34961b13f62e623d4c91f105a20ec3f8857900f201dc1e883a10f52316462b8c5d0e8623a43be96228f53247c050882d10761fc42bc807900ee0e843c08a11192e327c34e87a9133a234c90789af28d2586c4fd8b96942301dc3f883a106d624863a189212c79247e505882d10761fc42bc807900ee0f441f283a1123e2f045e28bbf175a2f0c20587432a1e1b243668bbd30c22e9a505d61900e9247e050807700f20f441f283a1123d27fea34961b13f704542e68256923f20b441d87f10c3627ec48f8115022e095c5c48b8b0e8e2c724fdcbb317622ebc34e874d0ed626a6b1087a8923f247c5e78bd10e8e1e047649466923f51a43c288d711b6263c4d39467179a1d1c3b540a180ee1fc40f3857900f201d41f083e307a20f941d096190c4e0284bb88b1516162c5c5828aed111b1d1c5539640906b3744336d27d1e8102861b9807707c201d48c9823107c60282312cdc11fb60a547c6461182863aea03dc9a91bcd01e603a858700ee0dcc8c9807900f6044a293c30120ad0ece20d882908dd08de2e59770826b1fbc3368d9480f708c4b0c8bd90896469a03ccaeb00ed01d603d857f00f63e8403b83e106e601d422c84470226121c7d6407580f63e840ff852d00f201dc1f083e307a20f941d0837301f20ed411b8075022615e42b381bd03b6117409a438b81c617541d94135866204d41c58ab114de2824552848b8baa045c20480e30767063c447888d124a23542a5872d135d0e2e2da8aa9140228d454e8a65155e1d1434f81170812038c3c083b307164f9c46b823f11c2232c328836b0c6e28641288aaa826b27ac4ec89f313e227a434f880902a2388a03ac07707c60f8403d8fa1076a04d41e883e507420dcc24393e7021a15f452080750a4e031408a812b083211bc3f8977113d627644f989f10e8a1a7c3084487807a284211bc13500f2121c11b8b331fb5121e03b83e307c201ec7d083b5090d08de03b83e1147628dc1f28a3d00f60f441d08236890f04d46e043b58082028211bc5790c49073e4048a3482d7106420d85f2813f429cc0e8fb080f7121c09a807707c20f8c1b9848b02262d44705807707c60f841f28a0b06e6122c08981cf00f601dc1f183e5076a106441a82370d3e1a740b5809e846f01ec1b9848b022601dc1f183e116a2615c24383e5046d20d603b83e307a2247c03e801930bd0ed603d83730916044c03b83e307c22d44c2b81cf090e0f944ff883505e227ec11bc237076a27ca4fdc69f0d3a1e644fd816b82d632442db8b6e93f7112c6d1814b13d520d61b9807700f6121c0e7848b0226)))) (q (q (ReplayFast.packedGroup 6 0x4ef40de85cb0a8213649d4936b02c508de08b89af11ae263c11b8aaf156228641b587430edd08de204838b142e2a8c552836b030b20243b8416394c229fc54089fd0916278a099c10d00ee0f8c1f280a102c601d411b813307420f4403c8185044e15f42e587f10bb65dc44f289d713e604dc4f889df2c7a5884188423780ea058c11b8231044e021211bc37300ee04cc2259286830b01dc1f083e316a105be0199207090904ce0b7807702c6282c050807507c20f8c1e883e5076a061420c841b046e0074093825d0b96159c09985f105ae370a11bc3b5046202142be85cb025609720c2c07707c60f840b183b502de01d41188a0b01420f441f28185025a5f5c2be8236830b09742e5857d17b105be1b9807702c601d41188a0b01420f841f183d102de159c2be81fd010a5f5cc2f805927ce17c4570818508de105c7ee89db156a2762137c26f16d22d2c5b3426f84de2e044068b7a82df01dc1f083e316a205ba137c81330e105be1b9807702c601d41188a0b014201e41f1816f082e095c2378bd9094e1314c3a89f113d2204c4f7416f80ee058c0ff8a0b00ce028403c83e107c60f940b741fd80fa266c237416f93b6275c4f9813713e227a44ec82f304862024137416380ea0dcc8c940a180ea58640b781e700ea1d9403b83e107c60dcc0898b5103fa02841b9816283fb079c272977082c701dc1f081e707c6044c5a8977102dd028626f80a10cc504ce09d81471d75028603b83d107c60dcc0f381130142184c251812b00ea464c118816f02c604cc39e80c521b607f414e84471fbd0aa63f98a24830b111c5ec413382de02840f3807707c20f8c1e8837302262d446ce97710266184c6c384a3025505be0b7807707c601e44f8416f80f201dc1f1837303ce0284167825702c615e41e883e50742103c0b78afd15e22be44038ec90cd905be03b83e507c601e40f38579081e0dcc05082cf04ae058c1e883a105522cec5be816f2d022e14b208673131505be0f3841708de15b40c291910b9a05ba154c36b00ee0f941f1807903ce15e420783730142105c237825700ea0f841e883a105524f9c2b68185232208fc2e68407100e2d545af91f315cd101e1b582f12c82264c4558adf04e10aa620796812c820aa44c6892d0cda2dfc205917e859f01dc1f1840715de01dc1f283e3164a0f4458d878100f22c8c3a181e701420e841b982cf1316234c27582f108de0ff41c444eb83ce01dc1f1807916460f94592874301420dcc27591c50b6f019c08944eb87ca0f8c592823f27ce2c9c3f98b351f59101e2bc807900ee0f8c1e883e5080d103e454874316b1101e1d089d713e604dc4f889df059e59d48c0416380ee0f841f1816313b1095e20b831b08dd058e03b83e107ca28f40b1807900ee0f8451d416380ee0f841e88a2b02c601dc1f08a0d0f021d3403b83a104ae26bc17ec8d7131e0b3e1b5876e84af01dc1f083a104ae20cc51f4257814201dc1f08373030a27e20b1c57900f201dc1f083d107422e8c5fb8bdd06d61e041678bfb0fe6095c0b1813f28d1058e0b188d6859f15e403b83d107c22f7405083a106e64f9c2b68185047e2fcc5c68409135e038c42542578af201dc1e883e117ba01e45fb874305fa058c4d1418583ce179c25181128143282c0508185059e16dc12b882d00ee112c3f8857900f20f841e883a11f5a08fc50a8067081e1a74275813f080e2eb462c88e906d64722203c6cd0e86327c2039469192a2354c3089ad2466307a366c7810f4a60244d1840b131e327c4748bc489d70c0417b8bc5175a2e9cc3087490d922ef2207cba317f62fdc5ee88e906d61df43a1840b1316264c4c6920f115624b43e882770dea1e92203c40b0d9251a44da9462859f01dc2bc807507ca0b3c20396191785101e03b83a107ca15e43f88185059e0f4462d882d194227ec4c580792c723272167c257105a01dc3f8807907c20f441f282cf17be31ac6378a0b081e2eca167c257105a01dc22581e700f20f941678cc10e8e3eb403c807707ca33041f08c0f00ea0dcc11f961902262f44033830123890b3e12b8185105a20ec03b844b0fe20e84167898b0e9201e403b83e50d9a1b2420383111846618465b440780ee0f941b98abf30c244945d542cf91a6483c5554257830a0284416883b0fe215e403c807707a20f941d08407059e262c469920f04ae16dc65f8aab18cd095e64d8c570f0a51a4b0d89af022a173412b8b94880f32ec2db8c96859f01dc2bc83e510760b3c3f8876a859f1d1c3a18c98830b01dc1d083e30fe2116c225883b07ca0f441f080790af220b415484eb16f62dfc5be8781030a262c16741858816234c907840728d2586c3e88b21022a1734360825705ce2b9c11f824d030a2be41b5919c89d701dc1d083e507a20f8c1f080790af21fc441d882d055213ac58a8b1716321d0c3c0840b0e0e262c90787d124661b24580986116211c1e3b58b1489d713ac03b83a107ca0f441f183e100f215e43f8883b105a0aa43368b8116b22e144548f2b0ce71e1420588d3241e101c3e88b250d9261845bc466d8f021a743d288a90e862d5a275c07707420f941e883e307c201e42bc87f1107620b415489a3133a26944c788d312fa13ac33687070f0223a42038b2330c219ca383c0770fe215e403c83e307ca2e041888b588ce7) (q (ReplayFast.packedGroup 6 0x1c741cd8fbe8fbf2bc41cc47d381e600f4ba592c50342158233bca8511310e6e263862f01e6040c39b84dd09b6136439a851b021a022438696770ee644742c995df0ec61d7c2b081970fbe17a4ba588412f82075c22e88c505823784587410381e605dc31784c70a361bbc086927115f61c34389967715f21ddc417883703e604c408187d309b22b3404986770ac21cec1cd84d7057a3fbc57e8b0100662c144a38f5b253a41e2582c033013a217c89894011cbd2c061a088e71fcd19de08684c70112577c962911d0cee2bfe01e828695fb421c049810d03e603cc2b0873b07360af47f7875b11cd2b363e9862f098e146c57d871301e659dc57c8777105e20dc26c8acc959f13746e34acd821a18bc0f984c701120d045348121032a056cba582bd2a5a377a534c4dd02e5251e34190088fa7040c086862f15f6131c28d8af9106e07cc09896770e2605dc938816702ba05a426b85511b8a3b8c307c60f0066027442f96991d3e43cc9c58f148c1f3b64ae59295214515466e28a69204d040e086862f15f6131c28d8af9106e07cc412882f0aca1ddcb3b87130e1a1fc407996f7011206f428080670b9a135c26e93ef09b2065c3ef8551051e5d2c2388647068605cc39f877b0f1e0f6c0818347950a226470d4103947e2b3c3078947128a220490787d3068e0d24202810315992b3e5678bd7019e2fd257cc4c70c5e04342c9852509ae2be257dc62f098e043404484d723ae164c2928af989b21512512d08b142f289450b4af78c5e0d4c1aa81f11f06106c5798af70e6e149493a4af78bde1582579c58b24321642578c415083e4aea188c60306224c3a577c24d10fd2bae019958e95cf13cca7c4ae1ab1a2a9256fcca71952202c63a4adb898219d4aee4ad9955e202c53a4ab5a92e1ee2555c6dd10812a9e27785fd154b563c91194e8954744c434188c9001e452a54bc45d0e392a0699e943727a104ee09d8ee294ff563c899914a94df055409d8f1494c332bc658880b18f506e61a8834d0371293640485b115b1292e1be837f0b2106d61a6835103b204840da4a25944a2fa43f98be6944b1ffc3fc8c0a942f303c5f5880b181928561b78377047128463998662941716543cc9392941302ec2cd853526a223b4479912d0f8e4544a544a0789da12b4a1349ff95b6488458249fb81d660e23e8d82720e11ca620c81b88e4b27ec4c5876d0e4a1ca469287d093f7483c17587d10e5a153234ac8f1122a23dc42e88ed22621a524fcc5f70b2a50a24fbd323211527b630486031e8d083630e820c92df17dc2ca955e929312a49e3401b8502252400d80892f2e08ca4b3c29d227a259c4b7913124be452c000958e936b17dcadb49b38bc226c616189af8f9a1ba24d4c4ad26c1269e02484f3005a12bcb2c49a5895e59b447c8fce934712a447688f12b4224542fa92f4933b26745a18b470ffa2d024cec99d170620145b4499d8ffe205c5b6499b93de0c0c4f0498f89fa0b243e786da92fb5dfc0da4969805a4bfca7a4935869a0bb2490c0650cf2128248fd55522325a2a485c0f902a1240e02d84c1226d23a60da88db884e1ba2469c7b50e7d22f63849288917302c402e83292e465322458c9d713de0c144f0460d8fee18323a1c36d0e865892457c37b0ef1071e0e385b522ae517a455c423263d220e2e9962b1156153a43fc4232e9114763a783bb066912ce43f888305d6240c2a684b30a3a11ec2a248ad81c2040a455c92913651d6e3ad961491530484910488d8eb60dd41a140f581ea40da42ad52700f1212e3d0979c906b13c437b9694906712acac847abacb6217a3d4c68309fe243a3b8c4c712151dbe3358eee8ed716542fb93328ecb186c934474d8af615d44234747825e05b2383c4c30a350e1e02483868d9b5d64be88c888d3b16a4abe469b976e25a43fc880b102232ba33dc2e72d9d19ce2fd969e8cdb12f4b7a448b804e122c04c4589948e292c3fe8a4c89d73a34894913c84eb1d0c13a87f3115a265cb2044a3859213fc45c448b9b16598a223c4af2bad103eabe885e88171514a774407850260ca1c5c2c3070f44c4a8f436b94b60e8c5374311a4f253a217ec86702de48ec29695990d510b5e2f4842701e61fac39d8560846f12bc016804909e61a6c2869455161a575c488824306d244c48be80a7114a058e20680df233904ce2578b0c82270124a5740a18c06181c7a7407982660dcc03a811280ef2abc55887f3156501d603a807706e601e4a4f919280f301dc0ed8163014201e403a82370ace11741f183d107ca0b5c4d883e507c20f441f1845908ba586416b81cf0bb637042ed83a1117a0a7417e8ac714de288c54c8a0908120e1c1b5874710a90bf6188893510121d0c3c0838d05fa2862188ca6d152e1e041c6874d29fe1eaa0e7ca3d039e28ea16bc5db203d08de03a8373232607fcb0c807708ba076c0de8163014201e41f083e307a20f941d08236859f346c0aa8cc8846f08dc4f989f113be275c4f389d513b21d0c1b580e308121dbc3ea898b13b64674c30824513d908de11b8a6514da29bc49a85b5132a04ac78d4237846e28044fb8a07141219ec1b585b5124108de08b8409059e0e2c11b8ab0859f2a9411bc781046d058e09980a100f201d403b83e307a20f941d083730b963e84089857d0ace076c22496bd0b12) (ReplayFast.packedGroup 6 0x21be27c886e964f1bccb9948a1853e2282592c02f2ccd2c8e1a897ce964313b493244b18d1e12c258ec6ef2f992c6e0a5949c963313c4b534009837a00222cfc4fb0b3d2c5e7b690ee8ec711d4bb944898ec6122258ac12d04b92c460c38ec4961f10541b783d108d122de44888b6827b04ec6ec813d1af92c2e21e8f54960b1d543c487c2882f105c8424b038bce467a580cfb521692bfe3af85448207395c0818fd48a3b0d3c8b3435b86b61472149cb2d1bb237341498daa8143028484c86091ea12bf60c0939a95f71a4cb2e4af9853a40ba57bd10d2cc2070c9904af3a67e19ba578c59b2af92bbe37d941895d344c447c8bba95c3009c9174ad3a1ca4fb487549978746422a201c403132d2b4637d96e082c7058c4528270959f12a427c8033090253eca4588ed05ee2e4a566c4a909f2023469b9486941304f401b8a08952f086cc254a8586a2482a534cd81027e37fa51bc6fd0dee41a2513cb4507460eec59d4a259606592458349ff82ba065c0954993915a4e7a4b6c02d095e5a6a4a3c05b09824eaa4a0c7e30dd122b606195b88e4f0644b96471382aa40620a4c72702921c4a454ce0321c24e4484e48999a86334c9c88d2a9107528c96d48758aa6127a435c5f9266520de845829920cd20c6c248e6c8fbf1f7c51a8801102630323efcc0718121ff45ff47d38ade14aa3d1ca39141a0bec513425584aa457c11c47678dea0a7425182c90002456a3acd82b24891cae90e92030c061e64bdc93048d3f0df457743498ba6483c17596290692542a103c2070d3e1d2cb218993131a250449686510e5654d23a1c42b0dde0c14b864727ae1e1c4c0ab8d988e271c4c0a3814b1bb91c4eb878d928da7015cba946c58832105c0594677906222ba32bc631234d194e1ed88a8863b0ddc18e84688c8f0ddc18e8466840b08140db460f86de0f8423345b5a72a026a2b2d3a9094915463ac88ae8a7b0d2c494854e896704ec6c140b5a76a02d2247c8090b6a1d0a201c0df2b5510061b783e108d10e6e40386992c76264c4c68941125a194432b872b0a6a1e8a1b1c25906b10d5e37282590dd10cfe018829f013102ae2ca84f3011e1814b4e94cb0d8e1b1405588750bc1090e200824306c64eba191c7010f32180c570431990d653d2147c6530e4e195a0e7c0f11ea9040e1648ffc81e3136c813810d0c5e131c04480f122ca146c0e78af7250e4d5c041803d29ba07c4191868f0cee040a0e7c62f098e146c086808901e207c419191652bbe4b141288afe82071a3c317810d01e207ac263851b011207c4191916515ee4a1c04194dd007a0aec081870d09b22bcc23483eb051e15940e7428f8d1e0aec5748a30839f1a3c2388a37039e1eb2081c62f098e146c086808901e22bdc14784c7021a18bc984851b01e207c40f5808922ca0c8c943810329ba13640b9428f821a02240f88323152d040ea58815d038a11a439d8733106e579a078c62f098e146c086808924e2040c2c58a4b0b222bcc2968759105e20dc389967703e604c4c1a80f109ae0c64147828706a601640dd94dd02ba04841608677067e377c580951927850a3e08184d7098e0434044862f1496146c2c88af32cee03c4c1a883703e604c49a5870d051e1c4c417858b0eb2486c0bb86ef04be5bdc938974b15e206543c783570c8e1cfc29e8a6902ce15441cd8d871dda3c9cae78e2c8737183c6e24357898e18bc086851b0112040c525859115e659dc078974b15e2065426b8319306a20dc0f981310e2620bc2c5852d02ee1924113822309ba0fcc1ab88e71bbe4f0c778435792da3fbc14d8db68633131c08680890c5e040c525851b0b222bccb3b80f126961c341478713106e20bc2c587592dee0e6c8438319067e191c57884710446089c4738fef159d03c61ab8aff01e10e6e086862f098e022428d8103306a18bc263851b021a02240818af30e26164441b81f302ce05a40ae8e1b2cee05dc2a89574863318bc263851b021a0224081934b15e61c3414796770e26164441b882f0b161d6490d8a4b063206f42808067210e0cfc57881a10f1e1cfc29e83410736296c20183a306b6317c6318c5515a622b424780e10965100e60d8c89303631f21cdc39b08060ea461b8c3d30363042201cc2b1852309c6168ad1186630bc24780e111050e6e1d783bb18a231246258c13188e1b4c2e9910a867f07cc044974b250e0cfca6e82c1115254b2081c1770c5e131c28d810d01120c6407981030e6e1cd426c84db09ba1f4c4a3839b0576100c2b091ed032e17a4376871d0ee6164c3b3875f1082075c22e8de1210e23144ff8b17075e2c0a201c10d098e0224079862f0a36040c39b87d30e6a251c44c84db09ba0aec1cd84d90e66577c201911d224a570c6f087df210e1c341bb866511cd251e31784c70a360434044820d0e22158488e95de873718bc263810d0112146c08187370fa603cc26d8735063222641cd84030ac247b42f486ed0e3a1dcca69440381e618bc263810d011249c4aef93ef224a100c1bb815d03e522661a991f68737040c399810d0c5e131c079873709b61374044851b0fa61f7c15d867709b21cd41cd95df223a1b7489295c30e1a0dfc1bb86652a5a28921cdc62f01e6040c39b84db098e0434044851b0fa6135c26e83190cee136439a81770ac247b40cb85e90dda))) (q (ReplayFast.packedGroup 6 0x129c605801a90370a04488891b2262227489a82c3064a10ac0e980f92596007c02b8059256608cc8d093e70dd91c6e80c8f3f0202014c5038d0e8a13406479f8c3702023f7c02986050d1e1b0427685010e0253a4bfe891912222434898913528020b0c0bb8c130fe21e6421e8723135e206a080d0191e7e1424080865180fa397a080c4e305e2181436081ff09da14049b594271226244448a88ef11f2216c68781011ff114262718c370d1e3fe428083b5817a397a16ace2b017a3bea0b0c0bd214d046e5fc811b076a371479f84e30d1e11d42808e5f00a6406430281612f5e2d64ad18911226244d4a0082c302ee0b5428482ad05020ca4192871b107620ac2f790208a13524482042d58c0a568c48a885b00a6524416a8d2a876b37142718f3f164e13a4a4890b482c3524485b411b97f219446e28f3f203230dc271868f0c0a11d42808bf702361bcc34185092b4630744898ff729961c7c4de411b8a02311c61e868f09da140405e90451866046c15b8f0102c20ed2623d0b12fde353a61bc4e9204d2c9e27490fa8ca32fe46e28f3f0a02194434784e3186e311c05e8b26988f14042848c3d80fa344a61bc4e30ca21a3c79f8501009a30dc503ca07122a216c16a4c37a1fa30748524b2789da11d485b90a51a562c9c9ec8efc9867411496f90728ca319445f54c2989d242d25f5c4e91851194679f85012fde17340ff86510c0a2faa328c5011a8643f432885090df6415a5f5c5012fde2fac6874c2f8f9a1baa616cc231ba92fe65fc8dc4985718242ff8e189853138c7fd4c2789c242b2612c0bd1d5d194601686512ba9058e56884a9278e00b40b14c2380564cd25fcc4e717f1249e1249127124e19ba60fc4e31ff9307628480bc9837137c85a4bf397e6419c21c9034982f1fe45624c1589be3fe25f5c02d17d52fe67618bf91b89304e8159029211e40825fcc4e317f1304603e8fde97f3409c80c8f3f1f222fe47fc4c0d9c9201f47cc411b88ea13b430294e91226165448d889d1222242444392df0272378c0bd811b2e6a59c2605c2b102c22d425dcc4ed09522ee24a4cff5129240725fcd7c117f1301e23d97c108e21324541484b8542212a080c4a9009a00b4a1c968b00de0404241416380a6597c379891128aa44c40b1940097f700649fe4bf98952524c01c96a497ef12b402696e3140d2fd6124944497e710d47654beb81f650e25f3d49120312f7e048941697bb5e0c4674bd9811a1dacb2e86932b612f4637e8bd0868b27cc1a289dc97a3180cb6949258d061bcc029808f09da11d4b2f8bab28aa27e44898911059a1d8c89888f90b2e50044928490979f05dc16192e8979b1a0c379808d00620a8ca298e3b10be2184bf5957c978b1a0c380808d09da2a94ac7869d9c761a7442f4b2d965a0b0c8194bc38e0250625e0d48302512efe7bb8f70977b5ec49004bbb818256e25dbc8ad025d2ece4778b3297634d7c7b54baf8e0610dc53b4badab8632d25d3c6fb174d2eaeb80965e95a313cc5684ba7859251525d1c9a32ce52e862548fe4973f14d42dd4b9d81b2002c8a5486f89da14344898911240648742df85bd222e1aa21e0c70910dd061e0c383c0973720d43ce860325592b464db942b15a12e660ab896e972f47846cc42038056244c488891511de216c241848100de080c4244b95811e00ac27684ad08ea244c488913111f22ba489a94012d165234aea82cb0d9e0b34071826b119e4f2c5ca48cb811e00ac02684ed095a11d44898911122a44c447c885b226a5004b45948d00de092420680e304d6232c468888f12c219bc31d88cf2996166c0c74b959196166cbf64b918bee603a47ec04d226223e4a8f919b2d15058e47e8249095a5754586836902c502d69e280b491730ab416f88b8924b038c0c7888f124a152a5c6c4ed095a5aaca4596df11fa575431b8751122a091442d88a706d22cda5c5d6ab2eb6522a48fc265123d253e01684ed095a14d4a45465189da12b4b6f96ab291623f448889150ea218dc12288f910b6194488c96f1166e253c07091a4971305648614b878dfa1e643018f030a1d2e1637e97889707037c20688b297031ebc9aa4b7f8dc64d1a5bed36921ea137c8574b7b830e13f40a1939a92e3166c4b84b798a5a56ba06dc7f90ffe2b1a06bc0db0006035a5bbc05309f24c64001939c96eb50acc124b19828e17fcb6943c7a83e2c621e1c3c7078628f21d6c3af075a27ca5b9ca6b13de0eb452c4b7186e2089cb654a118e7228425b7c42524852d9e3bb928695572aac423476f80c25194161876f09492d9609d80bb04012d8625e926696bf0eec1ad4b5b88ba211a57ec14f15f914de29b8f5496b35ff4055c18101550f062fb9818838f0f040e34133805a04ca5abc24d0dcd214e82b90fd0dea43ea3d2d7712402382c6ce8b1b1c051d3e1aa97b286b71d3c1ad88530f492d56019938896a741f42549078969b47a43744b4b875646ea5a2c7890eaa4d025a1d0630c9e41025a0c1e722851db61a8957286db0db43b64b3d849a02c259dcf81107d2ce66cc87a11b25228601a88a0964302345904b37805a55921a4c7f7069128de3818a36896314042584b35877e600258ec80316392cce019848287670dec1d94b318c26479233bc7550ced256625489588153009c0544b2d8de6580a463c26d118d) (q (ReplayFast.packedGroup 6 0x12b425484e91a59061e0c382d509c6140403792c709d23094742418789c6212c03784e9037a0b542718fe1022a014c5d381871ff50b56049848d02020b54271884a85ab138c03792c705aa395427687010a1a244c47793511cad0b569638115037a13b40478053111e0b5408185b98b724d4429a803711da522c379824885ab13b4029888f022a06f436082d511722e14b36906704925ac44769351207d22e648988ef26a23f5216ac053011e13b423a8701058e0b14286891312222454477913111f2216c9a880a72986553c68280e300520924a7a82d513f1223e280914728aa21b489886fd0e0223bc488906726a259b445c909e90df13846a9484b8a0212349b5416382c6138c41dc4a91ff120ae2ca85f7255a56c238dd1e71cbd12468f38e2c82c7058c3618093091a04049638e9f0e36124427181630d86024c2468101258e056c274882b1d063abcb398bb911e21bf448a92f52cda17d4086883a90571b0c0ad84e9258e20ac7428ce726a223dc478885d122a5a3c97a966d01f217d4301883a90571b0c0ad92c7105659cc9e38bb911ee23c437e885d122a4bd4b3685f5107603e459b894919d120ee0f581f3032e1194756482b8d864b1c72b471b89c6058c361809309da123408092c71c921c6c27480370a6a23c4727948b122a1bcc37e966d1ca2394cb588e4a8e374d44724449189c6058c3618093091a04049638f9109d23abc3618093091a04049638e6d0d86024c2468101258e535c74141638126123408084e902c6406c36184e309d206f408a84ed1ff63e4401c93510a6a23b4c11948b15d209220c3c82b26a1058e0b1886f09c61c6a0b1c86f0d86061c0de811502c63e4424893c71075124636184e3183e597c489921d109634146058fe682c71b0c27181bd022a124444781631075223e361815b09c606f449281bd09da232c5c2850b2cda42f42fa942f21611246047888f02c61242447c9251f6d21be7c886c1037a1b0c08a8e39107759cc415c8ed30460922248d3510b72092447641878922061c41d882b20ae06f44379065172a597a437c9251f4520ae24881871076415c36086c3037a3e444658b852cda419cb58905c8923061c15b883a85ab09b424840c7818e25ba0c3c86f09c620ec0c3882b05aa416a415c8df10564f1c7ea482ba08a20ac9a841879076223c0c3903c911f223c46fc08f1f324d442dc89a31f3d223e4478fd491735ac481f488f97724d44377937711d921be271883b10de3e42249c4ed0e021434489921d00a62e9c249486fa9ae3fe2124d13111f2092241dc4e3107613a4428483b9076014c2748ba7220242ec9a898231346442a41dc4e31075214682c904326a2608c4d1905e907713a485a87c789da20ec286891311de1f1a41dc6ef26ee23b43e3d35121f51e1e29a8b988d87139c03746298c522a02349ce550d2302f47ea468d95ca39ba342c0f9269918fe3028f3e8a13520472f449382ae1e8472084d310dd12463428af280df138c0374409a26223e489a94c3058a18ec337895b11bd01be0378ff8856f308c7c8406f81261234080806f2031091e2848e9e830f20ec7ce406f80de1a3c0de84ed08ea0adc01b93510a6a23b4478948b226223e448a86ef0de61c040c3966d048e092471688b91e4d0ade34781bd09da140423a848d006e4d4429a88ed11e2522c89888f9122a1bcc380966d030e091c1248e2d00fa301a124d401226a530caa7840d0492038c0c79443111d091e28080bd1c4e268c77541878a6a02442cd9307027e1a4c348888282cf4acc99c406f964e01bc0208167055a13a4ae39327210e04c40c3802d26a214d4504869512de3c7c48e8e2e830f4c9c09884e90082571c843850126a214d450488ed12de33c478f97ef0c3a5684717416780de140427480bd02ce281c717982313463c7a0b3c59b006e4d4429a80bb027e282447688f3210e44b43e3915102ce0adc96780d92b3616fa037d019030e00b402684ed048e0bc49a8853511da23dc478948b11f2217448a86ef09261244a91806f25ea59b4070825f048a180ca2289af15d21024a1682b51dc91026718891d1e45091e0c38247005a01349a888f710ba01bcbe28eec848f00b402684ed08ea02449a88535017604fc951930711da23cc47b948b10a244b447c87c710ba18fc967849309224f843c384090d86091c07080ff11a21a320c3cb27030e4d4447688f12262245497a966d0bea180c4d78b59123a2e84274810d1c5e3cb468192ec9743268c66d4b5989d23c7a4d7ca090aae119422c908a87830f0483341878a02061c27480bc830f061c4d78ce51d3e38b4086861d09d24a8c5048b58935f40644d19350830f061c4d784e91d5126be4d797551c5526be8d48e9e830f061c7708187135e043427490f517424a8c50485f516b305dc843816703d526be2748d4c830f26bc0c38b26935f608c4d74a07a6a23c5a4d7d3511dbd252667596b119c520eeb398ba330464152415d82313464182284c07d1a150b56341868f09da140423a965f122220ac28492c7017a0b5469394bd2706428a415d65f122244c44db8fda8a131424734481b8bea4a6238dc9491f191426b2f8911226226dc72e411b85e63062080cbf9023637142768f3f008230dc80c86050202014c6d78509055a1c6c993813109c6206ca4994271dfa) (ReplayFast.packedGroup 6 0x489c12f826301c221cc30194450e360ccc2d483cc90e7056401884ed179a2f44427c84f10a3247472f484f9d4e441c97191089097339448e8d4a907705641d08861122621948a880150bee59b4ad882cf0ed612b43778d570f221194318884714ea584c1dd8a549037180c5fa4183856652d208ec14f0f4204740c18bd287ff12b41ff47c78c061bf45734783972a232a322cd59011a08046a743ff80a600c4276809928322d8c9b6885f15d209ac1319131226a2e0ca0043cd879a0f3c1ff86448e3711d438d40159fbe01046e280151f211cb6a9088611226218c42d885f11f212a4a7d884f0ea213b40198161123e598a00ac72d0f06005425489a926be350a3c1c0150e5a3e4427684a90f720a54431922911e21e0c79f860520311e0e2548ad509da48a43c19383203217dc810478389524d4474f472d8e5a3e423b1c4a909da5b7c488913111f244d4a6182c517151cb62768015095200cc0b0829515aa13942808c24802b00547ef471b919223e4c1440159ff209247c8801509be0a54276803115de129c37d87b910be44c44db89a91a1e1cb438d8f3e8e5b59ec80c471b807e1c6a00ac01520511cae302814f2da5071e341829d0df602342768053136e0b2490f886d10e657948918861243a1d8c92994e901365e743c1830b2bfe1fdc3a581c68d871e849738e768c7b2184a1d4015802a3fe21e0c6fd288d00561248015182a0f047ef4509833e508a1e0c5090782185c262803f2c19185e2708eae8a133e443dc886310f2217c896886724a648ec14a803109da2a940b087010bea129c1e0803f0a123cfc30285ff0c123a7c87990ff00aa1f6cbfc8f1524a216e6c0695af0c9217bc3518177262d142628483c187823e4224ac7032d29124e0a18bd0881313b4256802702c1005660a8014878326a46874015802a4062188c6fd05ab17f45734015802a3f7a167c15922dd08062fb859509da00bc0aa948f2b6e4ccc57d885e802b092400a84ed1f221ee442f80c9059e44c402991470586408410088bd20550806888861b04010b3e2768f910f72217c0648031154a17d416742018fb60802167c4ed204208043ed902a856f1c0cadb40c9852a00c4381860315cd0056124801500a613b42ca85f71f221ee4018829510be2a949138ae7226223e448484a70dde1c0c8a3849d05863cfc06485471ff2043427091110c625ed42c5424980823712100c053226223e48a38bcf2801061e30194e912260c4439581838c922de2064c4950bba19ac61740159a1e014c36084ed095a005401380c902624b249e0932912c64e6c42f8863048a44c447c885b228e5234036840d05f6038c1b488b28193005436080c920ae26a47c8410185f64d62064c027095a014c276971f1e7e0324080966d0a1617d4301929920ce2184b9380970492056442b903500da1174ac34101ae3e12b427689131222245446588612262216ca5f40c9ae3e3cfc01384ad00a613b401580c901fe142c2fa929910c25c9c74682490602185a07fc913122a218442d8e8d06023d5a064d66d0bee2444913913105ee451a015c027095a13b4ae88955283224441798b92802b12b400a86c1008213b45fc81bd0056375c6d38dd11196142cb3686030782374a015c0150082382c5fc81bd0d823e44256805309da11d4a7b802b04d2232c42c88572a6659b489888f90492451cac8948d03062f7c162863b081219bc396976712bd005600a8d0f0262014c27684ad0192009c964896302c24e6c42f88610dde1bf447c88fd1226419caa7850b0fb6175482e40c790363cfa00ac68f0082123400a80c71e7e040407f8d1b19fe053c15181638576276207fc4ed053a1c04b3d8d0a818f1a3c020805309da031c07f8d1b19fe0b3c151803127362f444ec817720ce0b04318952881ff0104029808f09da11d414e87011f22514c018886710be218c5529253226221e42fa940102ee07bc0f5842b01f20c3c07f816316ca33b20b1c70128a6219c929829d08560c3c431887910be00c434783230276276410082c10176117467a40ff89da01047c8945300622a942fa885f226250040bb81ef03d603e4029808f08ea342c380945310ce494c14e842b061e218c43c885f0d1e05544ec820105820f4c05b8126818f0104663401589da12342568015037a0404a1f8985004e05841518f9c802b12b42768f3f002a0324013816101fe12b47ce8ecd018e54aa064c041056e375200ac1151e7e12b42768029002a058406480ff854603fca2940c99f3a523c063c861015100563608041185a00a425680411b4e36b43809457002a2c3448880c9018e09220b0c29d178503fe9138861103501062738040802b13b402987010a1a244489880a711f2553c07194c3122a216c4899455058a0b1c23a8c23011e00a49cb801501fe18f40fb406f82c23a82020d01902c6024c24682d5264e01bc0c382d502c60ab40208093091a129c00d95c7020101be037815b02010b5627182d5092612a4614449385aa13a4280849309c630940298851174e1f1c887449397d60b56049848d0202138c41d8163030e527c27184ed00de4b1c0ad8b5105220b542498535006e522c3808e6c8927023c08a81bd09da16e216ace571faa124c7f34187830e138c0b18093091a0404993815b10961b0a0c3c093091a040416a84e3030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef420384419a361c0c6a444078492521c431885b164212a400a81ff009a3d5c180818c879712a4124948710be2184489886311e2216c9009693011a26921c8c24909524d7a08ec391002a071c14083cb023a051c124411d8722047400a8407038d047679f84910b720e44020868f049213b4a98809b10be2194430913122a2244c89a849d0586047437995f304010476276824900820f041c881c7023a137c87e84df21e649b487f411d8d1e1404302967b284e129c08e8441210516e679f8391092200540e382ab0502010412484ed248a217c43091311226137c89a83c120320b0c81595f30dde22d2248c651038d0e461248041038e177c7fc421387221e3a0e3c249038e237c0aa820189be40620e3cfdf0492010414e809b10be44c4109940102ee071c2768861122653a438088df0922137c80c804109da092414e809b10c2244c42f81c7011a080424a9029226250040bb902b251e4082248c053008213b479f86052ffa0f0426f90fd21e6423c87f421391be01042768249053a026c430891310be44b42da84a7002a00f410985b90922137c124802f008213b414e808d002a496474f8201178a12549908ea71d62213c75945b989be0104a408249005e0a7404684ed1d3e08045e284951d4e3ac4b588eb284270a7404d8861122653a42da84a70e0200f479f86050782252c26f88fb053a026c43089130e02252c302802f0bea218c43c885f225a219c929923b21fe3a7c8798f1500aa4944b3085b90a5a1f6c91b90fd0c92084a47dd0ff1d3e43ccbfc81a9165a43f246fcff90082092427684a9006605847ef48cb89da12a445345b58e020a742da48a78d1e140401980bd02c220c2020c041204d1d8e0aa8ea08e2742940ac90708083139402087130491010602084e11195010627080411ff209242548b210df6229a020c2490ec6237c9128c1b04921d8c46f8041028e3cfc00a8281244a60cc0aa90a6808301043b188df221d010602084df11f9010647e80150ec60a0402083cbb0663cfa020c1bd0ec6237c03e8249008213b4757805311f6421c0ba90fb2a622ddca47802f0eb23c94433939b220a23740bb908f025644441c2879d079523ee3b1807d11be3abc0298249002a13b448f84a721f62ddc302948f2dda00bc792885f10ca1bbc9cd9131113605dc89a82c311f5247e029876311be092427697ff005e4914665944b10be17d4ad08b7c91fb09243b188df244a42d247dc28117fa10ac5e081d301f22fea46fc4e11196237c85b92250491237e00a824924ba051c79f48cb8492232c5668ff89197010403e986b09523a0a3b1c5a90ec522e60aa97c8916f5f5405848b394320bfc53a489385323faa3b1c76309ca409a3b1cff9112609243b188b3159e24dc87d48b3849212a49af90588ec709242548763114f4d7c82b476384922b541488acd006612a400a81ff159e1d8c14c86ef0e060bdc89a886d226223bc4888b3325ea19242d986bf20fe1ef487f489391263cfc8148e5f27020052449cbe71ff1223e38486e490e70ae4365486f8a7e1f842f548518bee5f0a427c177211d212e0ae8393025520ee00c95529037067c34547839ada137c6b442d185a222dc0c746eb8c624aba365c7092af51b262cd892e8c8b04349ab45bb8f723f522c7c6311c3d0f362978bdc802b0054124418d895213b442f886311f2216c47895912cc65a3cacb8b33048a0da431b8751114d005600a92251f223fe40c682a30b51063660a8ff9031a0f342c783fe8b531384813458f89c2409c27680310132218448983c1179a217c89891350586127400a9021205249b48154441af0a49b484443ff982a40621e6c0310132063400a83cd2e3e11041ff8861122613b4b8f8015179a0f043288ce51a9635546ab82df24d91106018809910c2244cb8f814f10be2f641ffc86f00fa185a1e6c09910c2244c42f88f909da14041238e9f095a1434ac895c1244e595c377866b21fa182487982df0dd61f6c87f418d9e7e00c400a9019031a0a8c14f83cd07fe1104a478053002a0bc4276885f10c6218489888f910b6244c89a94011a1e12b40369591291a143428588fb01be206a220d0191a1e12b43c1966c87ff3cfc1ff88512041104e757891d22090ffe0188f3f20320a7c1e685a9291d0f36262820d0ca24084a4784c5021a00fc041804709da217c898940102ee25fc0aa8412831b005480c8f3f05e206341ff8d0f0062026442f9131280205dc02984ed098a08344bf83cd02aa4084209c4c525f604345bd841310c2244cad885950bee1314432915110be24243b585bb0fea14b42ee92370a8e5abc2c74413821a1314984908b1e525a2496b43cd81320f3488487c709c244121e6c15910c2244c432915110be0b3c5ec838d89c244420c6c03101322184489886310b6217c47c801520323cfc178808d09da19441e685a9109612b4026936d2b225234036850d244e097c135826301c2180c32294450e361b2c36485990b36165c2a58923125623548d7889311a20e34220818d082519165e6884e8b532184489966d095a3394691886f10c2244cb3684ad2b62173442f80310d1e2f3437e8bd90c8a355c098907528de18c454043cd80620264430891310c6216c42f88f910ce237479f808d002a0bc427681591076212c256804d26da5644a46806d0a1a) (q (ReplayFast.packedGroup 6 0x1cb49f78033109e3e4482b90f321fe0a5416a484f9f2214d4acf905d019244223c9d76b06b11cbe6e282850d1a016c27082930e5d16f64da8fb28527016c38585bc850b371434684e105261e4c43482851d3e213c02d93ef09822b6c24f85590aa61cb473c8ea7240a3aca434c4e10d1a37141498e830f27016c434828527de130456d849f0ab2154c396888f0f26548442f907f1e2a43cc5a489aa911f4fbc7c88fd32a42217c4478f29028621fa447cfd3019240d4902905c90ff3ca44d5910890d3016c142872f89822b6c24f85590aa61cb48528f912082032485c428580b61c2c08684c10112127c0b982850ab2267c61f844d0dd2109c0f442939b8a1a3402d82930e5e4fbc2608adb093e15642a9872d1d3e00cc73c8ea711723acc42ec79d0ed5213e7e98e4705323912397c03300b64fbc2608adb093e15642a9872d0e5e213c3c9905721fe0b54879484f80663e4445c8fd3012e21944309151122647ec29a959f2106472c884481b82b25b4a397c05b0982127c2ac872e8f273f4c7ce82991f510a4e6e2868d00b613849f784c115b6127c2ac85530e5a00bc3978293214a0264432915102aa41c4856916f21711cbe086870b25f64c24142899f187e06543748421025d1cb649087090c623dd45c0979a8b7b0accb5485bd133e13049ff471b9fa63e6c14c8fa685ab1c0c16a46cbb062433a346c0c7200919be14a870315cd188e14a8fd68bbf12ec99292d3124245122e5c4ef09e63a3a2e0c2b308a60caa2dec2dd089a0caa2dcc5f90b671654a4d45a78c461c2494487db111e0964be982e48a971cec0624527ad925c62284c2b92d9912c6138812e895b591c2e0449d8dd212467c09654888305146c0440983022c42203c02f2f010f2e30387930b790e463b69570871b068494642ab8bf2381a138cf810dd1092600a9052831b1cec3998544823b285c17f8c852f7a321a080c821288103fe8ee86e6818f0054807406f803a049a026ce050d96381a00ac015009a406200ac4df00290136124849d018e149c037849d095a0924026801512c609c407f955509c2443a037c249093a01bc063c409088101be124849d0202127425684ed049250fc79f8015291e2e44c07885f0c0623e4a468547071a1384882881b1d5d00ae8a986c2802b3fe4124849d095a00540ff802b08120f2c124802b0bbe232a015c49d095a09249b48249023a2b34098849d004e12b4276802b1226599406392f48057092443082ab2a423fbc124849d095a23bcacb852d023a00ac56682ab092201bc0c68a370276546c833402b8492009c00a81ff00562e320c6c249023a2b3424e8027009a00540ff86c107222e3437780cd2a465fa442b411d893a12b41249369023a12741248501080e0632254c7030dee3f8a0c6c249002a07fc2549035031a551a254c4ed049212b4489850d10b2598c00a81ff06021cb2203c8612a420aac84382990d190aae272806e823b092424e8027002a07fc20382f1171a1bbc08e88f710ba5994b3185a71e7d047624e82f1023a04c41248027002a07fc5c686ef055601bc2568b330c9245e425492f50bea12c422c86971c6e07bc195827910fd12c6b488f3e89530924434849c880f092403784e5093a0134256801503fe140405e868d11be1cb4381830101fe101c75b966325ea04c43df88590bea172c477964e80df01bc80c449195a20e421e5cad5015208dc5d94391895a014c124802b134e2b3c07f8ad516664bd4180911710ae598a037c24900de0f2c080c155095a0924964896304e204049e0406f8722429412483cb00de0bc4220c15504e30924013804d095a023400a81ff09da4b244b1885f10c6218447c885b12265234ac88f5700da59b4122836901c209c4452895705d6152c39785970e3619ba1e5c5b907230e4480c411d849200540ff818d290d01be08e824900de1c4c08e90a504920f2c25684ed25922184489850b0bea217c47c948d0a8e258c08e943f2cda180c79f8441095a13b447c948d0a8e1bec7329249207d110674190ad2172142485b43cb8b720476037824909da12a401983cb023a11040b084b1206a05647344441823a0f2c0378249088212440a990348923092400a81ff11261cb2220c4a9049213b40ac8491129e213c81a83010b66598c9619596823b0f2c0378249023a5f1a1e5c249095213b44538249290e047400a81ff079611046a143cb8796127608e8d0e8883101c24e406f823a0924037844111fa0554124806f08821a3c28088b508121a4a47ed03d0812349a45ac11d049213b4280848d1a2e4dac2da444180de1a3c12484ed0a0212a401980bd02c24d7c734406f888201bc852852782aa0922037c0150a020e4403782b9116a237c37785270d7e1ef447dd0570e0643fa293c04d095209243248b3311ee497c42e8e8d0a4e3d5a46fc249095213b4434850c916b0474685484f92b20922248d4fb0b6648a2220c441214a0474124801509da140424684911e7e16e4256804d2592258c431886110b6244c7ab850b0c06132485c90b52082117415c8301060a2f822dcc11d1a55124608e824909da1404246860526d6332a220c0150492047459094870952480432486ef03fe1404248839100de0ae435f87bd08821276396818c8923092408e8b210952480432486ef0a020a441c8806f0d7e) (ReplayFast.packedGroup 6 0x225c44e88ef248e11fc851498b9b3648047a948db8bfe33e22e0c4af1bd642947aa90ad004e170209bd5eb014e0abc38581371a46016c140817511b6251cbcb837326e22b4246dc0a7007a0a0415795bf0466008409481b90982236a1b6c6e908360c9a09bd08315ca13840638acd029205d44f189e90c6a15a42ba85810b061fc44f389e513e204dc4e0851f06da0386070898b05d61532574c70b05ba1ba420d832a95cb17fc2fb8f4691b71c2c56a82dd11b52b56b6193a9093d2b469de91cd0d7d2b3eb298bbe959b12bc83847ab8f563b7251bc14b1105281e5858ffe93f30124bff49b3818e41e24d8cf812c4e0e624d4c0612dea15a425245f183421f942f846858d0a2ed24b1c7f32055253675991091e52253487f4955895e3fe2104c9dd13d608244eb40a789d2029a465c427288122d65148a2b074628b23d5ce5b13564032342cbc90ff22f2a053c0a7201d1796746936d2832217c17d8386850b17fc79f40a789ca3e4480c80a7050a343a282c4f3116912563d5943a85a3179431a40a7814e17dc2778dc50a0a0a1434282d10512232c24a84e1208209a40648a190c6242e224ace6d04d21ee450c8861122612543188eb2919700c42579557244e245414a932d1cd90b4669882d0917b13bc5c84685814e17dc2778dc50a0a00c43468685117a3cfc25785c0917b00c4913943f052a3d0a342c0311a6217042708f548b8313bca1d944b10be129cb2d88ca814f371428280a70b82180c30285f5006222f40df88cb09e601244aa82690f720a549b7886710be218c28392532262216c18792730d0a01aa4aac4e1208122f67be8f431c7a3dcc45e8269052a0124161915d0a0e4db22e0cdc50a0a029c1428289037e138474190ad208203241348963217106fe257935e814f371434680a70bea180c69884e1215a49ac85c40a78a0a37140df80a7095e0b462708ff8814f06f417886c126d2232c01884f3009255a4aa5891312222454430913110b65c9c053914729ea037c206826305a106fe6e28505037e12bc2e082c3119613cc8d9886d10c250f479f45c18d1a37140188505037e12bc4aa84e10e161ba42538e83215a3d5402487e5231e053c2e0939b02ee05e424e8efc837f397c79f81bf2a95255627988ca8e5b2ab44038aae8a0b371434685050e5a0a1401895eb0b2a17dc2778d1d0f720a5442f8955244d1cb63468dc50a0a57ac2fb84ef28ca0b0c4d484a72b4a499c4d88fdf04d2457438185530ab21cb481549b18b2a17dc27795ef127a2184a1e87b91e8526a60189227052a3f7a282c2851a1e1a346e295eb0a0a40824d2c5e9094914164cc817700c25344a818fdf1dc609a428249a38aa6156439645058286166c282499f8a8e17724c2c635143125f636f80b092c7186c50c495982ae45ba4abc4f3226224244d99506925f097c03548fd80922bf2311c4af08e6012404782032cd90a168078f91050a031c311803b27e64012311c28500aa01f4311868d125e255c4ac93ef0982127c2a389630f72217c4328861121245444898ee311fa3f44302910c92c73bb482e955d09de4f6a4acc92f12ae0a14346862300aa4fbc260849f0a8e25643dc885f1212309c27785ff2e52138477e49598d1a0a1402a8623125e255c260849f0a8e00c403e895909de17fc09d809710be2424b948eec92b34fbc270903e92af1a349f7892f050a1a34311895712b23cfa4adc97d015d256602a84c1093e15642a98adb052a3afc086872d016202240bb82c304be45743819109252a3ca24abcc110509253e9dc966c925f1a349f7868d0c460a1449796e492931304b7a492f80aa3afc0bb84c1093e151c7098d8709de17dc4454623850a031c4978949035202cc9f782c300fa188c4a78df70f72219c92996a32ff243624a4c949125e0a142728957203237143dc886522a25bbc810495780fa375482b905d0c0a21a24a7c07d20952526063894f27de25224a7c92f050a139403e894f09c237ac61390a5208200c43dc84ef0bfe165442f944b12ab24249dc494f818e25262709090925f0a14b048f3e850b0a14807492b8982127a492c4c12bb9247e9f78e80850b13a414248fd89de17fcb2b9729094e4fda46fc6272f35229e14a8ae6850b139434693ef11be229c1428e3d11fa3a7ca5d886522a25bbc75348fd914e35c246fc8a71197138474148a78d1a4fbc46588a709e61a3402d828511be382c7c890f3030217fc47e84a7093e151cbb8803309e6521cb69885f0dde44c448495071362178a47ed36924520a5482b48df9196229c34688df0982384c47bd65b25f1237ea5d8bed10be129cb2d90209197229c34684e127de429402d84c1093e151c6f5814f27f242b245ad43b2896217c253965a914f0a1479f48938302245a447cbf313c112b629a84ad2721188e3118dbc850b0a14397d1ff0d190a16272868d00b6130424f85530ab22b6c9f782850e5e1cb470190e121e2439c2ca85f929b5220e96d84cf173d1cbe14284e121390b5687090f1240a439a149c53511050a16272868d00b613846e2828505aa0a4c9f784c115b6127c2ac85530e5a1cbc74f98311d4d21a62ca94da8e5f39fc7248e651d023a242dd84ef24461252149c2930d190b561428dc50d1a1cbc14982d4909f3bb482e81432ade522216ac4c115b6016c24f85590aa6))) (q (ReplayFast.packedGroup 6 0x1af4c364b938d7a08d25c6cb8d30a92e4683e9083105641fa5c6c8b902ae382a2a7c54f20f92e2e4b7907c970b17f48794b83902620646424b81a5ca04bc7c089b116fb1ba41ca82e484e304a409692e523ea09c25bcc4232e712ddeae2812911ce20ea5b5cf812c4e0e5a4d4c06101621b7c4d44adf95be2dac656881518f12d9685c8d5721e212bc5b24b6d969e0b525b5c80f101a201c63b4b699032200464447f58fea203463d4b63a1162d8c5b2d0b91f56387a5b1c2d514db42e42578d56944729b456383a914f1036eb5680db2f3229e2154ca23055228824b1c9f113e6258c4fa443f93be27c44f9843f13c12d66252856909412c7e6018c0110162f8a57ac6dd124909d657a8b6b16d22db413a8b1e96af1b742f94837906e372a5a8c0332e152d3e2fe8b498c0643ca4d2c6dd13490eb654487f315190506845814107592986530906f195a1fe463b49858c6a261453a82ff14692cfea3290750dbe5b1259acacf21e12cce12096ac965f29d452382f51469293e85685fd21710eae52783ab2aa1293e52783b714bd2ca6543880315192c9e53b8a790ff629f2591c423025e0e544d84b1daca64f32585c3571613093c3744afd952e1afa57dc34f03f2051411c47698ed20dac39f907d206a1f64845870314d62b04561843f14ed2bce16a907c95d341d499e4acd86ae294617286e8944f1b8c460852509490b5670182d521390dae528836b07520eec52749f7893216424f6c241158927564b78e032d2642724b7c9d52d2642b44b790a493ab384c4b78e0a909f415c6ea9041109e39b24c5c9ef13ae2a5c4ec83011fbd1106220907c828b1db40a2828c92ab11f484e43ad93ba0eb44ef478188a25dec842435b93ba277c4f989e1144e1e041ad4423884e108c37449238aea127a473c31d08c63dd40a2d12516ad05060a081451c2105060ac81411e3523063af91948187030c80748bd9c0e43949c890a08fa3054c0ab8dfe8ec3075c19744419f2a11046ff455f8abe11fe900847f1bfe38049f58d968abf379484c8e7d1e9e4d9484d42ab9bfe0aac7004171928e029a061c0a709c2030c324817124ba371444c8d311ff111ae113832e889b4ea425395f6873b4edc24f43878c625e6a061c0c302e6029c38582af0d7e0e1c3b091bf2aee47321c3c3870186029c38582af0d7e0e740b884e128e208d4b6b846b089a53242af819b25d511ae59487d0870f030c053870b055e1afc1ce817124ba57ac2708173070e11ac2268b29165d0e1e462817305e21d848df9231239a09fc916832705864bbc59688bd0b724da41c38d2a8b73384c70585b91bd522f64aa8d0e8a9f2b34691446b818623140b980a70e160abc35f839d02e208d4a64846b28821ba418b8b292ada422a235c4650c62544a204d79f1956329c3ff8c7482f73c8c6a8952b1c3105160a28d8c82e310249f78409014e05ec06181711af213843858afb1316348c35b8acd13c6155423589e90b02186c473446b8bea27b44fb440982f6030caf581b30c9205c46bc80a709c21c2c57d89d5131638d48418181161505eeaf58137018605c46bc870b014e0abc0bd84090a9e09fca64855f164617cc37187db08d60caa2a7c0a7055e1c2cb9086be893b1b9424b85f28813173438580a7055e1afc09b80c7242206c48e680dd0abe039c4ec898b13ce27044f589dd0a9e0d7c3a98923118258fa0bdc70b014e0abc35f81711af206ccb90827f239a27544c590831c6a10240bd8e28826f029c1578ae881871c2c05382af026e1274b5881970186197435b88bd003a02fc45696d70eb646fc3f086cd0dca1e3c2f9908b0246125c5848ad182a6055c70848bd832e04a40978f81136217bc1ca81e50e4f2c8419740c38e161c9c59380c2893b04dc0538175117a1adc4c987e10f1e127409285550be512760538175117a1c2c57d80a7026e12743858175117a264c3f08357025206941ac8b210d6e0524157832f089e0dec473c70b131627bc4f989f1100e422a45ec2af0e162b4457e80be90632bcc4738b3518760eac62744b18aea45b224ec70b05ba06ac24e4387a59220c41c3885e85b32c7490090b3117a42aa09bc0a7026e0b6459384b0965b387c6ab8d3121712c7670c8df11c223364016969a96132d3c58483bf167d1b36bac86cd22f62c744038c86964f0abc385834d06da473411386be89631c2c57d80c3855e1afc8e780c3065d0b6609b870b014e02fc25880a7026e1c9c05f82d9164309fc9d4911e85b3029c3858137017e2c8415782d8928325045938c45076e31e2588cb110bfa17dc85592011c212c465888e092402428a593c3c5077e30d24a0cbd718060eec5f142d9865e0ca422f81d703c20b649d4933106b11c9e05f870b055e1afc11a80c309630b740ca84b0818753249418726817f1c2c1578019004202fc0618233047656e413f94c9187e2502590c137014e1c2c1578ad1132657140968f81072a0d5c1ac94c92d752c463018e19272242ca585ce751ce64e446b341378e16029c0ba813715f62bf615786bf15a2473413f937095f70abc32e8227237e0cba568d2850d7d04de0ba8149026e262e05382af13b22ba44ee83c5075627cc94189de86db1c2c16e836c8a17262c277896f0a16244c48d88ef113a11fc0e88f509317262c56881d095e710ac61888e695a3) (q (ReplayFast.packedGroup 6 0xd6a083c0e1014e08fc08386b32865041e11f80a7018601fc07080e5020e05cc0eb86b5046a4dc4587812e820f08fc05380c300fe03842b18507020e1d6c1b7846908360eaa2b1c0a7018601fc070841908d20dbc08343ab918a258a11fc0a7018601fc07080e5047e05cc35883ab03e20ebc11a937109c204bc3ad8f8101b6187403f80c309350eae053807f01c205cc3588131018603940ec8121032e138435a823525661d6c1ad8a230936036c36e84a1094e153c1d582990b71153e516880b1479126e41b8b6286b740d4845831311662c7a11fc0e10d62030c053807f01c203940f981e9047e1d6c1d79371080223140968b0306b510064f089d713d627cc4f889d91016081a1d7c6b501c10d6e06d828f95a2422a11fc0a701c2041e35a823481cb11b40a4817513c22fcc7a586b113e60eec4ee875b13e2202c7be40e180fe030c07080e5020e36840ed81e706f21e0495b410781ca029c1ad828f014e1afc14884e10186039403f80e106b607540f18173020e043c8f28395025e20ec3ad8b63047e2db456f439593621e341ca835706b10d6e07280c300fe03841ad81ef0b0a2e3445889e113de27c440a906686b70394061807f01c2039c087840281cb030c03f80e1014e03941ad817303ae0ebc1eb8b94875f147435f83af08020dbc3c043af90764ec409789b10f1a1054584435b81ca029c1ad80e5018601fc07080a70d7e1384148849b03d6187428388c513de0eac11f83af16c5141e094812b161e20ea24dc0e10846077c234837b16ca2e34137440388460da61ac857b0ae25daa072c0c300fe038405380e502e60da41cd840323621af43c5986c8807029c5c98368875f1c0c16a439b8846065c0c9944106ae47d437443698d7e0a4427080e502e604c4061807f01c2029c1b4875b073607c430e83ab16c608fc5d782d4875740d48338d1d20ae414c6ea905d005221721cdc6bf0456076408f819315fa4b9407f8391893627da1b4c0a709c203940b980c300fe038441d93b1038a26640f8812f16b226c43c6867916f90716090836b047d039607280c300fe029c35e823526e24acc8d8878b025a23144c540e58d7e0a4427080c300fe03840de868f01ca1d6c5b286cd1f022e3421f40e58d1e138405386bf0522030c03f80e103d2108c0f981bd03f620ec9d880e50aea15a42c0852b16ca1b347c0876881cb2d6433c849f15aa15ac1c140e188da05240ba88b113c22fcc7a1407f81ca038438480a709c200f40e2807f00b6127c086814902ea159c4f1946113d627bc4f489e50a0e25520e2c0e5036f016c053803d265503960708709018603941be91db02890396360868f014e07fc06187f10e1203840db81c503b611442318999275203944118acc81cb1b0434780a703fe1fc438481b708a2076c6d0836915fa039403a4369814e1afc2708b77118a2dac4f989dd13be0ebc11fc54f10510716360868f014e07fc06187f10e1203840db823f02e6078c0ea81c5051f516c5c941c58e12211c421875b0fba1f6441d81c4847f029c070823f0f6e48c45c9423f8d821a3c05381ff01861fc438480e1036e18c44239513174215ccbb541b7829205d44f58e3f072227bc4588d1d1e86415c829870510fa25ec470828e81c3029c4a380e10f5e1edc38480c3014e07ec0db823f23b60e6c1b4813102e65ac420181f10242064c27086bd0e7e05141a7837f06e203fca388875094e125c2c6852d17160eac45a4403a3b61c2441095b315990e6e411846306ae0a321b4c1b70c6207ca11fc1b701c21ebc3db87090186029c11f81732d6218c41b481d7239e208c22893b116150da60b981310186029c0fd81f10326138435e823525661cfc3ad91cd069e03fc43a84a7092e163429689d4847f06dc07080a7047e07cc1add1cf172508fe31881b781c21ebc38487f10186029c0ff814902ea270411f91db028a0dfc1b8837713e227744f081b7074626c44ef423f8e1227bc4eb822106021af44ec42219a3a03ec7a140e1814e251c0704185989a30e41d78c8081c3029c38486bf018603841ad8185043e08843b691db047e05cc57d92350c1d08fe47381f2830b0d6c06180e1014e1c240fd81ff0d1e169c0b9861b0c8e075c2288463275206143ad856f10765dac8c441858d8220f43078f810fb208fcbb586790ac6154c39f8741125a061488c839b1575061653389cb15722adc5548a0306d2100c0c2439ba2322a4c55f89cd07362af2496ca1b22322872414d07120fe4d7c6ef46478e1207c44238423032215bc3bb87928c37169c0b9835b0186038405387091242183c3ad93b1093e029c06180e103f6268a307c847107a075c7c0972d1ee9169e1ad80c301c2029c38484e103fe07cc0f5845108c62ba42d3857b094e183c2b788292ed62942307cb8d13e627ac4e089ef13e227543a5839a8af7248456a435b818618c4070c0a70e121afc27080c70d1e05240ba89c113de0d6c4eb836901c227a430d89e30c1e1d6c2bd954c8c1f27a44f987f1108e20f44f898210fba3e043ed898d0c1e277c4ea892d149a277230dc0690a0e34e21adc7f103fe087c11091db0c8e2bec1ad9235167503863f883690c36278c2ba85690b0227944f398210a3e038230dc5f500d2186c6958d4319a621a46a54ba19086211c3ee929e97330064bae4b95814e) (ReplayFast.packedGroup 6 0x14b4988873b0a4a5dac1d3832f0856114c22d93a9073a0d648b984a70afa03dc374817705be5dc41cd43c3877a2b143fb8ac2877b204c4008ac88737157c1cd850a874f1164293426f814e01e415c81db06da1afc32e864909c213a41d384a7077a0cbc229845b115e18d41e183ab0252097413782d887870f0cbb597490b190f0e07984971d8d0ef6053869700f10ede58888a88757520c0b643a79242029c03c82b906da55e41ced3a907390e6e1cd80a1240211fc6158b9687372b3c23f90a0860b0c0417b8a0e82e32abc8dd8a54824f1cb4558407989d201e2083cee1202e28247fb40c3959e3d9c56990a080f3029c0618079020e00f424d8171014e088c05386ab0d5e1c2423689472f2e049a0b8c107018605c420b80a700b6088c1824171814e041c01e849b02e20e460538223807a4b120b8c0a7020e01e40a4817502e25e5c02d803d03fe1304042822313c227644ee89f1076e46ea18ed3cf00b600f4043849f043203d4ba54305807a119c94096dc824f1c2457a83aa820f01e435680a700f219740618127020e0c1420b817502e646fc0ee81d703b6266418e812e85b30b6445e43418aba03da182c107024e029c03c865f018605cc35b830507361d6c1a08123115a5d7c3c787d914460e4441b83a7100e205453d43a794ee29ac1d48ac28723153c5b143418186029c03c839b277a018432e8341069a0d3cbcb875b024e05cc0ba831d07210e9645e8a6d05b10e46030812f01fe07641c8439b860a01e4061812702e61adc08388310242048c4cc8b2306390e5653688bc863b3e045664305814e01e4061812702e61adc08380e5063a210c3ec836f115a0c121b7c74d2f350c763188174860b029c42187d926ea56e2138cb1115be0b6210aca77182e2b0a093c0790d6e029c08380790cba049c8df80c303ba085413883c314b60f24514427193ba27641e289f2842b40d45c6814083b70064b9d414193b227bc18089d6824f01e435b807902825e5c0538231044e1d6c0618107060a08540ed814903d22314093812504e10c1603c8141014e089c3ad80c3020e0a3c10ac0a701ca085441f87d913250506061810700f21adc0a09035171a266c4ec428f851e0c141de83b114bd0c1651583a714590a3e4ef89d9074a278210ad035118a22c20eed1db06ee05120a0cbd506de27841db89dc81cb41f481a908b01ca1c0cb578a7714720bfc50f41278cba064cb8886b72b8a04a47c0839500320084093875b044e46fc366883f20ce0a3c41b8aed16260c14583412784660dfc1bb86cd107e0a3c41b8a252115041e35d807880ff02bcbbf8b3e80f301e4053803d00fe030c0938141042a10fc02d831d06821cdc8e6875b007a041c10b802303ba2314062971d13b20d54252883708d21b7406d41dd842e016c18e91cd0eb65cdc57a81dd161e10640954215842a029a0a0c12700f2029c01e807f01860e6c24d843f02810eae06d83aa82831ac4053803d0476008424381410469126e02d84c1010615cca664141814e0a0c24d846d23b211a4b848ae30cd2231456e81408937029c57a81dc87371ad409341dd81b60772093c07900b6029c093831d239a085435f431d807a0a0c1b98080842b016c01e821f2655049e03c80a7007a01fc06181270d7e08ec010821502ea05cc9c0839b1701085605382350d7e477c0ff9285118a2dac4ec89dd13e22d2c4ef4127814e01e401e807f0186049c141831d042a10fe9628174863b11b43c0831c842b08544628b6b13de278421f8815101e55b44f88b4513e508560538215050600f4369974b072a108c095443fa1162b4444a4127814e01e4083c03d00b64caa03cc1070d6201e2080c9e113e21ffc4fa407980f2030c8ed8145069e041c03f812702ea05cc1cd8999020245921adcb2706b620544018ac8877f0c0c1db8a5882030b94374861d0201049e03c80c323b6041c9418126875f1f4483e435b95821ffc562412780f2030c8ed814506e201fc11f9169024e23144f789e113e227744ef8815132d049e03c80c3014e476c0a28371020e1af45cc9284820f041c061807f00f208fc8b480a7024e05cc1ad8f810246036c35a83ab06e20894125828c8757422c1ccc83706df28b4bd18a3c86b7049c0b98175020e1bbc061807f00f208fc8ed91690eda029c35a835b025e0064010823b06e260148928565124215a42b881f086b704c40ec811f032e0d6c1b58371042e08949d4802286b7422c1898ad91721049e08380c300fe01e411f9169014e1a3c0ee80db1f02049c462888f087d07768458ad103ba27844f9821f07762772093c127025508fe91a976b0ade24820eed08b15a2076e4f089f3077e2762093d1db0eda029c35a812d0032008411d8371300a0d048b1976b049a1ccc2aa9786820f138403c80c323b605141b8837d06fe0d3c03f916901ca0dac7c083990dd21b3439d873305ca2b442a28061015e4884090954c81cb41f481a908b0e0603865618ac1101629da03cc0c300fe029c07080e5020e08fc35881dd1b42076c59592b706aa106c20a8079075620ec09341dd814e01fc083823f0186038407281dd02e6078c0ea83af26e213840978f810bde036c24d423f8eb615cc2c393b1093d077608380a7018601fc07080e5075e08d49b8875b08022314094812d03ba065c7c08b3315a2)))) (q (q (ReplayFast.packedGroup 6 0x1b7c03f8401040e5a24b3c407f87b2078c0ec933108520d62012c0ef0d5a029c03c82b90e16000c19b817b25661c248d384e109d21a3c08e9067004a26140618acf00fe0e540268f67029e4392012c0a700f20ae4077870b0e12000c8d3833702f61ab427084e90d1e00940fc83f6840f265409d8d8c823b285c530869b01ee047417f906f101232220fcc1ef03e6544c20f8368804b1bbc098815d2fea2ccc1d2836d14da0aac4898861004a35049648e110bee3862012ca1914ea28d45588207155d000e07786ad0e161c2437784e109d2029c03c82b9074207fc3479471046a097c8ed823f00060ddc237828d089a05ec0fc976b124209348cf823b0ad20fe4012813102ba02c40b8824f06da350415595d712264efc6bb424f836a07063018d410bfa575c74e4003814e03bc3568079057208d438483fb07e60e148cf81c1000618d20e0c0ef0e16029c3568079057208d438483f3233e05ec1a783fb026208fc8ed947109c213a434781c102da2cccb609067049e26641ca80c3165d0e562538a6d093e01347b390eb21ca3a6c138c54727f105ee8ed876d051a449412686ec800701e40ae813101de1c24385823f04be1ab437784e109d2029c15c868f0bea26a406d836d14da14444898861110e09c4000800302f63c6c75290f91a9244ac708436d809a3c4469f90eb22563a6a0e0c079014e0ae41fd815d01de1c2438586ad046a08fca3886ef2e8202c436f96f5094e13a427080a705720fec09883f3233e08d40ae91db073e1dec1c281ff0d1e07041b68a7514aa2d7c558436d836a3504155891310c209c4964802d1be10aae281850d09de43e49af8e1882f705ec99b84ef19ea574c6c6427190c2221c04b8e11259e36320e0ca6103732d3c0dac2ab280e3fca07bc1c10bf2180c82840ef89c213a40538079057207ec35f86490cba03dc19b8227043a08c40da83d107c6105c42a93a9004606e4077836d22e611bc457873b091209c40ef8b5915d204ac371884f044308843d1436f93e627c440389ee84e3176c87f8127170a22a20e0d0550bfa413a077c45b08b222bc31a91730e7612242c680ef29de3b1a0dcc3570f1e2eec1ac41b5814e01e415c86bf01ee08c410e8227066e192427084e9036a06e41b6919f234e07041fb813102da09c422684230fc62eda138c63504e20b641b78ade86db1f643ee95b92752008c06085290f25070603c80a7057213a427086bf0c9203dc19b8227043a08c40da81b903f6467c8d383f702ba0704ad9839527522d64371836c838307045bc8395884a0db6427826fae1a1e8c1798301149107069d487eb00461cecb8e8489018a549c2c641b986ae1ba445581b90382210c41f85810ad60e7424f841d003a1d1c1fb41c18c6a469cbdf9067117a2b3c4c241b98372210c32b883e8373469c3668121026226541fb88bd083a0d64ae291f1096633d44b68f22836b029c03c82b90d7e11ac07b40ff85b247c44ca84b32722363207bc0a700f20ae435f864909c213a41d0826f01ee07748ed814507f60fcc1a7837f06fa04c4090919f0f1a211c0da934f02da266445680ff223e12640dc89fd151629cc54489c7038223920dcc4e909c206e2182ca3914ee0bd452441b99332192445485c11131048641f83a681ef029c274826f00f20ae435f864909c207fc0ed80f70242105c1b681b908ae1f6422695b90aa6159429586e30a5a5194bb8896f0abd08861828a1f05e629220a0c9c1028208820dcc3b30c920e8431a846f233e0fe409883ab037251940b886e32dea129c16c8b1106df028490082aa86db048420b84e901ee029c03c82b903b61afc32e864909c20e841ab836d0fe2115c1ac836f10720e742ac85750a5656e43c7839307aa0974102c9d713ba276410289f086df115c1ac93a90572076c35f883d298e0e742ac85870a5656e43c7839307aa0974aa6436d8c6a22bc1e183952ee20b62090c4e904de03dc05380790572076c35f83fb07e605b41c7812107262664adc8acd233e0db49d4836f0aa60ede491852a86df0dbc9ba436da49e209c1c185530af214aa07bc0a700f20ae40ed84e904de1afc32e864909c20db4224845508ba1de407b919f07f204c40f2844d05b20edc09340f7a7520d5c37486e506b20b0c07b81df16824cc207bc35927520e7424b943701ee06640c8894d07870f0c09343c595822b143f98ac286db029c03c82b903b61afc32e81fb07e60db41e2874d0c62210c42387d3230d0f16270836d094e01e405382b907f604c41f986bf0c9213a48cf82d90d9a160415c83f3233e129c1fd86bf0c9204c416c83b704f10db603c80a705720fec0ae83f306da4484b73436d924201e405382b907e613a413784e1233e0db437443a78d9a0e921b6c2b907e610741fd836d2b660b921b6c2b907e6467c1fd86bf0c920e9c09882d918e20db454343a7872a09e41b68a7710222b0a1b6c8190fea2da213cca75155a200c559426f814e01e415c86bf09d209bc13f8279026e2c84a6493a9017e0304076816d2b7202bc1fc83fb0f1a2d3213cc0a704de09e413f807905721afc10c82290c92138427484592e3204c41cd86e9187e22ac1b69527094e07c4bf885810d9a0b621cdc45907e610843c683a686db0b7461f93a901ea127a137c0a700f20ae435f864909c213a41b681db04de) (q (ReplayFast.packedGroup 6 0x108c3f285f2828b5dac1ac8565035a1b8c56641278006533c274804d017e01e435b80a705720cdc1fd83f30d5a197c32480a10006049cadc839302d9049e0b695830aee15d40708095117a078c54340e181c2049c4078815158d049e53c880714f502fe050861d00050286026800300f2029c0508873024e02fc073846f08324a32073c3770a1102fe09380a1014e01e42748003057202fc35880e703364a340d5841f02da0fda073c351069a0cdca3897630dbe1b74a3285ef2d8206c205fc4e9009a049c05380790572028400181fb0d7e1f043da873f0ab65dac2f68423017e05141ac81a501ce050205fc003014e01e402680a105721afc3e081fb0f6a1cfc2ad85eb2ed6049c439813709c20e840ff8509066e45c4a38858d093e289c25380bf20ce40540f18304824f01e40508003024e0e340b8819ba75215542f689a50bd505c605382b90a120cdc8b29471134a49a209bd1a7047e08d2093c0a700f20284439804d09d2000c27082b9074207ec0ff86bf0f821ed406e873f0ab65dac2f685f103360d64284833708aa45c4a3881f30b1a127c098852d094e02fc70f9693217102fe05f8aad1582205c53b40bf82e220644098a788143029c03c804d09d2000c27082b90c92197435686b7017e07e420b81dd040a5dac99188af08de0de409b84a702825be4172822120ce049c3d280a0828309740b68140840b155400141f98d6e1ab4053807900060ae42aa976b0bda17ac21187e11f0a0cdc10e8231263d04de8b6918f1496005c00f972e817f029c03c804d000602fc3f287e12b72156cbb585ed03360d6422a8079014e000c02680bf0fca1f84adc855b2ed617b40cd8359066e52b435b82b91da903064068b82817f1ab41ab85ef0dd2504c8fa404d814e000c27481f90e1601e415c81fb009a1afc8bc87c10f6a1cfc2ad976b026e4ea41ac84b1018214aa026c0a7000613a40fc80790cba1adc30e8137009a116c22988af2752463c2aa84b10b065dac1ac80bf0fc2179cadc80c1266102fe229870b2ed60d649d486b709d20ae41d0849d0dd203b40d28317277a14acadc975f07aa09741b78204809b1c2c05382b9065e013411383fb017e05b20fcc079000607e4385845b0f7a4b620fcc0a700f2000c0fc81370e160ae41d081fb040e1afc8bc87c10f6a465c39f855b2ed617b42b285eb06b21b8c0d2832b04ba05b41f289ef13b227c44f489dd13d6204c1054207814e01e400181370e160ae40fd865d040e114c112823b0fc21cfc456855b16421594371832884770d5c7e485ee844b029c001870b00f207e410384e10cba22bc35b864904ba05b41b78217965a22f2103c0a7026e1c2c15c832f009a08a410c94c901da03d42f641f98e160ae40fd81f90d7e45e43e087b50e7e156cbb585ed0be24aa20fcc70b057207ec32e86b703f227fcb438393115907e60fc83570bde17ac21195792d8507e622c87e50fc20e6c1cf873f044e0fdc2ad87610bd9078e47d8f7d163642e20e0c88504825e4c40b8ac8836b18042fc8f6082f727cc4f4881113c10476030897d2de9045604a80fe809b1c2c05382b9026e1c9a012d6af065d000e05380790572000c3da86b70d621ef401283e522e608d41ab86e906ee0c5c1464025814e01e415c80030d6e1ef435884e109d20094a20919f08462de42128137009903be8738f0d1d3234e48958e02809b476c9b88221025e213a012c0030d6201e435b87b50f82029c15c81fb06ae009439f804d0aa6030c3b691db300a51c424f8575173214aa061d37125660eda026c025014e01e415c80030f821adc3de80dd0d621384026835b20ce02540618aad14ea0c0c51a40dda34e475c11a404d80f2000c3e087b5014e07ec012873f0d6e0ae4026817b046a4dc495983ef0aa6127c76b852a809b01e400187c10d621ed405381fb09d2009439f83570f7a1adc27082b90d1e14248ef917103e604c42a98a4b0b1a129c296835b12de0134b4990a0812b29b4878402580061ac4374835700f21ef435b87b50f82138427480a703f6031c360917905ba465c9d4844d06b21cfc06e855d0182127c295852d0aea15f4998802506b6030c53a8aaf15662a741b384050e4900960c889d5040e1024012807f827629a2012c2070c0617f48d684b28007138427480a700f20ae41d081fb01de1bbc384870b0d5a000c19d8337234e00941e883e3022a1b8436e841b242e45cc03f85652752113439d877b04be085c112854513f6008c5ac971d2e22176c08e90ff037202544e18a3b091e28f204ac1b50bfa070404a8e0883730cf44f9411d93d22a3c06689c8822b03bc38580a700f2000c01283d107c61c248d3833706761ab427482b903f607fc0bd878f26e24acc39f812d022a18d40f3844903be2d641a095f4822b045412b825d13ae27644f989f113d6276c3a587d4822b0e84360844915d2045410389f50e92277a08ac2a900ee03dc2a9976b05ca16241798a71147900960778709000601e4053833706761ab438584e109d20ae40fd81ff0d1e009437086dd233e0fdc03f822523b60a34226856504965c7408a815d03720b4408e41b98372030a08eca4714ea28d41538a6480ff4acc43d84a50ab2154c1ac87e30e7d009607787090006469c03c80a7066e1ab438584e9057205ec9b892b3004a18d45ac80db0cf2) (ReplayFast.packedGroup 6 0x444c75986fb0592292208ac2af03fe000c34791a727620454270812102e31fb43f3834d0e661de2090d1a70242469c845836b012a05c42c381f103e60714910412181ee09e208ac56b0b02127a07bc275030a03da07ac6bb014d039653b83bb14b1029e07a86bf0cba01d407280a723ae2dc40708398814f1afc03a80f501ca197432c80030242038405393df0229048607a800320ce0ba411041158ef20b941a7893481eb1afc32e86590cbe01d400195bb022a09fc8eb8b7101ea0d5409086cd23220caa090c6bf0c92422c04a8bd505b10456add86bf0cba197c00183272c5a04541a687790d9a03fa08ac0030d7e0c9cb1695bb0cba06ec366865f01ff2cb480a407f894a15bc250407589ca048427482b90d7e197c32480ff017e01d486c81c7117901d608a8449057213a409080ff017e01d4ba5803d0d7e0864369865d115e000c8e9868f036a2b740ee804100fd06d60f283c280eb045422a82b9024203fc05f844900ea00f497b4115857213a409080ff017e1afc32e865f0c92000c08a91d7044e0fcc9ef86cd0d1e050208ac2b909d2048407f80bf0d7e197432f86490d1e04541a6877901c2050208ac2b909d2048407f80bf0d7e197c32480030d1e1fb408a86cd028306d402088bc822b0ae407f80bf007a1afc32e87792c0a007c99c40bf8d7e000c321865d0cbe4dac26481b715162a1c05f8a73115e474c0a09593002a43ba05fc80f017d03fe15c86bf000613a432e865f0c921164add936b022a1fb40ed91d7044e1b341fd815d01fd076e3f684592b76076c366821683b711645fe81bbaf1e1de2090c4e909ca000c15c86bf05ba048422482e908aa4ea48e9865d0cb2076c10c911d0452447c25284a116b214a42b8873f0f1e0f541c981bb03d5076e00191d305721afc32e88af0cbe088483383c303be0794427812902562c3c0ed412185ba0ae435f865d0cb2197c001812106a60d3433e877905d208c449291da8463192417293451e920fcc0988231024e03841d2412185721afc32e86590cbe192400187ed05d20b9488e91d7044e0fec098892502410b9611090670d9a03dc3bc8279069e15ac2c093d485bb0ae435f865d0cbe1164add82dd022b116435f8649069a1de417283272c320e6c1f986cd071e0452172c34d06aa116420e919107ee1b340ae811485bb0ae435f865d0cb2197c324800301ea0b745fe40f5843209fc88e94c9045203d42b242dd8fda0bbca3c834f00ca12843bc8565094e1b342a980ff28221cfa168c2d1077a2b043fe8ac485a32acc55787fb15590aae2cc83ca85531d4c46142a789e22bba0d2c019034909d64068b6884af12bc4b4424f89da172a125c03715ed090e0478aa284831d14463423f85f2090a00dc03d003508ee3f88bf0846b1be44c74225811e1ea210ecf311ea9084e17d8a4283b32ca4539412f8eb620eca9c8213025a04bc0ec89071032200453e4213918a05ccab641bba63a06ea105d08315ca41f2103d0c1219e42446fb90c70b2a00cc2fb820582b24cca0dbc16b099228ba073c1b70335031e06380e6810300f48d3919727620e0404041fd8c3a504a0fdc5f7219d07e621e8f3e830b0c4c21b81851902467c3fb8c828237078c08d868483c730145f187f91805059e01e816683bb04ec6f9813f1afd046e5d4811a836f06dc7f44185886e06120dbcfd7053236f20dad0cd1bfa4e4484b41b196a641aa0d2c5290209000e001868c833743646fb90c7219e4244902907882e32a2c5298a8d14e61df43fc8b5e82d713849b54145875a2a2a0a0ca8b15122a1c40390d8804b22bc012410581ea1582073cdf726d24242053d1a7115e20c203cc4c111bd000e2728002809b296c4e880cf1531000e00193ef0282029c03c804d10e6000c03383a10d8218d4085810501ce07f40a28281150a11bc39483fd082a106c5008a6515661e141c488d5135a1f5c79f81811cbd05160738873057208d40a291cf04ae1afa0a2c0e710e60ae40ff823526e2469c8e783d107c613a435f812d0e16485c12e8274820b000c26080a700f201344398141021618d400181050502016c0b882b903f6577424f816b0d7e051436f8b2f20cd05c60538003007a126a0b5c7c10f6a5b420a2c6bf0dba29820a0c391000504de01e812780b613048c6410b966a2c740da96511ec504160db8002818713041ce40bf8606419a050c283066e1154085838280eb041403a95bf225d0136053800300f2013402d86b7098224841ce849f0aa656e43f18212809b000c053834d069e130418e4003814e01e40938873009a000c05080e7017e11bc2aa816a8143029c03c804d09d20ae40938873026e028400181fb0282030c0a286b1017e1554bb5828d046a0cec39f975f07260f6412e8400828b1afc3e088d281870ae42ad976b051a030a0a0c4e9014e01e409380a100060ae419b947102821ac405f855516b21b7434085f28283049c053807905720cdca38804d069e14248b884e90142000c0fd86bf0f821ed439f855b093e15d4ac1861d04ba05b4aa641278142013400184e90d5a049c20b81410c3a11bc41687648283029c03c804d03ba105c050800305720cdc22a837903b605045e085e703522b32093c6ad014e1adc32e8003024e1554a6780a700f2013400181712ed60a3415c877901c2419c0a2826e82e3))) (q (ReplayFast.packedGroup 6 0x96000807500061fc47ee8ff7202e01f422c81830c063434b1680248193000c812407580ea403a053c0610dee17f427d87cf12322444ada8979121219ac95e84a509a6267a03ac12b00fe1bdc2fe80010fe2000c06487ed23a258b4053819d227601d400a8d0680eb44ec27d802d095e0054b55864909d21afc14880751b7904ae00087f1000603243f6962d033a44ec08dc0151fe10456260929a8193046c03f40a78fda58b40ce903280ff000c8144075895e48a2012c4af014e0d6a000c001201a13a40008e5b000201fc01280c900ea36fc16486f909f61f3c14a87b92cfe2d54433885f04ce0984929897922620c2c11a86d927ea10c431d867103124cfa03ac7f100ea3e2a064c0011fe5009601280011fb101fe03f800189d2139400040398062229a000c7f100ea0094001800100721bdc2788f8f019239ac6b78e9d0c062ad2064cfdd1b86032480b4039a0c23f2c70b90f701923aaa000c5fd09de00943f88075022a04ac37b80010072395455a8d648073000408a8039004a1fc403a812b0f9e1bdc27785fd025e0b2445380150a1e244c48c8911240623bc92989792262242411a92bd27ea452c31d84d30316062402885dd0ce2257c4b089291b8200548f58851090a1e4432488d10d7e0a44aff412f8002045401c80250fe201d409587cf0dee17f40018db709de5b4c573813105223f4c7a48ac480031fc403a8e43004a1fc403a811502561bdc27785fd025e143c4889131229600046d285fd0dee2b9c31286f709de17f4adb412f9f3a21a46d3412b800604ac001812f09de17f47388d75056e3a8a097ce1d007217f4337886920b504ae27785fd1f4636cc15b8fc6822b039c00180250fe201d408a86f711b2143c48988611f0e00942dd8dba822b41146f78e87215203247db402589d20092063cd4f21ee3c842578a0880ff000c877402589ca031c3f88075004a41f43f8807e81a31e7410240c78006031c08a8e1302363872063c7f100ea000c012811501a2420c88386f709e2031c01990170243180c40d40c781ce428c7d98155018d0346068811b8dee5ae2068c0d121fa17f443441158fe2474c3f391d12c5a1ccc07091d7065903468548fb720e60cfc8a982ce804b1fc401240c780625b4a03fc2d51f220a7c7014025800600948e8845906b61164159802500060482012c4e100ea0094001807f01c2474c07783c480ff01d4012800302e2469c03f80ef042a29642a883e7152a03444f740818a6a438a03fd1a70d7e199c3ab8779115e0d341f996c707f5009600182b308b21afc33387e70d9a1d5c012407589d201d403f803d258a045203ac075025601fc04080c70006474408d91cf00060b442e185c5028203bc52c80d1152904ae03f807502d604ac1418081007a031c00184e1021a4b14077811b07ae473c097813716e626ca09bc07f00ea02040ff83a1281104be0f283eb12d611a457f874e82571af40b3411b80ea01fc040800323a20d6a040c11b23be020208dc03d0d725abc8cb91a7023503d6bcf89ec81df12a480740dd8492412a03fc4e500fd029e13c858103b101fe063800300ea037414882b90d72138417491d1014e01fc33b91cf028a2bca03fc35b0eaa477c3e2807f0f1604bc81a40dd89c2031c001807523a203d432480dd014e0d6c16891cf07ae07940ef8145025603ba053c2e920ce029c87840dd8eaa037207ac2e923a222a407a8677239e04dc0a2c2d1095207940f38a5913de032c4e740f585d203d409bc0a720cd03d617491d106b612a48ef91971492287c5a7826f021e040c07a89cf006e5aac0348d1c822f057409540ff8c06045c99984cb01fd045e01380331a4233bc5cd8d2e81ff180c3b593332da6166c37b8f20818f139427080c7055e01d435b949501fd031e157800300ea47443c8813707ae116433b8145030a07940ef812b022e00549d980c71206081a0c2c67705a105ae35b8074828b0b440f281df025611040a0c9f113de1fec4fa411794722b144f78a0514d60ec419081170f9e3bda09bc00300ea4744157835b0243477c8a0919681eb132cb8194db2101039e30185fd2145031e37b8e1d216e34c46aa40a7814e031c52482c91cc5031e37d80a79c4a440c85e81bf1ab901feb86807f0e86084a03fca7705f2292203ac4e509d2138403a807f014e031c07a80e682374934bbe40e781ce000c8e98015022a41f40da87d115b903d645784e10cba1afc14880f4818f000c05391d300fe0abc35f865d115e031c08a40f7802a4362063c2af0d7e197c07b828125f6129c06340f782d613240a240a789d201fc03a80f7014d045686c801521e103de14884e101eb066c4d9801505a902fe00a9078814f01fc03a80a701ea02fc070868f21b2010480a40f58d7e197cadd936b018d029e35f865d00065abc3bc834f069a043c05380030d7e19743bc834d0fda0d3cb5791a70cbe192434780bf05da00f4119801f010e16040a080f70236250481a40a785de0c9a03fc4e9000601d4053807f23a640ac0da8b8d15b901fe8d388af0e6a197435f82af01ea14748b4867d276201fa053c223014d03d609b91d709821cd488e95dc814f029c148807501ea045407084e116c5045600182af23b61fb40ff868f246a1384128806516b2048207ac0a7055e000c174807501ea0454070906721e2) (q (ReplayFast.packedGroup 6 0x81607c81e58bfe224a0dac5ff042d049e05e8ce481db005474840c3840a139c80780c3204203b46e584ef0066081a076d00f017a030c3808205204203b40938d610bfe5d3a093c4ef00662a942ff8e3c81db403c0619021040a03b4380822081db1c0414e8033050a2b9a061c3b5201e408427780c301da372c380829d05163452076c20503ca030c8078701204213bc10280ed024e334c257850d122244c4aa48d86824f1c040af89ef006e334c2578b0d019a5402076c7011efd030e0da900f040a408407680c3002a387c14e80330132217c093813b10fd049e0b4803d2b8a51acba5812721b1030e22e87bf0c56210ca8e81c502d200f4086874d23c61ddc21394f304f6086411380c30195089e14e8ee30b422222076d02101da254c6e2938b1dc503b60da900f040a00f400a80ed258a4362076c03d002a03b414e829b1bb6086409340ed82be00f438080ed1471086613d862b02be5714ba58f75032a478a0a2c2c90289085e5ba92dc840b08148134215a3fe07b2076c10d0c624d9c0f581f308a24a1c97b911501da5d2a102c205001e3fe2102d019201e081481087012b62244c47794a51a1d08168079021040a02f410a80e50e0256c448884c11e7e596c72f4215a3fe1c042fb8aad002a18c486c41b5a01e003c0da41058b2604142c84213a94e133c9a841058a4a04120f3c4ef006600540f38aa4840b3714102900f204213bc0198aa50bee4062102c00f1b76403c810800f1fea1c0410240c5818a090a0f6c01521a9076e4229349084e07b20ddc02711f9003e0079026818b26842ec93f4801f138c80781bb0196137c00781bb1c15003e0dd800f018a403c38090210b4a00fc10b81da8377403c007902109de3cfc2ff8212801f408480780c5001e0864065c0151b79003e06594ab0432019c38084ef021a003ca748911226206ec14b829b1b5236d410a8d6283771c0415d858f17fd003e01f8127021a137c06584bb04321c0427785f50bee2914708800f069a118c52587770aa6164c423884526922b6c46040cb843252ac03384ef021a06eca7489112262032c14d870112a6372c6b2821588ba18c463a8ad705ea0d94a8340cb89be370401f84ef29d22464929812704be1c04184830f021a52ac25d842b1b96359431882c90196372441587912f3506ee26f8214801f52ac23d8783011e137c01f812704be06ec707868309460b240078309281a22ec2e888ce843313bc109935309be00540f3c5f72001032e5ff8ad7043e032c62141bb898a17d402d8adb093e5da42a984510fba076415e8c090846175c5c740c5a01e408406281e71c3e00546de8701137a13bc25c8219198a17fc4a58aad1222189c4848ccf0b2a06ecaf78cd7198606044ab42198e020864110c627155a17fc6ce4219897213bc10b94e9122244c44848d9d2cd6382cc168d70842f17fc5cb41e7a042403c06281e6840f2a942ff8f7c83cf13bc26f81e7040e084e0178aa4840f17dc46d41e789be13bc0138aa50bee17fc7b540c5818a387c80780c520421c0427784df03ce3504adb8d4883cf137c2778027154a17dc87f40c5a01e408410380c505121c0400a81e70a8254741608da925222e92103d021201e031425c8631040e1504a8e82c11b5254ea103c7010c62081c1448213178e08562fb8e0a84275f14669420785121c04102981f143d081627789b4818b031407241e7802a431c00a870109de17dcad8891310c2079cadb8ccc83cf48346fb40e5802a4012062c0c509be18c43808aad0bee3a7c26f84b90e0218c455685f703ce08144de89bf09de350c705907f171a012414e8e8d005e27bc9cd886710be05dc2e885d5247653ac55080e521fa15642b3892124f5039651c9239152a192411686a914b2039406781e1139d081625c863108ba0574a5081ef26ce544c0ca8403275251fc9a441e79c165f6c78a40c5808612e4b7a9267018a1564318946504b23dd40f38777246a1d6c9e4825483cf211c5bf8844818b499c2ac85532dea18c422e81e7018a064ca3296b7022e043c1b141e7a4ce154cb7a806125ca492c0ec867c83cb18ac0b4845d038a4dcca8e41df851228320edd461155907663dd979a838f0564ade8b88838b18ac3df8b5a822f06541c7811680971a0c02541bb8dea1a0c4df93ca836f1654207410b82162ab20d2c29d1b7d008601081a4836b1c040c2419b89821efc03c818988ae112cbb44185af8241220b8d74d1ee505aea7694d882cf0a7437a8683059213fc4b38767229626844db93f52bfe1b5c12295a9009e104499f414585d230820a0c5b102dd04be016812e826f00cc1e3412f895e5aaa090c14f2976454c25640ff80063dea064c5c7129501d603087cf09de17f448880a72b6a2424161866b2276538c25240259d6226ac793400189ca01d4873800101fe01d401292c71c25009603a8ff7004a420c80b803301921bdc2788120804b01d480b800300ea180c0128703204a04ae27895b681ff01d48068003000201d409580ff09d2370a07fd08301260c8407f8703086e0a6400a809b10ce2184929891306160b0c883883528ca431207fd08301fe409480b86f709e200cc09040ff81260c84841903f214601f43ce80fe825701d42748e1300ea000c0128703025603243818b4909e200cc09d96d28257236407395b72145) (ReplayFast.packedGroup 6 0x44c443c9107229659fc0aa93910a6a002cc0b80d8817f0e8401980151f2202fc3dc803902aa14d40bb885f10c62194b5b912d10f24544077c1671e0d02fe00a8f9121ae1ee489993f4809f00cc00a80bf1d223ac49f7804f1d4d02fe05f93ef1f2213cc0198ab50f7222e42fb885f10c6420c0779106817f00cc00a80bf0e3605649c697a910be218c3508f6d01df44c443c83330a6a2e72012c47100021c7c0d286ef002a18c4012814101dd00966d880252a424fbc43388612476244cad8908301ea4412077c1ed1f7603ba0e2c2c108e25072015c1590f424e340e2802a845349bc843829d1bb5009601280be838b00cca0d958d08fa16d2012c0152562032c0f6926f0066009455241a58e46000c3904185a706043400084c124c6519493396f5011251dca3d85530ab21c843bb87350c62102a0a0c05b0982127c2ac89211eea18c42a984a115b604343dd8aab0eee0a1c04440f5af825e32077d7c115520096be081412835000600084e101e9000607780f5004a4fbc00040ef81de08a47ec80ef81de52040d240ef81ea0614001802501de07120c2c185034a520474c4185814603d4001802505d206120d2c0f5000600940009383034a1c0c0e2c01505d2292472c82c92011069607a802500024e0c00182e91cb6061680982c90df2292207ac18501ea418a0c2c18526a6061426f818509c600940d280f5030a1c0ca4080151bf23a4c0e290c8834b404407ac18509c6061426f80f5030a00fc0129481034a4b1400a86fd1b9e411c73381c58c0613ccadb41a5a0a603d60d28025030a00fc96280f50f32061e00a900081eb0614c1981a5004a1bfc3f88ac323be00fc96286ff1586005407a829d1b7903d600a84c52902043407a861d049e061c80041a5804a0614262900b034a07146df40f58fe2164c2a187c30f121f7cad380f4849313cc2778d6e842b005416941c58dfe0944970852d10ce56bc91d8649261d06160c29063030a41048078025030a09bc27387f1038a527c33280250dfa527cbdb9034838b403c012818504de139c0e28fdb2c020a448ff80250f321bf48f797571f21071637e84e70fe240d4332879b049106160c2900f042a09ba0c2c26f09ce00940c2949f201e47fc0e242758cca32a20c2c025201e09bc0c291ff0235071600a87030fe219940e28ac30f3641da0c2d1ff0e060612137cfdf204e09d41378dea84eb09bc807802502364fbc7fb802f154d09be6e2900f004a00cc5538267a6ba0392130c03d258a046a12ac5fd29d109460aa879925c22c9443284d32cdd0926be08471196507eec0283f483b72bfc3af8bda838b1c04bf18ac28317005486b4185830a07b20b3c59b01764c8496785bf01aa0364222835f11ae2204a3941458a5a16c493b9236804b403c00a8fc300490456279939a82074fbc06540f782ba07ba043c86702ce217a040c6832f5900963978024808313cc7264025846613848158041046600946ea84e5010218c400181151c3a384c37d8e0b1ae217dc0a240258466010401284e520820204116905c804b08cc02080810c62130402d8003010e11743de81c5108e210c3b98777268a098494d82e90262057401290b702061bec5244025a042521c42f80250df603dc80c4087846613941198041010218c40018115008208cc0018087216e42b437d90a501ef17dc55640878982016c0868003006603dc27886fb0316420c14c9521171a3a9c879885f10c60b24ae791fb0a6a44c443c914704be002c04380d9007a605a0c5c033091a013e37d84f1171a025cb69886710be17dc9298979226241fc74f914b27ea0a641648051009e062c2eb95ff0db61b6444f863b12ba19c207bd107306243f2040cfd91c06427427286310982000c07b845d0f7a211c42187730eee4d14130813102ba4a6c0198081012d03de001907d075e045400190ef21c21234033829900660274432915110be44c4239808d21ce3a642cf859527964d7c5cf853522964fd434484b70b7e002c2ea89010f3e148c4c040818f56217a020c04101ee0202020c081023608cc04080410f7a18c422e88470eee1dcc0018843268a1394130815d03b64cec00a8df31bea46a46bf41db802a3c1c86390cf0b4260ba020c11b09ca076c020904a83b7076c6fb80418d1e01020edc00311d61a3c02090c703b61bec0fd95b683b7434c58b878720f5020611990f109ca18c408681db04aa11743de884710861dcc3bb8ff31c06414c086825500064d1413081310102043400181f10332512439d85610a8a162c25394068103000c0408e8b049242fa040d48710be44c4040825105222ef212ad07d02e6095481d8de521363be414c9297252909560b9907d03d605dc133825520a5099e99d8dff1412360212ad07d053253c20edc631021a000c12a845d02ba1ef40ed88430ee61ddc9a2826187ea0fdc15c834284ab3fcc0019609075e41f4701905305324304040d48710be44c41288b5104aa26dc04042558a6a3a5a128cb17136e3a62124d48710be44c44d58ee71e0a26dc78742459a66026a11ac05b125508ce0078fde846305744f441c5aa3a531c0e2422db062415a114c0152095089e257929884430bf4a9040c38b2a17dc0e3400f801e030c7fc4167a4a625e4898816684330a74a074217aad6217c9c34207805a111a061c0c3204d))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec48b40a780c21694abf97132ff65c1ca32845f072e0b0c462817326ce05948459083014e20d20b2c9e113be0d4414783a3075227741a289f306722a5c157854b0f9101962718064827305240ba89f280cb019409c8dc509e21bcc013872b1e7d04e609c815989c2386a09cc06502d6185a032c5a91b8a1b04072813909723d342aa861d2602019433e873923ca17ac0d087e9231e50dc92d4139a0421bcc09c4145abf6442209cc4f11369034674a8f8103f902ee7fc80bb027205140ac80d11ef650f475c910710c2244c42f8909022d05662718e1c828b062c09cc0bb2bd60392068c0d12051045e27785f70b2a253a08ac4ef0bee5a7a068c18523fa064c95c805d003e005ca0a946f2bd6034408a811729924b8a08bc027002a433c78390d909de124a08ac0150a02000c7c48e8d10c2244c5c3801528de41d486790d92fea50dcb3686310eee129c08240d1802a57ac280814481773fe409c9029017614040019026817703440c280bb01ca3e4415181410972009c08a870f08ca18c4bcd8791204217dc2ca9154822b3e4415187c7205503460c280bb004e140400180150092045c86a80150a02000c0c884b9220a17dc2ca8115210e54c40ac80d115ce1dac88886ef0f22059a08ac501000600540c8910516f63c940b2817702aa04520c8c14121a9045e0138049032a039425c81970e1e1194318979b204217dc2ca8b7b03223b8c08b8fec832f13cc81085f720561bf4adb4195802a0504802418589c6371208bc1170f66196c330853f0aa656020b2c15d022e04a44258164822f12e48bc81172ed104e67fc80bb09c604e40c28eb083230a940e34185802a35c474880270972050475385f709de0554adb876b17a21bbc3c88eb302cf11941c341418972248430e8555260217c433a943710de44e205dc4e302ce04e40a08185017613847104185817614040018e1a82cf138c72f81671ef600540c280bb1bf5061602484f31c3a009c0dd814f27362f440bb9107063e444a0b3c4e31cbe00540b38f3f017637da0b3c16702d702ec79f41679b3a00a402484f30c0a03ec0a5956910e2129c0b583c102cd05ae024887109e6244448a891b2262216c44e92732a3e01ac0e981770586097c215832d1c2615545ab930082cf387ca678e12828b000c86a41419ef614040018f788273140475880031d5d042e03085590aaa256a077d0912dae42b206ec5952fed02ee30280fb254e10aca4788611226218c42d885f226200bc02484f32dd601acaf982c3262900de05d80370b3604e444192db2616070c3e540a1834a18d408540578f42193ca01805711ea134cb954057a946500a000c0a1004a138400081a500ae064438f40a1804a028407a900e81430004050871f09c20092050c0ef0446009426f80dd01de088c0129481201e03bc0018001034a009402b80150dde18c40508185049e3b6c0a090c9136a43420a0c015053a40049788861122656c480140ef804a015c00081a509be050406e900f002a000c7dd8001004a138c01f86ef01de0154b0482bb01623afc0ee89d90586075484995cc81df00043778025034a403c00181952d62005427181dd042a4354807801500063eec04d88611226219c91d8025007e000437780ef0a1e132c266816a81df403c00a80031f76026c432915110c621e442f912d10ce48ec012800100ae0694b5883a10dde019c0a280ef1da200bc0b340ef802a00c40774195849e005480189b5042906461118140814300fc08684c5211e0684c0a80a0830b057422e803f021a13148f18191032a5d2c050d4f30eee02820b7c1590532026c4338865247645440ac978d08ee1b0a02cc0870431015e012803f258a016402b802501eb138c0654059804a138c6df8057804a00040d28093098a043431884df007e1914b7b805900ae3dd47c181f302e6065c0ca8b67020902fe2d79402804b00947ef404189de0102012c025201e088c07240259ff2009427380bf1b8903b69f78dc2817f02fc012800109ca1c7a05fc02509ce00043778003034a18ac05f902681b3000c86b40bfaf820a740e28169044100e614e816e804b1cbc01280010072519405f8003030902fe38f86df129100e6807811b004a02f40018185201e061c01280bd0006061401c933b000200949c1900f0dde4d444788915289a384a01cc025017a000c0c28025201e4e0c00a86ca804b009401c8ff4809f13ccad885950486244201cc0251b76403c012801500021bbc01c804f1d0e39ec27895b70bee247a027c025201e013c0004099802a57ec84b404f8dde046c27993ef136a3fda01cd00f004a005400086ef007239eca47886127de244cad88e8080730094001900f04c213cc85a8f97154a17dc08d93ef2159009680c80251b8900ae14e80870131009600086ef201e0094001802b017e03b2015c0e527de13cc4da9020804b009480780150056088c748402b80021c7c01281a5201e00f4377802b07424b142798033002a019c0f6829d0132079c552885f10c6219486781550a6a44b443c91512d6203ba015c4f300724fbc01988b92da617dc8419105053200aa01cc033002a08a40f697a9005606c2012d00f004a000c00081a5002a1bbc02780391d2202fe75893ef09e256dc2fb8ea6807318c40868067017e4fbc0198f910f7200e442f88630bee) (q (ReplayFast.packedGroup 6 0x5dc06f8e1d1eb2184c59882410bde3cfc6fe87cd03862072043c0cb09ce024404080c7010e003c09984f3095e1434488913124e6037c10380492a3e0b1c48a885b04da099413489a7297200b4241808f08e6049c32581f71091049e0978e1a819702440409019095e071a043c091010204bc27980c7095e021c27381270e021434488913124e605dc59880ca824f139c0978015024e37e2097c04909e600b4257812f0bc9049e2738b3102ee53144368e1b10c204bc74640878b9a024404089a7297214b4257804909e6031c1788015009e021c3809455040e04cc28682c5058e09b4488913124e6037c067853d024e4d44800412789e612bc2868911226249cc0bb813301f2187428085550b1a40a434581a5234e3102043c9a7297214d487d4081818e140404882f10769003e17885010dde1c0c007404f9a1e013c063850101220bc405e84e7037d013e0408cc7018e14040ca82f1017a1bec00a8081009e13c401981270d060584ac78aa5094e219c4bc808709e2337c66e86090bfe33ac6718765259a4c02093c0c71a22020602780c70a0212bc048968d2aaa0bc448980bd10c235c49228f3e809f031c0ca804f0102334c2d286fb037a13c4019812703da0a74341958f154a38ec433885f12f244c44d0860d27e9049e063850105e2049a040d68d0a020bc405e8d712d1a00b4257850105e202f427881611cc1013e28080c7032a0bc405e86fb03ce02041018cd5199e330c0c5804f19a1080e04080c7032a140417881e7002a02f437d84f10066080c10c8cdf2a7a339c6708ce30bee2a9210cc02b018e556a101c0c702c2522c29a8d448103065406384f10a020bc405e81e70102334c019802b03db031c6a940819986339c670808119b5079e00a850105e202f4257968d03ce3a4c6b5829d2e09079e239850105e202f4257802d2d1a5554489886103ce13c4a9e820303da35b2101d58f0ec64b220f3c1e72b1e4b241398ea083cf35b46b98bab1abd031e0638d0e83bb5cf40e541c7934e4d420dfc02d095e13c437d968d16ba522a063cec309ca031a097c02d095e13cc0979505040e24441798686825f0bdc18083192365031e097868f0a0206fc063412fa03212bc04895551226218496486fb09e204bc016948b054e0a5404684f10ea211cc2d683cc836324240d841c5a2f23e420ddc7db02cd06c62ca8f5f2795062e00a818a832b0244687418baa7a3332048c0911fbd056e0a1969282271bdc86c410785b651b2048c09109ce0652063d01b00064072048c1b109d2409c00a8113012257ac8024091801202440ee9018812306c40898009095e4b1c48e8091018e527c22c9755020e155c790410788e6056a063c0090362044c48e8091258e12bc0639327026207f423d8106818f00240d88113123a02449638009005a12bc06397c12d35031e2399083018e056e5d593c71da5024625792c708e6405c78a80910b425cc480e41139cbe4064280818b000606c400484af0226056c58d8f7882b71404001815b038e06ec7c8415b805a12bc23d815b055a1a5449b848082b7005486a8f910092023c2578473040654f4aa582191e49044e004901903160774004802d0a02000c0d884af038a13cc0168049002a12bc23d85012f823e4423884832d36095c089815b150623b41358263099244c42aa92732a3e2a7c06f840d0a79056e01684af08f6193c8a6969b0d2a079c158815b020f041c84142198c0626ba105d7c121f5079e279802d095e23c447789152f76089a0c5d019036200240c581e683fb17dc2d941ed805a12bc29a9351291623c437989152cda3aa20f3ceb109d213c401684af0a6a522c3798eae83bb12bc58d8f3e831700240d89019031612bc9ee8f3e838f00b425781c48377188c811418b831600b42579027056a06ea0c5c02d095e062c7c881c5855a06ee34a93508317062c279802d095e193c8a681132d5623b447880f90dfa44c448a92732aae05dc2fa81f108ca40c20c5c4f3011e00b425784730de6062cb2f41b1801237140df9018832f5f4c1774195801212bcc2e419182ee47920c5d6ab2916244cb988237243a16aa0bcc2a5080d05ae6b88e1313f236720b4c1690c51059e309926880133fe4004820081a35a1c06841498dde1bdc119412b834a1b743bb961e822f1c7c11987f1014100260048fde8177140437786fd0465019689880648013002468740658302019406e40a782f225c2032d5ad2a0d00267fc84e31ff202ec03280e5014e16a42808009022e12e493385471d7226640bb8149025605962fb8f3c82571bcc0954149a3c2366cad18115a3f2045208bc4b924ce151cb7a866b1d720184b89970728ca26641a782c302ee138408b8eef12e625d44bc8861127e246408a95a30bea2a0409892c91c25045e4cc81772ff6045c2fb8f1f0d92385208bc99902ee5fec05184f102920554964816b10be242408b8412829338544458d88814f13c42d28501014e1a0c37980091d7226640bb81650292059cad191e10416009ca9b416792262444430818a82cb3ae403085a52e265fecb83816708be0e5c19081652105062e0bb85a525924b4459c8ec510565d1a0b2c17302c9059e37995b1123224444bc89090ede151c08a40a7814e26640bb84e102cd05ae489891110c2242496481151c29059e70d8f790c0a) (ReplayFast.packedGroup 6 0x140406396831cbe00dc02080c71b8a006c05d9021001200540c084e7200a406404a8547046900de02080c71b8a002428080cb00370024280968301ea00ec05084e70036045400484e7002a240c01b90c68037028400484e70742006c25380090426240c0c340a18012005448190ce807703d400485012d06003c23897c10076139c05081150bfe039c2ca8a3681cf0024033824720fe0604073411580123dac7a58e3d0bee298c6058ec48143003c23884e707423e44be0800900ae0ccc0c38a5709822eb201dcf912f82003c23880f5001200ec28096831ee63a9c2798015219e016c27390f302e2028455484a7010615e429a8a9081eb002401d84e72b8e408407a9327003604c4253811503fa41fa08ac213203103d6004803b2b8e3fb47c8979100af0a8429a815700ad03ce004800f0a020bc40008f5481d749fc84540e79406302c0d940df801e039c2fb90aa8193003c6f540c7801e3fe200dc2ad003500de1568009050200540638c0b1636129c5208f070c9200da063c0090036129c58d40378a6a00da062c4250bdd02869159426808300249f780e4807f046c007c20101be181402085a50a02000c0628117001e0284049803f024d028600480a1295603d2062c00927de14040208003002a00fc86a40a1807e031428080410006138c6b94095822a56c201fc00901e652ac06284df023a0254050803f1cb902860048501018e00040628e32812b0474380800901e6016c25d8501018e0004064804109c64b4c24f93ab01d65d2c26f8547018a35846b6860527de154c1248d6f012a028496f89430cc21f646b38d5f0f660e3c3c7411d818e031473640f3801203d428080c700023cfc079803f0429045e0638fde81e70054063904a81bf140400480c70197000479f40c9808200242ef80c7818a194400440c58402061400480e50976016c24f93530a8e3cfc043c14f27f24d7203ac3f12bb1010626f8040807f1c0414e803e808303942708075008240b402c80c5010e14040a4408780b201d404380c5a032016403a8041018a031c7bd800900fa13840a7805b09763ad48858271093d031e03a8f3f09c20314004807d00b201d40208eaf029e1814004805b0976031c9d580f9220a01940c08478818f3e4488280310c7a5a72062c4e300ea01040ac4075a6a60022020c041203a010427180591b823cec37980c9202d0106814807500b2010406280c702ca1bccadb40c78de65bb2062c05900ea138c6c791e12b46244470980651ac9025602d84bb260500feb0388611226181428784cb099a00fa043c501022d01d6a55800880b34fbc004403f801200fcb03814f2305013e02c8ce2808744c406240099a1e013c00a80432122013c004807502c2031c906885f2262009c14e80430e023a0c02497a915ce5bac16494c5094e17d485b8177124202548568537149e021c9ad90a51dfa057cbf28d1e812b013c0048161018e483442f913100ea010c74194c502ee5bac16490b7004e0a7438097a90a021554598868b214a0c8c04a407580ea05840278009018e009c14e80430e020bc43478501019642b42778aa7283208cc253811c819701d40308161009e0024063920d10c2244c4339253004e0a74021870128ca5d9406596d70dbe1b8c85294190a220c8c67b85f521721e4443b4075809e00240b0804305e21a3c280871f216e031c013804f0012058414e804300ea5cfa065d4652eca1b8c0b3404381ca137c80c8043018e05840278009241a218448980cb0e0256c40a040438a02013c00481610d1e1c040998043009e00240b08701018e483443089130a05010e26f80c701be010c25380f32032499c2a985591d722484ad28161009e002490688611226009cb7a80cb0e020bc43478501064605bcad891090466420c3188f750dbe04ac4c140f382c2013c00480c7004e0bc434785010e3e3ae41198323154e43ca063c0c71b89037e25380c7009e00240b087010d1e140417896f500c2037c4be871e8197137c06580f3018e013c00481611e7e062c4898861241a3712079c0cb1e7e03cc063804f001205843808e0b053a009ca0c84ef1d7243ca079c0c7009e00240b08701247e244c430943d1b89032e06581ff018e013c00481610e021a3c28080f3018e06540138dc4832b397c80c8f3f09e6031c027800902c21c043958dc482670bc438f82e9026503ce25382f100c22664a3292672dea5dfc12c80f32d8657c416182f1032a287cc029171246a0ddc52c89cf158229dc8dd80fb07720efcae68d9c832b01a44e7837907020dcc53b8ac114b20bfc8dd83b9147254e432989ee8197031c027800902c21a3c0654141828240820c5c04f00120584380850d247e13cc74f40ef929642b2063c4e3018d01d6030804f0012005417881610d1e1404b6b80ef00ea08ca0b5c069138101d6278870100ea09520b0c161204d04ce0998a4882c3138406341339cbe04be1649028824f386c88290fb09de56da06fc2f1068e0aecbe282891749032e178834705765f140ef40c7809e3fe2048c5f724ad021e74696d52159013e0278d0e810300cc0468473029e50ec2ca876b29ce217a027c04f018e024404080870196139c097850105e202f4257816b025e00b425789a70906012427980151c361c04a2a82070266143416382f912322444486913124e6))) (q (ReplayFast.packedGroup 6 0x563c433885f12f244c427f89a100864fd43e68091009d025601590b48007136c001409182ee57e2003c00720f90206003860a80ff001c69d4079800e12da032c0071a79016e0038edc80b3001c6844051800e3f62020c007201500fe0038ff28077001c8074037800e4052012c0071e71006e0039012802b001c860400f800e3462006c0071c050026239808d297606c442f400780fe13c400d80070df6031c019805101220024280800705e2032a003c01b001a0024007800700fa005482593ef20ba13941164007800e397a007c009001e01f401d400f80b2001e00380090a02010402d801b09824eac07c93ef001e0094006800303ca441a007c5010012003c1788001004a00da007c01b004a001c280800d00060024007804100b64fbc26093ab01f200fc0288095028e521c432889b275a441a01fc01b004a001c280800d00060282007c025000e0024007805b098244dc280800d00060194004400f803600540128009000e00f42798501001a000c0079095209a3db479f803305020abc028803f2672432c86e92b30c065492032c0011e89010600680150a020364012c025002a002402081b51f9901067ef804100364da42538051001a001c157800909d200940de9771026e019402d93ef275603e405d4065802a06f400696ff0c7e436438a81208083006c0048025002a003c0289091214a4fbc856802f0a09009679f800d001e14040048025000e0abc140803f002a00f494992c5094e4ce40899505008e4aac488838b064900fe38a942c800f14040068003205202040038473008201e401f80ab204100fe0289018800f010401f800f00f2001c01880992876217c0328ff68133003c0288ff4800f010401f8051010201e40078fb11f6602ac032800710be50ea01fc00d09d200fc239809900a2020403c8e130156382a04cc009001a13a408140958a02003400186050bfe43da03fc50100fe0032048c72b2031020604080790036039400493ef006613cc58c9020810301e401f808109e600c400a800f00123fc49f78b191fed020601f8079002a13cc006800f00123ebc9f78fb30302252c930814f09ca3ec201fc03f001901e679f801b00f20202008c153002101e62808009002a00340018051018e01e486b90fd27de60c48834079801e1404004802500a2031c37b9369094e4bec81580a300f1020600d805101020254004800f0a0200942799369094e083480c98310289020600784f3010200c404a80990122143c57396d312220a448988009021a04c40078501001200943898a6f08b207a40bb950705864b0419240918122037c8514099801e002400a84f327de02648464095801e1404004802509e6028c4bf86eb02ee04c49309505094e01e497d4081802a003c0048fb11f5e4fbc2de40798012003c280802504fa043400684e900061c54318897f0dd6065c960818302e50146272800c807f13a4064403781fe003200dcec3001b00348134011866600cc06b80d308fa0044450400d806e1c04028801b007e2bac43089131296005400485012d06003491e40378036014401f80090a025a0c006800f00ce025402d803727de13049d580f9248a051c43288611136454448986931d4e13bc2ff96ef12960f04ad181d3048e1bbc7598eb1085601e201bc009012a006c028803f0a025a0c006800f00ce00dc25386931f224fbc3ca94531d4e3ac443084ef046a2484489855912960f0437780811d66030c1234037803600fc006810912a200da04ac015007e00242809683001a3a42028c009003600fc02885012d06003471e4051801e002428080a5004900fe00d8051012a002401f93ef0e02003c9228861122603ba04ac0f300a101660078e8280a3003c004850100a201f43484051801e3a0c006c01b001213cc00680c700662a9402885ff04cd014600482f10a02032a006c01b00121404072805b001a01440008f4327de130404a905c80a30034072801b00a2002402d8109094e02949d58f3f01f2016405d40c3889e01e205dc1e52041014600680e500360144020800900b613049d580f9037a003c29b889321590286004805b001e4fbc26090b1012b08149d54051801a03940078f5526fe0022006c0e5001a1404004800100363e447a1945310c24fbc48980bb1296417201dc00f20810036072801b007613cc05280330012005403397c11f220a8ca29886710be228c89889091e7e57a402c902126f606042ff800d00a2541c107821106ba09dc45282eb2a22178c2f085210a9901e611a855315b61ec403c403b80820394004801b09e6003c01d81bd012a3e44018945310c2244c1e090ad0a6e42e44a595a30dde42dc0cd8505214902560de801509e6003c00480671f22514c42f886510c244c444d89132bd242b4838853703024e84b2b814d03a2014425a842d086624141a5403b801e00ec020801b012a3e447aa80310146024c00780092d2e42b485283110b2a42e4a7e815d0dd5025600d800901ca010401d800f09e60254a29886112261304061850f0dfa3d5485690712172028497d40c381ca002400d8041001e130429b800f00124bec8569071149e028610b897f25823bf204ac00f00123e947d98f2f0186085c08684c11f623b3c984808902be4b04094403b8036024c0078b00806f003c0048501181a5a0c722401b8012) (q (ReplayFast.packedGroup 6 0xb2c4c38731109a22440694059800200bc0248a7f01cd013e26c8001014a4da40068c8b21f605dc0aa931a808301ec007804120ca010c052910e80830bc426d804100f604bc83240418dde136403d8001005e43f40aa948f0a6a4d7c43184ab10f2443c86b829d2a7a573479380692745005603d9064801f130c003800f094e000431784bd212242dc00a90a50082523cad0885e802b003c25e9091094e0004017801502763bf404b912b10be18548564015801e136c0178007216e025482084bd212213e431790b5094e00040af8015253241c44308178802b1164027815d29aa005427f84fd2161013e00387110e0d003e00084d9094e4da49af847b000e43f427f800f0592415a020c4ff011e424485290ad08ea0554a4785950131003e01791b315c24fc44364001807603c400084d71a55000623d800700360004052800f26d201fc253862f2cee010469a84d91a8a013c6a68c8b0aaa45b498081a10bd6468c9d4404f8a6a17342ca80a8801f00049b48001094e003c021c7172c99003e00d80588003006c68e801b001e11ec00381bd005e028c032868f2b1e0a74000886710be013c91d925312f2028402197ab017d019600d806509b60162032cd11003703c401d400f801e11ec00380f10035003e23d80071aa90006000800f00c903261ed8e9502d9030e13482952bfa1b1c18340a99ab652cc6a6409b93de0fc456140918b2a05543cc886a80f7001c031c4d70075016e0c481d8808312ac6a94039a9763cfa01bcff51e6a50f4682402d812601ec0618610804b137401d40078006001a00ac09103dd001e7fc8007204d003625590d4800f001c00a80a50206003430c809b0092009429a948f27224d7c08d885f0c925f042539131019600b42aa916d124217c400b801f00c60d64a1b8a4b0b220dd411c402da09603b486c4025800e00540528103001a186404d802d0092009425e855509b245b449085f120ae4ea4a1b958f149644e42c8886710c645dc1ba88a310b64ec401c4025814a136486380e320ad0056006809b000e040c30c8049002a14d4a47935f02aa217c43284a7095644c48a880cb01ca3d749f490d8802b18640798049002a4d8c26c8f6a802b12ac064400d8136001c08180250c3a02a401b801526be1554bb585f1001900de30e80a5005a0124054805100820054ac7953d1662217c09d805b02ee44c489693a4804b173401680490d82009408a803726c603ec92280150a6a4e44253815110c61924be0916d0662216c49793b0806f173402486c10082009408a861326c603ec0a39245002a479425388650376059c0bb9301113600dc0e686dd039620644088ac30b9227ba003c0070206026c30c80cd2f96036425e855522da2484a9e84dd0be216946c3859b027e4ea4a1b8a4b0b1616448bb877706ea387c9d887992a2a0a4a06cc61902364012066c103000e186404d80d9019a03ce25e80e58aaa0392066c0cd27ba046c7ae40cd895613746fb40c989b2431a003c1030136033408e85552ed6001c30e953d0be200349a888f322a214d402d859b027e4a8c2df81770f321a2c01b400daa7a18742aa85a5094e45b402d94372752166c09f858b0b22292c8bb877706ea00dc9d887992f820a4a003c0f30aaa14d40168049094e45b4006802501f6052c4c480370f32181c06493e912620144499843910b621e4478800700d6035c96d82b104be23fcc0b411d8136040c066806726d603cc30e811b002903ce9ee8024819b03cc02040a98956038c4a880a910c223bcad094872b2e215c0668b36823712ac9a895a111d9045625584f9005a03eca97943510b2215c0be88ef226223e42418481226a0d84419864b124d04362cd974281db0a74076410382064082064c6070191040e06f80f5290a406201cc29d005a5f04be28f91262600e2071c02d2b1e218c42d885f11f244c414e8049011e2d54a008361058e0b140718473053a12ac8a4848b26fa53ec424826d2619037e26c803a8137343c081809b2169034e05c818e8137034c081810d022a037c01f84c709b2026c81c908d2f4a045c84b409b837a13643f780530236410414e809b10be44c40658ff52f4a3ffa08dc053037a13643f7811b053a09140c08ff682371d6481f40df81be00fa086c0d3020600fc0868115839e00fa086c0df0e221dc484880530eb242b2081c10d0206034c08a9004822f1c34ac5411581ea04348138147248a217c898805310ca454426c81150196406429a93e92055045602981138eb24082086c0d30d1900163278333079e08fc00240f581ea00ea081c0f11e7d03fe3bb859281eb13746e240f389ce0032069c0d31a1d03b637f825081a700ec06980ed269603c49f78547097e3fdc79a981301df13647fa40ed807603c49f784bf2f963cfc47b902081cf136482b40e5a89e4c02069c03b01a6036406f84bf09ba03c46c788f701d9037e26e8dea81b3137426c8dc081a713746694091812207ca063c14f018d032e30f87db25165d442f740c9887a1e6449840c7a36e026a061c093029e01ea05fc2c90d061bd44d086a52bfe0c2ca2f88e32c5500262fd8008808713fc02140bb869e5c5a055c535049500c623980310d060a8c32780be8143346c0158d44801f003c015807e81334ca442f913111921b3c8d9409181f205dc0139434809f) (ReplayFast.packedGroup 6 0x314aca84d706b203542d2804300ea024403e8d0f01ba00ac04680d72f4212ac86b84d5219d037600080d301760314aca84d706b203542d28091008601d406c8d9d1c264fb46f540d98002169403e808d0212035e01b90ad212206dc85b40078002034c05d80c506b203542d2804300ea146c25384d72b2a136c06b97e301b2042405690b9000e42da06cd7e31c3e36740038e1c81af000426d80d30b4a024402184d7018a01d43f6960f0a36129c05d835901aa01f468784532af2032c06685f904f1032e3d680ca80eb000438895eb00e9010e000809101a6031405d87190c5a010c06b4091800206a426e8e950c325e9c059878d05be0244bec40d58002064c317899080eb000406280bb05be1ba405b80b30cfe06a45f24043800218b438c80d309b6031405d92b905be00741ac844f00860cac03a80d481230004316871901a600bc0d48e9529a236e4bd380910166048c1ef801700862dba06bc359089e1ddc9a440d5865a0caca6482be81a7000402e81a3015d03468368000819b384c7b990ad2cca433a065ce1f1efa43fcb5a90b8818b000416d81a7016502fe01784dd04ba05b423889eb017e1eb204fc20b013d02fe000861f005e087423884dd04ba05b40d689e9017e01f405d807b06b2113c4f081c91f222704a5b8373041102fe12d8f9116860a540b1405780020b7c02b40bd800202ec16f92b90e2202dc1968017003e468450a40b780020b7c38886e6815b3d540848f788153539400040a7853a13aa029c0af016241b417080528147064c07b40a189f6233204cc3510c72292a04ac70d20ea562ca3784a7267a2d440989366812306a424897a6805f000448e803b2d9e18840cf80c5005d023e239886311e2217c013808d09ee5de497e402f805e067cc23867a807f50dc92a402f80c600bca18801d033e00fc31084dd01a200a4bfa403f8006505405e803e805f505427284d9017a00ba043c7550f8502062d885d306922514040404b853a02342fd96071376012a03fce9503525e9c21080b3308e0b9a03dc1af2e2901e6b0391532cd1019614e86f50d060234013806480e712ac9af40658d3a483202cc1e317d2201460740578e220cb2029d3e5015a256c45b811f04a6008a01ac03504d203eca028010809f13ec2ca87990f9e177449e9203243a453c50540498e7a5622021c77708c1010649c96f28027004c26881188003000472f403194420bfc51d4029821e07c40f5845502e500460148010805f137c01f402b9bd612ac6fb401181f60352007c4ab1ea9001e2d287f10de2181c13a40058b364f4c3204001807613746e2803b09b2003c01d807b0056004400084d71a5d000600080070076001425e916d008e18640a3802f09fe06449cd40078022003c000802b005e00c40318d271a5250ec003885e8063003c01d8005097a01ec000802b0081004600a800f0076001425e807b000200ac922885f0022010c0188d472cb6353a021d5631a8900c6000924524be11cc007802b044a342c000924510c623c40078005091a00c2008c07b0002491442f912d2262003c01d8005097a00ac2aa861922da011c9d3801109fe537a008c6190aaa322c67981ab002217aa020c02f1a8e12546a7400f80f600ec002800f0aaa186464584d90bd6109c008c4bd26021554008918f2b0a2fbcab04031805e14d40189390805700ec26c90190002001401d84bf2696151c0434011a7ae127a007c00f00010016002800180023cfa007c0490225001e484913109fe003a002c03b09ae3fe401d84d9002a0044015924510be44c4a00817f226a13e402987592bd200bc9ce966510c623c443c886711ba228c91d925f08f6001c0478f91008243f487d82cb000a55f2020cf910a6a5144813402ba03200ac9b484a70a6a4e4432480411e1100ae0158fde802300ac825801520024e4400897c1200d004623d800721ae00549b484a7200214d49c88649008249144318879014e00ac478885b10be44c492f8147000200bc04984ff0086012407d91b3263601ac06a82cb02ee004405b83a102ea04a476d404388e634d411280318062192c32685970b3201ca020d13705024ec40448331121500ae015847b000e04ba018c079090100ae015924510be44c489a847b000e435a015d24510be44c44db802f002a00ac803401589b600ea002c68305465144327914d0a6a14c429c86a30d4e4e6400286f10efe07d43d3401188fa0aa406b4005854a051cc0580570022001429880fd0f2e168a007c5fb0b2a060406e86d12815000601d8001008201ec8144001806201ec0009107001e005402196770002136403d802f21fa444c048910e802b0054000d7cb1fbe000427f948f10be44c48d982c310ca4544431885b10ce48ec0aa931b02ee00c4317800f009200bcb3b851b0dde013c3418e7700b211640f880f900d6097c1928291194640aa02cc0eb2105013e007862f008659dc000948f10ca45440aa8031220a44ac81789590bf23b9411890868083013c000403189ae3fe4317800f0062010428d4031800200c4027d7cb2b924bca018c00f0062010c7ef403189fe013c01897cb09fe013c0008049291e217c898914b1fc100c627f84730b9a000402481bd005e023c341805902aa523c29a93912f5a4c6c42f88630062192c3269131119246cc2cc8597059a)))) (q (q (ReplayFast.packedGroup 6 0x13746e2901900a640a400d80af053a18bc04785352cfa03b425397a10266146a047c0af053a14d404a4053803602bc90688672476217c14e862f0066023401784730d061bd4a9b97612eee328c0479083221211740518f1d219e166c0298964827b5a8487e40a58046029209dc03b09ba3714813829d015d04e602a812b022200f4033808a810b01540958111007a047c1268084826f0dc410f96368267039436f811c825f034c06b83588257015403e4067810a1a7c041404580ce0112052c0670149020e0418d0e810b021468740898112343a088c4c71a1d03760888d0e8037006c687403d807a343a02ac0551a1d002627d800880b7037402d40c9819205d203cc14f00f104a65038050824f207c582408380aa020a042c0550109049620d812386ee02ea05ad53f2c5a025a028c0b509ae0142029c1770121001631688408003000400280528147028c000407f800a01fc0004121861a000208fc005116e000208ec66d0001025604a800081930324000411b83ba000208ccb6100010456002885282270014542410d8d8a0002085c00507650426a4c8000820f00148334103800a5f7207ed7f5000103debfc800081d303a400040f3aefe0002078d4d1000103be933800081d744ec00040e7a58e0002072d4650001038e002960a81bb569400040d9a8de000206bd0750001035678c8000819736e400040c5800a1c7202fc05f0001017602e8000818300147f040bd85c6000205dc00508dd02de0028468816b001482040b3800a415a058c005057902be0028fde80a3001402840ad800a0a1a052c0050519015602a8000812f02cc000408b815e000203ec0b1000101860d4800080af064c000404f83320002021c19d000100fe0308000806f27145398069142500b614896c1000a3782011c00100be2cf2007c00515f2419a003c2bb000b000407a80050076031426d862f09ae02ec0078013014a001c045933d02d2264480d8177006e14d40118fbd2616056c2fc84a72cee1eb2011c00501ea004c052803b09b60372003c03b09b603d40039531001d001e0008005017603147dc800100761c640028459001e0a4405d84d709b60314003933d02d209fc8bc83370eba4ad450896db07e5004e01d84d71ff1003e01d800509ae03d4049800700460294007813d000200b4007c001006e001407a8023014a00ec01f80bb09ae18bc062807d1a1e009c003809d10be42dc77e84fb0d064cf4007912d002652f201bc00119fa0012016c131000a00ec05d862f018a2a02011d5950075003e0bb8990800b00ec26b84d9000a136c07a80ad000e001406a8f37000201f4687800f000b136c002800701aa00b426d8005000e035438c8c730182129c81380f501260364011402d81ea024c003825d005a217c431886510b623c48a88057009e01ec0218037219d01ee88285fb21f5015e85690b5217249fc852404f81ea013c8828043219d013e00080f5121223e403e8d0f004e001c01b8043095613d4a46823d25fa43ec7929111240256442a485332ede0aac3e7893a806f4354863927f21b100b600080f50126001c12e807d290e00da002c4d70076000400280f509b61864a7281ad00f602ec28d8359094e00b4848810921a900b600086190a36129c02b84d909b601f468780f5004e001c027802d012e217c85b84a701ea024c0468007216a3bf45788022809f03d40218f79000203d400380430a76015c2e6807d1a1e009c04b969310be218c29688f910b62cdc07c910f016e5bc43bb95ec800b000402b80f50076136ca728719009e001402180b5221e173426c80b7800201f468780f50956010c01380070a76025cb49920110be218c432875111f2216c8a895e12de243ec59b91110c6e147c9a182ab227d02d607a804309b63de2002c00100ae00ec26d94e5009e3d5407a84db216a11d438c808d000e42dc85c8efd0d0613dc00280ee809f424438c90d501ea024c003804f1e0e3d7405a84d910ca431c8a8810c816b557407a40578076000416f800301ea024c03e861909ae5394388928b00f602ec28d84d901ae02f405a84a72d7e17ac05b82bf0cfe114c39a805723160dfc03a80ca81bb001c79240c5820e000201fc4d700024ae402e87112fea51bcaf584d9005e02ec05b80c50cfe1cf439c80490ac21fac319803e817b000495c805d05be001c06a80bb018201ec05a94c90179035e00082df016603042f480c481ab00040858b60818b000416f86e88183000400382df257202cc02e88e881430d449dd40919332000203acadf018201d4408880918fd01d60608c81102e32ea020c0270081010e000807d0caa343a003c03b000e5f2a011ce0b02124292003c4dd0002169402184db01ae19b4af580bb0cfa1cd439c87c328ca458425e95e309ae001c5b0856d13320184317959500ea5dc401140758b4a5f8c09c40238002034c05d80c506b201f4687845322f20114011811f024a07ec02cc9e302d6275a027c00100fa343c86c90b90caa387a003c001000e1bbc2d28091018a010c03a87ed09ae565406984db01760d6406a80d70cda2d8425e94650cd651ec2a382c3062a0c6c39a87390f865f9c02c8e1f1b3a384c70e8deb0f3218040278c8c80b302347fc847301ba016488491130b2a028202cc79900b10376a9882a30389035e00080d30176) (q (ReplayFast.packedGroup 6 0xc26b842b005e015c05181f10e26009a017c0df1e7e00ec31984db0062024c00184d7085647c4964885f225a009c0f881771dfe037c79f803b000600c4215863309ae024c8f8802703e205dc0178051053a42b494a8efc804f037c01d84d71e7e000c01884db2592218c42d885f004e023401780f9008a0754048808b008e01b42539795216a42b485290910e1a1654abe90b6808b00ec79f8633008a014c4eb404581be00c479f803b000601444dc802709b6023426b802f0856097c17f88b1013a1c3485a885f216e42b4bbb90a4806300940184043800242e201bc0df0122013c01f80f301ca18cc26d84d7097a0474b07811704b201241b1403180763cfc06f8003018900a60008f7c8047044401d402181be43f200ec0df1ed5006606f9018802f037c7fa40018076000426d813a8003037c00e8019006201dc01280170076135c3f88001004202d48cf84db017a001c3f581390e761ccc39c818d0046038428a81330a2e559a011c4db004a135c0718113017602541f08379004612f428997b28047016408486631075008606f8001003200c401280170fe2036c071977115b9007e08880888003007400c803100ee005c01d87f1003e00a402180210246042c2c285810aee0fb400080f300aa029401b805d0ff20132000c0df007600940b680d307da135c1ac805f0046022401b8001015e10f4022822f00ba1fe455c8a99151611f479a405d94ba274c0678a9a8043037c02180290fe200ec00b801f003a00640188077004a02d426d80d7017a001c097835902da0174010807d011608ac10d88aa8087037c014801d004a005c3f8825d008602d405e812e808700ec00b80290fe2007c00c81230b0a160402181390112008c056404381be00c403b8025002e0974069813100521fc400f80190086008c09b80d106b20fd420e8096808702bc3f88017003e006409185810b0a009401b843d1b3a037ca8b402981be005c01297710fe2005c00f80190052048c2c0837f0702022405787f1003e010a014c3750eea0e041bf834d0fe200ec00b801f003a00640188077004a135c05a87eb09b61ce4003866302724ec4057807d0dc200a4289804383f200da014c0df015e009401d84d70fe2050c28d809b087a129c0818bb11b8900863f883f5233e042a00fc37b0175007606f80190062009400b803b0fe2186406480cb04ba007c4f480bb06f606e200cc0df006201dc012801700760fa41f880190c32032c12e89e113d2201440b89f513e2136c093401980ee00c41ee83f107d2009400b87f1024a0064ab680df2ee1006606f87f10076049426d801909ae076c28b8515038202940438739003a03a41c085b6803b01642c58109003a008403e947b0239006601d80550256044404580f300ce0064084812d0202110c0528088803f00ec30c817a802f00c401d801f01be005c01d80030c5e00bc01884d70fe2009405191f1005204941f8804313ea20144f4404381be00ec31781f303de010c4ce943700be01f416185870a361bbc087800300a2006c5a380ed01cd00a606f8017007618bc0518025005e1fc40378b3300ea02d405885150266043c01482d70b2101be06f803b09ae000c00b862f014600c401291f1005e1fc409180b50162136c06c837f0eea0dd408180070fd61ce433193b100fa1b8404d401781be00ec001802f0062135c3f8801700ee11541e9802500de47c405880fd010502c6017814080ef00c401d801f89b61374058401781be00ec00184d7214a037c01d802f0006135c00b85f92159005e06f803b0c5e00bc0eb808b003e07843f8810d00620f9c05b837b0122005c0828351027e135c0a2858d031a45cc03b41458fe200ec2b0873b22e6145416841438fe229d40918a7b016a1b844068a76828303f405a413f81be136c33240bd884e02f404b4125ac3a232c04b4123824629f453d87f714e9048e0918acb10222aca091c7f9100a2ac2085c9f513c21fe44f9410981be04c458a40e781be00ec001802f09ae37a407e87cf1bdd0296011837f014a04e405640318076042451f8031145a200c3fc88050ffe28e451e8a35147625dc2c2851901cd00c60848a3f006200ec3f880bb012a0de41bd80e714761fec3fe8a390a3228d2084c03100761fc40848a390a2a042c516812501760de4073410b81be00ec0848a390a2e28d426d88171022042a084c0df0076136c0848a2d102a203c085ca3b024e28f2084c03100761fc4085812501760de451d80e71026144c51a40e7938628345178069011100c606f803b09ae1fc4017800300a2039c51f919f016a036407e84db288228f411d845507e628b41b88375101600c2073c7cd01ce18bc01d406f80ae01bc08440c981be00bc064409b94ee026c4088aac81db009c8ac40e7946a28fc3fe88050fee28ec5168677147902860128e1a8107135c4fa90b9215a1f3c85b403d888602840418089007a51da062c4d71bd502ee08680ba812b0434091408f89b2000a029c0a506fa3dba001d0190c5e135c001803f01ca12f408e81192c1e156407984db04b20d8c0998049a86e0036a3d80c5009203fa001c00d0006014c813400d811e039c6e284db0036014c006935e811f014c04784db221d023e00d80af00a600bc26d8f25220a435400684fb09ba37140a191492f5a480495f969280a7) (ReplayFast.packedGroup 5 0x442202cc11d0075015e08b803a800b001408d405381be0452028c06301be027a027c06304390136ac5803a809702a401d404980021e9a023c0052e49011600281d08087037c879404180c642b201fc005039500e600281d2806b037c059403380c6010a017c005061500b6002830680570014187402781be431a00fc0df1c15005e25e803a801718b401d4009807602840048017011e59947bc4009a1aa000401d80df000a005c04780a10012444487d8f790e1a12f4054862d220a01ec02092a7001614b407c80fe801300ec06f80050142005c0478473011a007c887800909f6030487d8f79007216540a7804110ce217c46492010a6614bc92980c32f05007e01d80a92209002601d80df000a04642a380a90142005c04784fb018243ec7bc807b00724a9c004886710be01a49298909024219ca00bc06321690016002803a80230004815400b81aa5da2003c1190aa618b4386805a800b002c31680df004e002c0028025015e001c0de84db00225dc487d8e0b290e599443390c712f2047425e80e5015219ac08b82c3027a43ca008c0df004e002c0028025000e135c0de9771002203ec9f184a70056045c0778091015238742a3817700e2384a008c025004e06f40058005000e135c01c885f10c62194896887922a20044b4280cd2cca02ac78380f700fd0046005803f023a12f40728259022e047a003c0af09ae136c00b8deb216a03ec14e8007212202440548177215a17ec063400781be02bc26b8deb0c5a136c85a829d002e06f409a9421094e045c85b804b00ca42b451a80c913d1001601284db000204e40088055011603cc095800b004e06f4215862d0222146c08b803d001a00142b9857f111a20bc412802d000e28d45198a3f1462020451e4005825604440058027037a0154079808b002218b428d803d01a604e408b800d01ba0d8c08e947709ae11c47c880052ace1cdc09d800706864cba002c0df0272002c0958111004e06f402a808b002218b428d8117001a0374a3b84d708e23e44bb8842b031a3e84a248209000a05d41f8813b265d003606f81110a3604ac26b801f28ee0dfc0068593023a0262008c00b01be000402a80f109b6135c08880bf022e0212005c00b004a003e0008e1e8017136c000802f004e041c0228019029e024c21784350876003c0238001020e52ec431887910b6053c019853523f603ec01a801102a2002c05c875300d60cd413288be808f037c0009109037a0154078816d13b204e40034045805e009cb4280318002037c87f402f89ae009c0de8128804f3cfc01d802701be000400184d72171009e79f801b01be3cfc01d86330062))) (q (ReplayFast.packedGroup 4 0x4ea00ec00300b9005e001801a801f05dc0044005800a03ca004c0050115001e001812a800b0154001c013000603d480280730039000e0578005000e00a40018032800f00dc79f40058012001444b8861241a03d2002c00500121a3c09d400581ea003c003801d001248340a78867009648ec929802b005e001403482c301d605dc02285fb0082441ca7d85b129c1003e003801d001203d4906814f10ce012c929802f058603ac0bb80450bf6018c02d4007803a052c3778007003e00ca003c01d0012009437a8021000e47ec70e400780421bbc012804b000e007c02d4007803a00242fd8039008a05dc07582c3004e1e84003920d26fa219c034802c800f005c00780071bbd009e00e80791b890086377801d001200940258699003e003c03c805a803f005c026401d801200ec1ff8035003e483414e80270062219c42f886524be005c02c804b247625e444d866b0086017c326864b00ae000c00e808d08e61a3c02980212ec21a0c27d859f121e1b542ce85d90b9e011c0244063802e015a02fc0350012007c018803b004e005c05380570041007e012801e807700941ff8003003a599400f402da4a600b2004c0150011001e003803a801b003401d4037806e00ea001c0df000600ea02ec13900750006000803b00c6037c05f405b8002) (q (ReplayFast.packedGroup 2 0x2003c013003e001c00c400b802a00740284009802e005400e804e800f47ec07a4005a97603d2001c14f01e90006007803f01f2007400180150002001c002800c800f001c02b8010800f000c011400580160042000c00100c20022000c0050006001c00480150022008c00d804d00ba000401e401f802a) (ReplayFast.packedGroup 0 0x98007001600240028003236a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40182 : (runProg 6 (evenMask 217) (s40182,get4 s40182 0) p40182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have good : Claims4 f s40182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3272,(R (R Z7599 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z885,(R (R Z4777 u8 8) u72 72),Z885,Z885⟩,⟨(R u27 Z1558 27),Z5491,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2445,Z7011,Z2445,Z2445⟩⟩,⟨⟨(R Z188 u72 72),Z3434,Z7720,(R Z188 u72 72)⟩,⟨Z1027,(R (R Z4861 u8 8) u72 72),Z1027,Z1027⟩,⟨(R Z1734 u38 38),Z5748,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7132,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z582,Z3652,Z7840,Z582⟩,⟨Z1214,Z5088,Z1214,Z1214⟩,⟨Z2011,(R (R Z6802 u52 52) u116 116),Z2011,Z2011⟩,⟨Z2875,Z7360,Z2875,Z2875⟩⟩,⟨⟨Z733,Z3833,Z733,Z733⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2266 108),Z6924,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3112 57),Z7487,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3293,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R u65 Z31 65)⟩,⟨Z921,(R (R Z4796 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1592 91),Z5568,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2470,Z7034,Z2470,Z2470⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3491,Z7747,(R (R Z294 u69 69) u72 72)⟩,⟨Z1113,(R (R Z4879 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R Z1814 u97 97) u103 103),Z5816,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2774 u38 38),Z7160,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z647,Z3716,Z647,Z647⟩,⟨Z1242,Z5111,Z1242,Z1242⟩,⟨(R u57 Z2076 57),Z6829,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2910 u116 116),Z7390,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z760,Z3875,Z760,Z760⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨(R u37 Z2291 37),Z6944,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7509,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3313,(R (R Z7648 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u27 Z938 27),(R (R Z4814 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1630,Z5628,Z1630,Z1630⟩,⟨Z2511,Z7080,Z2511,Z2511⟩⟩,⟨⟨(R u65 Z447 65),Z3564,(R (R Z7772 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1147,(R (R Z4898 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u108 Z1853 108),Z5872,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2806,Z7298,Z2806,Z2806⟩⟩,⟨⟨Z679,Z3756,Z679,Z679⟩,⟨(R (R Z1356 u74 74) u89 89),Z5141,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2154 108),Z6869,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨Z783,(R (R Z4733 u8 8) u72 72),Z783,Z783⟩,⟨Z1516,Z5387,Z1516,Z1516⟩,⟨(R Z2355 u38 38),(R (R Z6965 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3202,Z7552,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,Z7680,(R u65 Z127 65)⟩,⟨Z990,(R (R Z4839 u8 8) u72 72),Z990,Z990⟩,⟨Z1650,Z5699,Z1650,Z1650⟩,⟨Z2587,(R (R Z7104 u21 21) u85 85),Z2587,Z2587⟩⟩,⟨⟨(R u27 Z522 27),Z3613,(R (R Z7804 u52 52) u116 116),(R u27 Z522 27)⟩,⟨Z1193,Z5065,Z1193,Z1193⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6742,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2841,(R (R Z7327 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z705,Z3792,Z705,Z705⟩,⟨(R u27 Z1398 27),Z5170,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2222 u123 123),Z6886,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2979 121),Z7462,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z815,(R (R Z4757 u8 8) u72 72),Z815,Z815⟩,⟨Z1537,Z5454,Z1537,Z1537⟩,⟨Z2406,Z6989,Z2406,Z2406⟩,⟨Z3251,(R (R Z7575 u21 21) u85 85),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3276,(R (R Z7603 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z898,(R (R Z4782 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1565 27),Z5505,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z7022,Z2455,Z2455⟩⟩,⟨⟨(R Z192 u72 72),Z3446,(R (R Z7728 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R Z1038 u116 116),(R (R Z4865 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u102 Z1755 102),Z5752,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u37 Z2712 37),Z7136,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u108 Z600 108),Z3663,(R (R Z7845 u52 52) u116 116),(R u108 Z600 108)⟩,⟨(R Z1224 u8 8),Z5092,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2032 u38 38),(R (R Z6810 u21 21) u85 85),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2887,Z7368,Z2887,Z2887⟩⟩,⟨⟨Z742,Z3854,Z742,Z742⟩,⟨(R (R Z1469 u21 21) u25 25),Z5205,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2270 108),Z6929,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),(R (R Z7492 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3297,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R u10 (R u1 Z37 1) 10)⟩,⟨Z925,(R (R Z4800 u8 8) u72 72),Z925,Z925⟩,⟨Z1603,Z5588,Z1603,Z1603⟩,⟨(R u108 Z2474 108),Z7057,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3510,Z7757,(R Z323 u8 8)⟩,⟨Z1121,(R (R Z4883 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1819,Z5848,Z1819,Z1819⟩,⟨(R Z2779 u38 38),Z7164,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3722,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1250 u72 72),Z5115,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2106 121),Z6843,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2917 57),(R (R Z7394 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z765,Z3880,Z765,Z765⟩,⟨Z1504,Z5333,Z1504,Z1504⟩,⟨Z2332,Z6948,Z2332,Z2332⟩,⟨Z3182,Z7516,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,Z7655,(R u1 Z89 1)⟩,⟨(R u27 Z954 27),(R (R Z4822 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5656,Z1635,Z1635⟩,⟨Z2541,Z7085,Z2541,Z2541⟩⟩,⟨⟨(R u10 Z463 10),Z3574,Z7784,(R u10 Z463 10)⟩,⟨Z1158,(R (R Z4902 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1867 u116 116),Z6719,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2811,Z7305,Z2811,Z2811⟩⟩,⟨⟨(R u10 Z683 10),Z3762,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1372 27),Z5148,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2181,Z6873,Z2181,Z2181⟩,⟨(R u57 Z2950 57),Z7439,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z796,(R (R Z4744 u8 8) u72 72),Z796,Z796⟩,⟨Z1520,Z5401,Z1520,Z1520⟩,⟨(R u102 Z2375 102),(R (R Z6969 u21 21) u85 85),(R u102 Z2375 102),(R u102 Z2375 102)⟩,⟨Z3209,(R (R Z7557 u52 52) u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,Z3380,Z7685,Z161⟩,⟨Z1001,(R (R Z4844 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1654,Z5704,Z1654,Z1654⟩,⟨(R Z2593 u116 116),Z7112,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3619,Z7810,(R u91 Z546 91)⟩,⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6746,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R (R Z2856 u103 103) u117 117),Z7337,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z713,Z3811,Z713,Z713⟩,⟨(R u27 Z1402 27),Z5175,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2254 108),Z6891,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2998,Z7474,Z2998,Z2998⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4761 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨Z2427,Z6996,Z2427,Z2427⟩,⟨(R Z3259 u123 123),(R (R Z7579 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3280,(R (R Z7609 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z908,(R (R Z4787 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1572 27),Z5510,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2461 u44 44),Z7026,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3465,(R (R Z7737 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,(R (R Z4870 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1787,Z5803,Z1787,Z1787⟩,⟨Z2754,(R (R Z7141 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨(R u108 Z611 108),Z3689,(R (R Z7850 u52 52) u116 116),(R u108 Z611 108)⟩,⟨Z1228,Z5097,Z1228,Z1228⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6815 u21 21) u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2895,Z7376,Z2895,Z2895⟩⟩,⟨⟨Z751,Z3861,Z751,Z751⟩,⟨Z1477,Z5233,Z1477,Z1477⟩,⟨(R u108 Z2274 108),Z6934,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3158,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3303,(R (R Z7632 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z929,(R (R Z4804 u8 8) u72 72),Z929,Z929⟩,⟨Z1615,Z5596,Z1615,Z1615⟩,⟨(R u108 Z2480 108),Z7067,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3536,Z7761,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1135,(R (R Z4887 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z1839 u44 44) u52 52),Z5852,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u102 Z2793 102),(R (R Z7168 u52 52) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z671,Z3743,Z671,Z671⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨(R u10 Z2126 10),Z6850,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7407 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z771,Z3884,Z771,Z771⟩,⟨Z1508,Z5360,Z1508,Z1508⟩,⟨Z2341,Z6956,Z2341,Z2341⟩,⟨Z3187,Z7525,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,Z7662,(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z5662,Z1642,Z1642⟩,⟨(R Z2563 u52 52),Z7093,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u10 Z478 10),Z3579,Z7788,(R u10 Z478 10)⟩,⟨(R Z1170 u21 21),Z4979,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1882 37),Z6726,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2821,Z7311,Z2821,Z2821⟩⟩,⟨⟨Z687,Z3776,Z687,Z687⟩,⟨(R u91 Z1381 91),Z5158,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2197 108),Z6877,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2954 57),Z7447,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4749 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1527,Z5417,Z1527,Z1527⟩,⟨Z2386,Z6976,Z2386,Z2386⟩,⟨(R Z3233 u59 59),(R (R Z7563 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3386,(R (R Z7693 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R Z1011 u52 52),(R (R Z4848 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1658,Z5710,Z1658,Z1658⟩,⟨(R (R Z2618 u52 52) u59 59),Z7116,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z555 91),Z3635,(R (R Z7814 u52 52) u116 116),(R u91 Z555 91)⟩,⟨Z1201,Z5076,Z1201,Z1201⟩,⟨(R u37 Z1961 37),Z6776,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,Z7343,Z2861,Z2861⟩⟩,⟨⟨Z721,Z3818,Z721,Z721⟩,⟨(R u91 Z1422 91),Z5180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2258 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z7478,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4765 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1546,Z5471,Z1546,Z1546⟩,⟨(R Z2433 u103 103),Z7000,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3264,(R (R Z7588 u21 21) u85 85),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R u65 Z21 65)⟩,⟨Z913,(R (R Z4792 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1585 91),Z5535,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2466 108),Z7030,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3471,Z7742,(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,(R (R Z4874 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1801,Z5812,Z1801,Z1801⟩,⟨Z2764,(R (R Z7148 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z640,Z3694,Z640,Z640⟩,⟨Z1234,Z5101,Z1234,Z1234⟩,⟨Z2054,Z6821,Z2054,Z2054⟩,⟨Z2905,Z7386,Z2905,Z2905⟩⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,⟨(R (R Z1495 u85 85) u89 89),Z5283,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u37 Z2284 37),Z6940,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3172,Z7502,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3309,Z7643,(R u1 Z45 1)⟩,⟨Z933,(R (R Z4809 u8 8) u72 72),Z933,Z933⟩,⟨Z1622,Z5604,Z1622,Z1622⟩,⟨(R u57 Z2493 57),Z7076,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3545,(R (R Z7765 u52 52) u116 116),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1139,(R (R Z4892 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u108 Z1846 108),Z5868,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2797,Z7172,Z2797,Z2797⟩⟩,⟨⟨Z675,Z3749,Z675,Z675⟩,⟨Z1348,Z5135,Z1348,Z1348⟩,⟨(R u10 Z2137 10),(R (R Z6859 u52 52) u116 116),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2939 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z775,(R (R Z3979 u8 8) u72 72),Z775,Z775⟩,⟨Z1512,Z5372,Z1512,Z1512⟩,⟨(R Z2350 u38 38),(R (R Z6960 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3196,(R (R Z7535 u52 52) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,Z7675,(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R (R Z4834 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z5677,Z1646,Z1646⟩,⟨Z2574,(R (R Z7098 u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨(R u10 Z484 10),Z3594,(R (R Z7793 u52 52) u116 116),(R u10 Z484 10)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6730,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2830,(R (R Z7322 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z691,Z3786,Z691,Z691⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5163,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2205 108),Z6881,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),Z7452,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z807,(R (R Z4753 u8 8) u72 72),Z807,Z807⟩,⟨Z1532,Z5441,Z1532,Z1532⟩,⟨Z2398,Z6982,Z2398,Z2398⟩,⟨Z3239,(R (R Z7570 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z181,Z3415,(R (R Z7701 u52 52) u116 116),Z181⟩,⟨Z1016,(R (R Z4856 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5736,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2639,(R (R Z7124 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z565,Z3642,Z7836,Z565⟩,⟨Z1206,Z5084,Z1206,Z1206⟩,⟨(R u37 Z1971 37),Z6787,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2868,Z7354,Z2868,Z2868⟩⟩,⟨⟨Z726,Z3824,Z726,Z726⟩,⟨(R u91 Z1426 91),Z5185,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2262 108),Z6917,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7483 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4769 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z5479,Z1551,Z1551⟩,⟨Z2438,Z7006,Z2438,Z2438⟩,⟨Z3268,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3273,(R (R Z7600 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z887,(R (R Z4778 u8 8) u72 72),Z887,Z887⟩,⟨(R u27 Z1559 27),Z5492,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,(R (R Z7012 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨(R Z189 u72 72),Z3436,(R (R Z7723 u52 52) u116 116),(R Z189 u72 72)⟩,⟨Z1029,(R (R Z4862 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1735 u38 38),Z5749,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7133 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z590 u44 44),Z3656,Z7842,(R Z590 u44 44)⟩,⟨Z1216,Z5089,Z1216,Z1216⟩,⟨Z2016,(R (R Z6806 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2879,Z7361,Z2879,Z2879⟩⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨(R u108 Z2267 108),Z6926,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3117 57),(R (R Z7489 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3294,(R (R Z7624 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z922,(R (R Z4797 u8 8) u72 72),Z922,Z922⟩,⟨(R u91 Z1596 91),Z5584,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,Z7035,Z2471,Z2471⟩⟩,⟨⟨Z300,Z3495,Z7754,Z300⟩,⟨Z1114,(R (R Z4880 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1815 u97 97),Z5839,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2776 u38 38),Z7161,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z650,Z3718,Z650,Z650⟩,⟨Z1245,Z5112,Z1245,Z1245⟩,⟨Z2086,(R (R Z6835 u52 52) u116 116),Z2086,Z2086⟩,⟨(R Z2911 u116 116),Z7391,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z761,Z3876,Z761,Z761⟩,⟨Z1501,Z5318,Z1501,Z1501⟩,⟨Z2299,Z6945,Z2299,Z2299⟩,⟨Z3179,Z7510,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3314,Z7649,(R u65 Z71 65)⟩,⟨(R u27 Z941 27),(R (R Z4815 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,Z5634,Z1631,Z1631⟩,⟨(R u121 Z2516 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3568,Z7774,(R u65 Z450 65)⟩,⟨Z1148,(R (R Z4899 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1855 108),Z6713,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2807,Z7301,Z2807,Z2807⟩⟩,⟨⟨Z680,Z3757,Z680,Z680⟩,⟨(R (R Z1357 u74 74) u89 89),Z5145,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2157 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R (R Z7430 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z784,(R (R Z4736 u8 8) u72 72),Z784,Z784⟩,⟨Z1517,Z5388,Z1517,Z1517⟩,⟨Z2367,(R (R Z6966 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3205,(R (R Z7553 u52 52) u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,(R (R Z7682 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z992,(R (R Z4840 u8 8) u72 72),Z992,Z992⟩,⟨Z1651,Z5700,Z1651,Z1651⟩,⟨(R Z2588 u116 116),(R (R Z7106 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3614,Z7806,(R u27 Z531 27)⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6743,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨Z2850,(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z706,Z3805,Z706,Z706⟩,⟨(R u27 Z1399 27),Z5171,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z6887,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2980 121),Z7463,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z816,(R (R Z4758 u8 8) u72 72),Z816,Z816⟩,⟨Z1538,Z5457,Z1538,Z1538⟩,⟨Z2407,Z6992,Z2407,Z2407⟩,⟨Z3252,(R (R Z7576 u21 21) u85 85),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3277,(R (R Z7606 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z901,(R (R Z4783 u8 8) u72 72),Z901,Z901⟩,⟨(R u27 Z1566 27),Z5506,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2456 u44 44),(R (R Z7023 u52 52) u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R Z193 u72 72),Z3449,(R (R Z7729 u52 52) u116 116),(R Z193 u72 72)⟩,⟨(R Z1039 u116 116),(R (R Z4866 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1762 u97 97),Z5770,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 Z2714 37),Z7137,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z608,Z3666,Z7846,Z608⟩,⟨(R Z1225 u8 8),Z5093,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6812 u21 21) u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2889,Z7371,Z2889,Z2889⟩⟩,⟨⟨Z744,Z3858,Z744,Z744⟩,⟨(R Z1470 u25 25),Z5206,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2271 108),Z6930,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),(R (R Z7493 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),(R u1 Z38 1)⟩,⟨Z926,(R (R Z4801 u8 8) u72 72),Z926,Z926⟩,⟨Z1606,Z5590,Z1606,Z1606⟩,⟨Z2477,Z7062,Z2477,Z2477⟩⟩,⟨⟨(R Z324 u8 8),Z3512,Z7758,(R Z324 u8 8)⟩,⟨Z1132,(R (R Z4884 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1822,Z5849,Z1822,Z1822⟩,⟨Z2790,Z7165,Z2790,Z2790⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3724,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1251 u72 72),Z5116,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6844 u52 52) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2923 57),Z7395,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z766,Z3881,Z766,Z766⟩,⟨Z1505,Z5338,Z1505,Z1505⟩,⟨Z2335,Z6949,Z2335,Z2335⟩,⟨Z3183,(R (R Z7518 u52 52) u116 116),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R (R Z7656 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R u91 Z964 91),(R (R Z4823 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1636,Z5658,Z1636,Z1636⟩,⟨Z2547,Z7090,Z2547,Z2547⟩⟩,⟨⟨(R u10 Z471 10),Z3575,Z7785,(R u10 Z471 10)⟩,⟨Z1167,(R (R Z4903 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1879 37),Z6721,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2813,Z7306,Z2813,Z2813⟩⟩,⟨⟨(R u10 Z684 10),Z3763,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5150,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6874 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2951 57),(R (R Z7440 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4745 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1524,Z5402,Z1524,Z1524⟩,⟨(R Z2378 u109 109),(R (R Z6970 u21 21) u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3210,Z7559,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3382,Z7688,(R Z162 u8 8)⟩,⟨Z1003,(R (R Z4845 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1655,Z5705,Z1655,Z1655⟩,⟨Z2594,Z7113,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z3620,Z7811,(R u91 Z548 91)⟩,⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u102 Z1957 102),Z6747,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2857 u103 103),Z7338,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z718 u74 74),Z3813,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1403 27),Z5176,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2255 108),Z6892,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7475 u52 52) u116 116),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4762 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6997 u52 52) u116 116),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨(R Z3260 u123 123),(R (R Z7582 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3281,(R (R Z7610 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z909,(R (R Z4788 u8 8) u72 72),Z909,Z909⟩,⟨Z1577,Z5521,Z1577,Z1577⟩,⟨(R u108 Z2462 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z247,Z3467,Z7738,Z247⟩,⟨Z1106,(R (R Z4871 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨Z2755,Z7142,Z2755,Z2755⟩⟩,⟨⟨(R Z612 u74 74),Z3690,(R (R Z7851 u52 52) u116 116),(R Z612 u74 74)⟩,⟨Z1229,Z5098,Z1229,Z1229⟩,⟨(R u102 Z2048 102),(R (R Z6816 u21 21) u85 85),(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨Z2899,Z7383,Z2899,Z2899⟩⟩,⟨⟨Z752,Z3862,Z752,Z752⟩,⟨Z1483,Z5273,Z1483,Z1483⟩,⟨(R u108 Z2275 108),Z6935,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3161,(R (R Z7498 u21 21) u85 85),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3305,Z7633,(R u1 Z42 1)⟩,⟨Z930,(R (R Z4805 u8 8) u72 72),Z930,Z930⟩,⟨Z1618,Z5597,Z1618,Z1618⟩,⟨Z2481,(R (R Z7069 u21 21) u85 85),Z2481,Z2481⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3539,Z7762,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1136,(R (R Z4888 u8 8) u72 72),Z1136,Z1136⟩,⟨(R Z1840 u44 44),Z5858,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2794,(R (R Z7169 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R u10 Z672 10),Z3745,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1324 10),Z5131,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2134,(R (R Z6852 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u121 Z2931 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z772,Z3885,Z772,Z772⟩,⟨Z1509,Z5361,Z1509,Z1509⟩,⟨Z2342,Z6957,Z2342,Z2342⟩,⟨Z3188,Z7526,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R (R Z7663 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z5668,Z1643,Z1643⟩,⟨(R Z2564 u52 52),Z7094,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R u10 Z480 10),Z3589,Z7789,(R u10 Z480 10)⟩,⟨Z1173,Z5000,Z1173,Z1173⟩,⟨(R u37 Z1885 37),(R (R Z6727 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z7315,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z688 10),Z3778,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1387 91),Z5159,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2955 57),Z7448,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4750 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1528,Z5431,Z1528,Z1528⟩,⟨Z2388,Z6977,Z2388,Z2388⟩,⟨(R Z3234 u59 59),(R (R Z7567 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3388,Z7695,(R Z167 u8 8)⟩,⟨(R Z1012 u52 52),(R (R Z4849 u8 8) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5711,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7118,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z3637,(R (R Z7833 u52 52) u116 116),(R u91 Z557 91)⟩,⟨Z1202,Z5079,Z1202,Z1202⟩,⟨(R u37 Z1962 37),Z6777,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z7347,Z2862,Z2862⟩⟩,⟨⟨(R Z722 u74 74),Z3820,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1423 91),Z5181,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2259 108),Z6898,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3090 108),(R (R Z7479 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4766 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1548,Z5473,Z1548,Z1548⟩,⟨(R (R Z2434 u103 103) u109 109),Z7003,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3265,(R (R Z7589 u21 21) u85 85),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3288,(R (R Z7620 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z914,(R (R Z4793 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1586 91),Z5540,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3472,Z7743,(R (R Z271 u8 8) u38 38)⟩,⟨Z1110,(R (R Z4875 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1811,Z5813,Z1811,Z1811⟩,⟨Z2766,Z7151,Z2766,Z2766⟩⟩,⟨⟨Z642,Z3696,Z642,Z642⟩,⟨Z1236,Z5103,Z1236,Z1236⟩,⟨(R (R Z2062 u72 72) u103 103),Z6823,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R Z2906 u116 116),Z7387,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z757,Z3868,Z757,Z757⟩,⟨(R Z1496 u89 89),Z5305,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 Z2285 37),Z6941,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z7503,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3310,Z7644,(R u65 Z62 65)⟩,⟨Z934,(R (R Z4810 u8 8) u72 72),Z934,Z934⟩,⟨Z1623,Z5606,Z1623,Z1623⟩,⟨(R u57 Z2499 57),Z7077,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3546,Z7766,(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1144 u85 85),(R (R Z4894 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1848,Z5869,Z1848,Z1848⟩,⟨(R u102 Z2798 102),(R (R Z7294 u21 21) u85 85),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u10 Z676 10),Z3750,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1351,Z5136,Z1351,Z1351⟩,⟨(R Z2138 u44 44),Z6860,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z776,(R (R Z4023 u8 8) u72 72),Z776,Z776⟩,⟨Z1513,Z5376,Z1513,Z1513⟩,⟨(R Z2351 u38 38),(R (R Z6961 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3197,Z7536,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,Z7676,(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R (R Z4836 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,Z5678,Z1647,Z1647⟩,⟨Z2577,(R (R Z7099 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R u10 Z485 10),Z3596,Z7794,(R u10 Z485 10)⟩,⟨Z1182,Z5058,Z1182,Z1182⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6732,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨Z2831,(R (R Z7323 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z699,Z3787,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5164,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2207,Z6882,Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7456,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z809,(R (R Z4754 u8 8) u72 72),Z809,Z809⟩,⟨Z1534,Z5443,Z1534,Z1534⟩,⟨Z2401,Z6983,Z2401,Z2401⟩,⟨Z3245,(R (R Z7572 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z182,Z3417,Z7703,Z182⟩,⟨Z1018,(R (R Z4857 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R (R Z2641 u116 116) u123 123),Z7128,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u10 Z576 10),Z3644,(R (R Z7837 u52 52) u116 116),(R u10 Z576 10)⟩,⟨Z1208,Z5085,Z1208,Z1208⟩,⟨(R u37 Z1972 37),(R (R Z6789 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2869,Z7356,Z2869,Z2869⟩⟩,⟨⟨Z728,Z3828,Z728,Z728⟩,⟨(R u91 Z1427 91),Z5187,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2263 108),Z6921,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3105,(R (R Z7484 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4772 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,Z5480,Z1552,Z1552⟩,⟨Z2439,Z7007,Z2439,Z2439⟩,⟨Z3269,(R (R Z7594 u21 21) u85 85),Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3274,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u1 Z6 1)⟩,⟨Z894,(R (R Z4780 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1560 27),Z5493,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2450,Z7013,Z2450,Z2450⟩⟩,⟨⟨(R Z190 u72 72),Z3441,Z7725,(R Z190 u72 72)⟩,⟨Z1032,(R (R Z4863 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1737 u38 38),Z5750,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2706 37),Z7134,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z596,Z3658,(R (R Z7843 u52 52) u116 116),Z596⟩,⟨Z1219,Z5090,Z1219,Z1219⟩,⟨Z2019,(R (R Z6808 u21 21) u85 85),Z2019,Z2019⟩,⟨(R Z2881 u52 52),Z7362,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z737,Z3839,Z737,Z737⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u108 Z2268 108),Z6927,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),(R (R Z7490 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z35,Z3295,(R (R Z7625 u21 21) u85 85),Z35⟩,⟨Z923,(R (R Z4798 u8 8) u72 72),Z923,Z923⟩,⟨(R u91 Z1597 91),Z5586,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2472 108),Z7036,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3508,(R (R Z7755 u52 52) u116 116),(R Z321 u8 8)⟩,⟨Z1115,(R (R Z4881 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z1817 u97 97) u103 103),Z5841,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2777 u38 38),Z7162,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z656,Z3719,Z656,Z656⟩,⟨(R Z1248 u72 72),Z5113,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2093 121),Z6839,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R (R Z7392 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z763,Z3877,Z763,Z763⟩,⟨Z1502,Z5323,Z1502,Z1502⟩,⟨Z2329,(R (R Z6946 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3180,Z7512,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3315,Z7650,(R Z87 u74 74)⟩,⟨(R u27 Z945 27),(R (R Z4816 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1632,Z5636,Z1632,Z1632⟩,⟨(R u121 Z2529 121),Z7083,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3570,Z7782,(R (R Z455 u74 74) u89 89)⟩,⟨Z1154,(R (R Z4900 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u108 Z1859 108),Z6716,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2808,(R (R Z7303 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨Z681,Z3758,Z681,Z681⟩,⟨(R (R Z1358 u74 74) u89 89),Z5146,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2168 u74 74),Z6871,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2948 57),Z7432,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z789,(R (R Z4740 u8 8) u72 72),Z789,Z789⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨Z2371,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z2371,Z2371⟩,⟨Z3207,Z7554,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,(R (R Z7683 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z995,(R (R Z4842 u8 8) u72 72),Z995,Z995⟩,⟨Z1652,Z5702,Z1652,Z1652⟩,⟨(R Z2590 u116 116),Z7108,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3616,Z7807,(R u91 Z541 91)⟩,⟨(R Z1195 u85 85),Z5067,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R Z6744 u52 52) u116 116),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7329 u21 21) u85 85),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z707,Z3809,Z707,Z707⟩,⟨(R u27 Z1400 27),Z5172,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),(R (R Z7464 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z819,(R (R Z4759 u8 8) u72 72),Z819,Z819⟩,⟨Z1539,Z5460,Z1539,Z1539⟩,⟨Z2414,Z6993,Z2414,Z2414⟩,⟨Z3257,(R (R Z7577 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3278,(R (R Z7607 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z905,(R (R Z4784 u8 8) u72 72),Z905,Z905⟩,⟨(R u27 Z1570 27),Z5507,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2458 u44 44),Z7024,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3462,Z7735,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1040 u116 116),(R (R Z4867 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨(R Z2722 u21 21),Z7139,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 Z609 108),Z3668,Z7847,(R u108 Z609 108)⟩,⟨(R Z1226 u8 8),Z5095,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6813 u21 21) u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2893,(R (R Z7373 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z746,Z3859,Z746,Z746⟩,⟨(R (R Z1472 u21 21) u25 25),Z5213,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u108 Z2272 108),Z6931,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3144 121),(R (R Z7495 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,(R (R Z7630 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z927,(R (R Z4802 u8 8) u72 72),Z927,Z927⟩,⟨Z1609,Z5591,Z1609,Z1609⟩,⟨(R u108 Z2478 108),(R (R Z7064 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z343,Z3515,(R (R Z7759 u52 52) u116 116),Z343⟩,⟨Z1133,(R (R Z4885 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1825,Z5850,Z1825,Z1825⟩,⟨(R u102 Z2791 102),Z7166,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3741,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1252 u72 72),Z5127,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2117,Z6845,Z2117,Z2117⟩,⟨(R u57 Z2924 57),Z7396,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z768,Z3882,Z768,Z768⟩,⟨Z1506,Z5354,Z1506,Z1506⟩,⟨Z2336,Z6953,Z2336,Z2336⟩,⟨Z3184,Z7519,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,Z7658,(R u1 Z92 1)⟩,⟨(R u91 Z967 91),(R (R Z4825 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z5659,Z1640,Z1640⟩,⟨Z2558,(R (R Z7091 u52 52) u116 116),Z2558,Z2558⟩⟩,⟨⟨(R u10 Z472 10),Z3577,Z7786,(R u10 Z472 10)⟩,⟨Z1168,Z4955,Z1168,Z1168⟩,⟨(R u37 Z1880 37),Z6722,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2815,Z7308,Z2815,Z2815⟩⟩,⟨⟨Z685,Z3774,Z685,Z685⟩,⟨(R u91 Z1379 91),Z5153,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6875,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2952 57),Z7444,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4746 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1525,Z5415,Z1525,Z1525⟩,⟨Z2382,Z6972,Z2382,Z2382⟩,⟨Z3211,(R (R Z7561 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3384,Z7691,(R Z163 u8 8)⟩,⟨Z1006,(R (R Z4846 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1656,Z5706,Z1656,Z1656⟩,⟨Z2613,(R (R Z7114 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u91 Z550 91),Z3632,(R (R Z7812 u52 52) u116 116),(R u91 Z550 91)⟩,⟨Z1199,Z5073,Z1199,Z1199⟩,⟨(R u37 Z1959 37),Z6773,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7339 u52 52) u116 116),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R Z719 u74 74),Z3816,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1404 27),Z5177,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),Z6895,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7476,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z826,(R (R Z4763 u8 8) u72 72),Z826,Z826⟩,⟨Z1543,Z5467,Z1543,Z1543⟩,⟨(R (R Z2430 u103 103) u109 109),Z6998,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨(R Z3262 u123 123),(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3282,(R (R Z7611 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z910,(R (R Z4789 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1580 91),Z5528,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2463,Z7028,Z2463,Z2463⟩⟩,⟨⟨Z264,Z3469,Z7739,Z264⟩,⟨Z1107,(R (R Z4872 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1791,Z5808,Z1791,Z1791⟩,⟨Z2758,Z7144,Z2758,Z2758⟩⟩,⟨⟨Z618,Z3691,Z618,Z618⟩,⟨Z1231,Z5099,Z1231,Z1231⟩,⟨(R u102 Z2049 102),(R (R Z6817 u21 21) u85 85),(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨Z2900,(R (R Z7384 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z753,Z3863,Z753,Z753⟩,⟨Z1489,Z5281,Z1489,Z1489⟩,⟨(R u37 Z2278 37),Z6936,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3166,(R (R Z7499 u21 21) u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3306,(R (R Z7639 u52 52) u116 116),(R u10 (R u1 Z43 1) 10)⟩,⟨Z931,(R (R Z4806 u8 8) u72 72),Z931,Z931⟩,⟨Z1620,Z5601,Z1620,Z1620⟩,⟨Z2485,Z7071,Z2485,Z2485⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3540,(R (R Z7763 u52 52) u116 116),(R (R Z352 u69 69) u103 103)⟩,⟨Z1137,(R (R Z4890 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z1842 u44 44) u52 52),Z5859,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u102 Z2795 102),Z7170,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z673,Z3746,Z673,Z673⟩,⟨(R Z1329 u25 25),Z5132,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u10 Z2135 10),Z6853,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2932 121),(R (R Z7413 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z773,Z3886,Z773,Z773⟩,⟨Z1510,Z5366,Z1510,Z1510⟩,⟨Z2345,Z6958,Z2345,Z2345⟩,⟨Z3193,(R (R Z7527 u52 52) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,Z7673,(R u65 Z115 65)⟩,⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,Z5670,Z1644,Z1644⟩,⟨(R Z2565 u52 52),(R (R Z7095 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u10 Z481 10),Z3591,(R (R Z7791 u52 52) u116 116),(R u10 Z481 10)⟩,⟨(R Z1174 u21 21),Z5015,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6728,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2827,(R (R Z7316 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u10 Z689 10),Z3780,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1388 91),Z5161,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z804,(R (R Z4751 u8 8) u72 72),Z804,Z804⟩,⟨Z1529,Z5432,Z1529,Z1529⟩,⟨Z2389,(R (R Z6978 u52 52) u116 116),Z2389,Z2389⟩,⟨(R Z3236 u59 59),(R (R Z7568 u21 21) u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z175,Z3390,Z7696,Z175⟩,⟨(R Z1013 u52 52),(R (R Z4852 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5734,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,Z7122,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z558 91),Z3639,Z7834,(R u91 Z558 91)⟩,⟨Z1203,Z5081,Z1203,Z1203⟩,⟨(R u37 Z1969 37),Z6778,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2863,(R (R Z7349 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R Z723 u74 74),Z3822,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1424 91),Z5182,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2260 108),Z6899,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3094 108),Z7481,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4767 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1549,Z5474,Z1549,Z1549⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,⟨Z3266,(R (R Z7591 u21 21) u85 85),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3289,(R (R Z7621 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z918,(R (R Z4794 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1590 91),Z5545,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2468 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3475,(R (R Z7744 u52 52) u116 116),(R Z272 u38 38)⟩,⟨Z1111,(R (R Z4876 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z1812 u97 97) u103 103),Z5814,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2768,Z7158,Z2768,Z2768⟩⟩,⟨⟨Z643,Z3697,Z643,Z643⟩,⟨Z1238,Z5106,Z1238,Z1238⟩,⟨Z2064,(R (R Z6825 u52 52) u116 116),Z2064,Z2064⟩,⟨(R Z2907 u116 116),(R (R Z7388 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z758,Z3873,Z758,Z758⟩,⟨(R (R Z1498 u85 85) u89 89),Z5307,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2287 37),(R (R Z6942 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3174,Z7506,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3311,Z7646,(R u65 Z64 65)⟩,⟨Z935,(R (R Z4811 u8 8) u72 72),Z935,Z935⟩,⟨Z1626,Z5607,Z1626,Z1626⟩,⟨(R u57 Z2503 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u1 Z417 1),Z3550,Z7768,(R u1 Z417 1)⟩,⟨(R Z1145 u85 85),(R (R Z4895 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1849 108),Z5870,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u102 Z2799 102),Z7296,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u10 Z677 10),Z3752,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5137,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2144 108),Z6861,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z777,(R (R Z4033 u8 8) u72 72),Z777,Z777⟩,⟨Z1514,Z5385,Z1514,Z1514⟩,⟨(R Z2353 u38 38),(R (R Z6962 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,Z7538,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,(R (R Z7678 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z985,(R (R Z4837 u8 8) u72 72),Z985,Z985⟩,⟨Z1648,Z5679,Z1648,Z1648⟩,⟨Z2585,(R (R Z7101 u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨Z512,Z3603,Z7796,Z512⟩,⟨Z1183,Z5061,Z1183,Z1183⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6733,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2837,(R (R Z7324 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z700,Z3789,Z700,Z700⟩,⟨(R u27 Z1396 27),Z5165,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2211,Z6883,Z2211,Z2211⟩,⟨(R u121 Z2977 121),(R (R Z7457 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z810,(R (R Z4755 u8 8) u72 72),Z810,Z810⟩,⟨Z1535,Z5445,Z1535,Z1535⟩,⟨Z2403,Z6986,Z2403,Z2403⟩,⟨Z3246,(R (R Z7573 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z183,Z3420,(R (R Z7708 u52 52) u116 116),Z183⟩,⟨Z1021,(R (R Z4858 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1726,Z5745,Z1726,Z1726⟩,⟨(R (R Z2642 u116 116) u123 123),Z7129,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R u10 Z577 10),Z3645,(R (R Z7838 u52 52) u116 116),(R u10 Z577 10)⟩,⟨Z1210,Z5086,Z1210,Z1210⟩,⟨(R u37 Z1973 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2873,(R (R Z7358 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨Z729,Z3829,Z729,Z729⟩,⟨(R u91 Z1428 91),Z5188,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),Z6922,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3106 57),(R (R Z7485 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4774 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨Z2443,Z7008,Z2443,Z2443⟩,⟨Z3270,(R (R Z7595 u21 21) u85 85),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3275,(R (R Z7602 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z896,(R (R Z4781 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1564 27),Z5503,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2451,Z7015,Z2451,Z2451⟩⟩,⟨⟨Z191,Z3443,(R (R Z7727 u52 52) u116 116),Z191⟩,⟨(R Z1037 u116 116),(R (R Z4864 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u102 Z1751 102),Z5751,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u37 Z2708 37),Z7135,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u108 Z598 108),Z3661,(R (R Z7844 u52 52) u116 116),(R u108 Z598 108)⟩,⟨(R Z1222 u8 8),Z5091,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2028,(R (R Z6809 u21 21) u85 85),Z2028,Z2028⟩,⟨(R Z2884 u52 52),(R (R Z7366 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z739,Z3840,Z739,Z739⟩,⟨(R (R Z1468 u21 21) u25 25),Z5199,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u108 Z2269 108),(R (R Z6928 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3123 57),(R (R Z7491 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3296,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R u1 Z36 1)⟩,⟨Z924,(R (R Z4799 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1598 91),Z5587,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2473 108),Z7056,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3509,Z7756,(R Z322 u8 8)⟩,⟨(R Z1117 u21 21),(R (R Z4882 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1818,Z5847,Z1818,Z1818⟩,⟨(R Z2778 u38 38),(R (R Z7163 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z665 u69 69),Z3721,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1249,Z5114,Z1249,Z1249⟩,⟨(R u121 Z2100 121),Z6842,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R (R Z7393 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z764,Z3879,Z764,Z764⟩,⟨Z1503,Z5331,Z1503,Z1503⟩,⟨Z2330,Z6947,Z2330,Z2330⟩,⟨Z3181,Z7513,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z88,Z3316,Z7654,Z88⟩,⟨(R u27 Z951 27),(R (R Z4819 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1634,Z5655,Z1634,Z1634⟩,⟨(R (R Z2537 u97 97) u117 117),Z7084,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨(R u10 Z460 10),Z3572,(R (R Z7783 u52 52) u116 116),(R u10 Z460 10)⟩,⟨Z1156,(R (R Z4901 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u108 Z1862 108),(R (R Z6718 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2810,Z7304,Z2810,Z2810⟩⟩,⟨⟨(R u10 Z682 10),Z3760,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1363 27),Z5147,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,Z6872,Z2170,Z2170⟩,⟨(R u57 Z2949 57),Z7438,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z793,(R (R Z4741 u8 8) u72 72),Z793,Z793⟩,⟨Z1519,Z5399,Z1519,Z1519⟩,⟨Z2374,(R (R Z6968 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3208,Z7555,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z141,Z3378,(R (R Z7684 u52 52) u116 116),Z141⟩,⟨Z1000,(R (R Z4843 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1653,Z5703,Z1653,Z1653⟩,⟨(R Z2591 u116 116),Z7109,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3617,(R (R Z7808 u52 52) u116 116),(R u91 Z544 91)⟩,⟨(R Z1196 u85 85),Z5069,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6745,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7335,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z711,Z3810,Z711,Z711⟩,⟨(R u27 Z1401 27),Z5174,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z6890,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),Z7467,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z822,(R (R Z4760 u8 8) u72 72),Z822,Z822⟩,⟨Z1540,Z5461,Z1540,Z1540⟩,⟨Z2418,Z6995,Z2418,Z2418⟩,⟨(R Z3258 u123 123),(R (R Z7578 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3279,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u1 Z11 1)⟩,⟨Z906,(R (R Z4785 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1571 27),Z5508,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u44 44),Z7025,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3463,Z7736,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1041 u116 116),(R (R Z4869 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1773,Z5796,Z1773,Z1773⟩,⟨Z2753,Z7140,Z2753,Z2753⟩⟩,⟨⟨(R u108 Z610 108),Z3670,(R (R Z7849 u52 52) u116 116),(R u108 Z610 108)⟩,⟨(R Z1227 u8 8),Z5096,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2894,Z7375,Z2894,Z2894⟩⟩,⟨⟨Z747,Z3860,Z747,Z747⟩,⟨Z1476,Z5218,Z1476,Z1476⟩,⟨(R u108 Z2273 108),(R (R Z6933 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7496 u21 21) u85 85),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3301,(R (R Z7631 u21 21) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z928,(R (R Z4803 u8 8) u72 72),Z928,Z928⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨(R u108 Z2479 108),Z7065,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3531,Z7760,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1134,(R (R Z4886 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1831,Z5851,Z1831,Z1831⟩,⟨Z2792,(R (R Z7167 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3742,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1253 u72 72),Z5128,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2122,Z6846,Z2122,Z2122⟩,⟨(R u57 Z2926 57),Z7401,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z770,Z3883,Z770,Z770⟩,⟨Z1507,Z5359,Z1507,Z1507⟩,⟨Z2339,(R (R Z6955 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3186,Z7522,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3322,Z7661,(R u1 Z99 1)⟩,⟨(R u91 Z970 91),(R (R Z4826 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,Z5661,Z1641,Z1641⟩,⟨Z2560,Z7092,Z2560,Z2560⟩⟩,⟨⟨(R u10 Z475 10),Z3578,(R (R Z7787 u52 52) u116 116),(R u10 Z475 10)⟩,⟨(R Z1169 u21 21),Z4959,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1881 37),Z6725,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2819,Z7310,Z2819,Z2819⟩⟩,⟨⟨Z686,Z3775,Z686,Z686⟩,⟨(R u91 Z1380 91),Z5155,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6876,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2953 57),Z7445,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z800,(R (R Z4747 u8 8) u72 72),Z800,Z800⟩,⟨Z1526,Z5416,Z1526,Z1526⟩,⟨Z2385,Z6973,Z2385,Z2385⟩,⟨Z3219,(R (R Z7562 u52 52) u116 116),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3385,Z7692,(R Z164 u8 8)⟩,⟨Z1010,(R (R Z4847 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1657,Z5707,Z1657,Z1657⟩,⟨(R (R Z2616 u52 52) u59 59),Z7115,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z554 91),Z3633,(R (R Z7813 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R Z1200 u85 85),Z5074,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1960 37),Z6774,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2859,Z7340,Z2859,Z2859⟩⟩,⟨⟨(R Z720 u74 74),Z3817,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1421 91),Z5179,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2257 108),Z6896,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7477,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4764 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1545,Z5469,Z1545,Z1545⟩,⟨(R (R Z2432 u103 103) u109 109),Z6999,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨(R Z3263 u123 123),(R (R Z7585 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,(R (R Z7618 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z911,(R (R Z4791 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1584 91),Z5530,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,Z7029,Z2464,Z2464⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3470,Z7740,(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,(R (R Z4873 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1799,Z5811,Z1799,Z1799⟩,⟨Z2760,Z7146,Z2760,Z2760⟩⟩,⟨⟨Z621,Z3692,Z621,Z621⟩,⟨Z1232,Z5100,Z1232,Z1232⟩,⟨(R u102 Z2051 102),Z6819,(R u102 Z2051 102),(R u102 Z2051 102)⟩,⟨Z2901,Z7385,Z2901,Z2901⟩⟩,⟨⟨Z754,Z3864,Z754,Z754⟩,⟨(R (R Z1494 u85 85) u89 89),Z5282,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u37 Z2281 37),Z6938,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3167,(R (R Z7500 u21 21) u85 85),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3308,Z7640,(R u10 (R u1 Z44 1) 10)⟩,⟨Z932,(R (R Z4807 u8 8) u72 72),Z932,Z932⟩,⟨Z1621,Z5603,Z1621,Z1621⟩,⟨(R u57 Z2490 57),Z7072,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z406,Z3542,(R (R Z7764 u52 52) u116 116),Z406⟩,⟨Z1138,(R (R Z4891 u8 8) u72 72),Z1138,Z1138⟩,⟨(R (R Z1843 u44 44) u52 52),Z5866,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u102 Z2796 102),Z7171,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z674,Z3747,Z674,Z674⟩,⟨Z1344,Z5134,Z1344,Z1344⟩,⟨(R u10 Z2136 10),Z6854,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2933 121),(R (R Z7414 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z774,Z3891,Z774,Z774⟩,⟨Z1511,Z5370,Z1511,Z1511⟩,⟨Z2348,(R (R Z6959 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3195,Z7529,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R (R Z7674 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R (R Z4832 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1645,Z5676,Z1645,Z1645⟩,⟨(R Z2567 u52 52),(R (R Z7097 u21 21) u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u10 Z482 10),Z3593,(R (R Z7792 u52 52) u116 116),(R u10 Z482 10)⟩,⟨Z1180,Z5038,Z1180,Z1180⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6729,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨Z2829,(R (R Z7320 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u10 Z690 10),Z3784,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1390 91),Z5162,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),Z7451,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z806,(R (R Z4752 u8 8) u72 72),Z806,Z806⟩,⟨Z1530,Z5436,Z1530,Z1530⟩,⟨Z2392,Z6979,Z2392,Z2392⟩,⟨(R Z3237 u59 59),(R (R Z7569 u21 21) u85 85),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨Z176,Z3413,Z7699,Z176⟩,⟨(R Z1014 u52 52),(R (R Z4855 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5735,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2636,Z7123,Z2636,Z2636⟩⟩,⟨⟨Z560,Z3641,Z7835,Z560⟩,⟨Z1205,Z5083,Z1205,Z1205⟩,⟨(R u37 Z1970 37),Z6783,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2867,Z7351,Z2867,Z2867⟩⟩,⟨⟨Z724,Z3823,Z724,Z724⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2261 108),Z6900,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3097 108),Z7482,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z4768 u8 8) u72 72),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1550,Z5478,Z1550,Z1550⟩,⟨Z2437,(R (R Z7005 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3267,(R (R Z7592 u21 21) u85 85),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3291,(R (R Z7622 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z920,(R (R Z4795 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1591 91),Z5556,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2469,(R (R Z7033 u52 52) u116 116),Z2469,Z2469⟩⟩,⟨⟨(R u102 Z293 102),Z3483,Z7746,(R u102 Z293 102)⟩,⟨Z1112,(R (R Z4877 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R Z1813 u97 97) u103 103),Z5815,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2771,(R (R Z7159 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z645,Z3708,Z645,Z645⟩,⟨Z1240,Z5108,Z1240,Z1240⟩,⟨(R u57 Z2067 57),Z6826,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2908 u116 116),Z7389,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z759,Z3874,Z759,Z759⟩,⟨(R (R Z1499 u85 85) u89 89),Z5308,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2290 37),Z6943,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3177,Z7507,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3312,Z7647,(R u65 Z65 65)⟩,⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨Z1629,Z5611,Z1629,Z1629⟩,⟨(R u57 Z2506 57),Z7079,(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3563,Z7771,(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1851,Z5871,Z1851,Z1851⟩,⟨(R Z2801 u117 117),Z7297,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u10 Z678 10),Z3754,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1355 u89 89),Z5138,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2145 108),Z6862,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z778,(R (R Z4035 u8 8) u72 72),Z778,Z778⟩,⟨Z1515,Z5386,Z1515,Z1515⟩,⟨(R Z2354 u38 38),(R (R Z6963 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,(R (R Z7542 u52 52) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,Z7679,(R u65 Z126 65)⟩,⟨Z989,(R (R Z4838 u8 8) u72 72),Z989,Z989⟩,⟨Z1649,Z5685,Z1649,Z1649⟩,⟨Z2586,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R u27 Z518 27),Z3608,Z7803,(R u27 Z518 27)⟩,⟨Z1184,Z5064,Z1184,Z1184⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6739,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨Z2839,(R (R Z7326 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z701,Z3791,Z701,Z701⟩,⟨(R u27 Z1397 27),Z5168,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2214,Z6885,Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7459,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z813,(R (R Z4756 u8 8) u72 72),Z813,Z813⟩,⟨Z1536,Z5452,Z1536,Z1536⟩,⟨Z2404,(R (R Z6988 u52 52) u116 116),Z2404,Z2404⟩,⟨Z3247,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z187,Z3432,(R (R Z7719 u52 52) u116 116),Z187⟩,⟨Z1026,(R (R Z4860 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1733 u38 38),Z5747,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7131,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u10 Z579 10),Z3649,(R (R Z7839 u52 52) u116 116),(R u10 Z579 10)⟩,⟨Z1212,Z5087,Z1212,Z1212⟩,⟨(R u37 Z1974 37),Z6794,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2874,Z7359,Z2874,Z2874⟩⟩,⟨⟨Z732,Z3830,Z732,Z732⟩,⟨(R u91 Z1429 91),Z5189,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2265 108),Z6923,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3111 57),Z7486,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z883,(R (R Z4776 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1554 27),Z5490,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2444,Z7010,Z2444,Z2444⟩,⟨Z3271,(R (R Z7596 u21 21) u85 85),Z3271,Z3271⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40182 ok40182)
