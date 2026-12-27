import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 9396125708) (lf 57349)) (node (lf 122606218076303) (lf 878307492130979886) (lf 90167336337444) (lf 122606218076303)) (node (lf 4228341807) (lf 8264852999531353325596) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 9395658764) (lf 15772459235) (lf 15772459235))) (node (node (lf 40134926082057) (lf 3178861) (lf 120955809267726) (lf 40134926082057)) (node (lf 3154452519) (lf 1144019867797536832) (lf 108859034009670) (lf 3154452519)) (node (lf 180324806459400) (lf 9371720695450234617886) (lf 180324806459400) (lf 180324806459400)) (node (lf 811091) (lf 122052099334176) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 136352529252472) (lf 81371242823700) (lf 29139004497941)) (node (lf 1369129474381430824) (lf 1144040758518464614) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832804051) (lf 9150539918246993887276) (lf 14832804051) (lf 14832804051)) (node (lf 17114816699) (lf 630578721870413832) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590957989897477251082) (lf 810734803673841694) (lf 90167335747616) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 1008908580776837178) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 9371900858127027437632) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244301) (lf 8117414143935113560072) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3227975) (lf 891789699281633292) (lf 1204359)) (node (lf 35736342732825) (lf 1144021519413788718) (lf 13154222148) (lf 35736342732825)) (node (lf 1581121) (lf 8412490002516081475612) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 98415686811660) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155211) (lf 3539315) (lf 8117459183229922230286) (lf 1155211)) (node (lf 10920688686960707141640) (lf 963886877818667092) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1925315) (lf 7822194198753371848744) (lf 1925315) (lf 1925315)) (node (lf 8389599349) (lf 2023472) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 864774700667502616) (lf 999880488519450644) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 756690508969213980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248573974) (lf 9372062976718496792620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105000128732) (lf 81372987424776) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15944730714125) (lf 1144021518340046878) (lf 891816085010481184) (lf 15944730714125)) (node (lf 35738222026805) (lf 1144030863249358932) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 1135030259721961544) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375385) (lf 7231763265011608305676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 8117234003248553295886) (lf 4630618117)) (node (lf 1017911383462019235) (lf 1135014320561684532) (lf 999906875724562480) (lf 1017911383462019235)) (node (lf 581699) (lf 8412580074508629049372) (lf 581699) (lf 581699)) (node (lf 2040039) (lf 1112473780288176148) (lf 2040039) (lf 2040039))) (node (node (lf 9961448981879698046982) (lf 3211649) (lf 8191048004439824875540) (lf 9961448981879698046982)) (node (lf 33538393350157) (lf 1026938375871692886) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 9298167911833444024360) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 16576774192) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 108861986488346) (lf 14429642899)) (node (lf 1564857) (lf 1026907586123563038) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 9298276001523035996206) (lf 16711950489) (lf 16711950489)) (node (lf 8523849849) (lf 738665108095631368) (lf 8523849849) (lf 8523849849))) (node (node (lf 85837127663781805736280084) (lf 1026927928699289640) (lf 122053173428256) (lf 85837127663781805736280084)) (node (lf 95509714830349899919622172) (lf 6346382606463792283672) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 9150612004428334268512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293473) (lf 693631311650439180) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1006706695) (lf 3211615) (lf 882783596853854222) (lf 1006706695)) (node (lf 125906229436579) (lf 105562444988480) (lf 891816087694917692) (lf 125906229436579)) (node (lf 56630151028807) (lf 9298167905236374257692) (lf 56630151028807) (lf 56630151028807)) (node (lf 68726792429613) (lf 84665818284058) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956873) (lf 98965711314996) (lf 8117306064141126238228) (lf 9731956873)) (node (lf 34637904994319) (lf 1144037459110920203) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 7084387488397454164012) (lf 14430150867) (lf 14430150867)) (node (lf 16712114361) (lf 120958292443228) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428896601853558792) (lf 963856091493089308) (lf 8117459189826991996954) (lf 10330428896601853558792)) (node (lf 3825639465) (lf 1116987275252531244) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 9298113878533520130106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 738665113061720072) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651824268) (lf 107213927022636) (lf 90167335845924) (lf 990895282651824268)) (node (lf 139101174472877) (lf 864774696171208728) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 74774776905736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326257) (lf 76973061963788) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 990868890009862156) (lf 286727)) (node (lf 855771350710796430) (lf 963865987097739310) (lf 14764703792) (lf 855771350710796430)) (node (lf 8523341871) (lf 6420223628153316507676) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 76969236889612) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3309933) (lf 882783596853985294) (lf 84122371432583)) (node (lf 11745435815) (lf 123151745351691) (lf 122053173543006) (lf 11745435815)) (node (lf 876635) (lf 8265006123018195828766) (lf 876635) (lf 876635)) (node (lf 2007267) (lf 12013387808) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 139651064135806) (lf 846758101188575252) (lf 83417800140907063963435012)) (node (lf 483379) (lf 1144050654123114616) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 9150548925446248644652) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 639585916024897544) (lf 2072701) (lf 2072701))) (node (node (lf 102814874558611) (lf 954849991749959710) (lf 13288128544) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 105562780532800) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12839492374438441861204) (lf 9150593972437638709312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162383) (lf 8191237149027105013768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3457353) (lf 990868891218182156) (lf 1335435)) (node (lf 10625612834976808796184) (lf 878307492533633076) (lf 13288439878) (lf 10625612834976808796184)) (node (lf 4362575905) (lf 6862972507520915324956) (lf 4362575905) (lf 4362575905)) (node (lf 1099004218327990436) (lf 98415820406798) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 990869990595592206) (lf 1206980094170578948)) (node (lf 92919941079177) (lf 1026937276360065108) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226382986) (lf 9371720700947792756776) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389566565) (lf 14765416540) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 1008889888743620632) (lf 846761396367786010) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 864776900026302492) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 8265006131814288850990) (lf 14967038103) (lf 14967038103)) (node (lf 1139548161054572732) (lf 7305577260705321746440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129237069837) (lf 878297596123529256) (lf 990899676335603744) (lf 51129237069837)) (node (lf 33539064504365) (lf 1026943870007279712) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 1135043453861691464) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3490073) (lf 81373255860236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 84671925010446) (lf 9463472261)) (node (lf 29140078370853) (lf 878307492936286266) (lf 999907975236206640) (lf 29140078370853)) (node (lf 1728707) (lf 1134992876326420508) (lf 1728707) (lf 1728707)) (node (lf 1876137) (lf 12013699092) (lf 1876137) (lf 1876137))) (node (node (lf 81605370723245044522893318) (lf 83572548526104) (lf 9932374036) (lf 81605370723245044522893318)) (node (lf 59927477723173) (lf 1135024766928781398) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 9371972902526925963304) (lf 1695887) (lf 1695887)) (node (lf 9298276040562678857908) (lf 103366106398780) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7895918115861830975622) (lf 783712106397941788) (lf 10335666202) (lf 7895918115861830975622)) (node (lf 1564851) (lf 774711504548495400) (lf 1564851) (lf 1564851)) (node (lf 136353804877976) (lf 1144013269854912564) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523817025) (lf 882780298318970888) (lf 8523817025) (lf 8523817025))) (node (node (lf 121506572230805) (lf 1134999473395925003) (lf 107763145932836) (lf 121506572230805)) (node (lf 106115557187741) (lf 711652308840333336) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 9298276029010826690656) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309861) (lf 8117261023746805940236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3342687) (lf 78072573591566) (lf 4764917767)) (node (lf 125906229469349) (lf 963875882702389312) (lf 891820485741428804) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9371972895929856196636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590572) (lf 990876586591281178) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1543675923) (lf 105562781081664) (lf 9932505108) (lf 1543675923)) (node (lf 11142328850567594819598) (lf 1035953267949748324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 9371783753541599313964) (lf 1744981) (lf 1744981)) (node (lf 8389615723) (lf 122053777539166) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893333) (lf 1035913685531148316) (lf 990876587665358874) (lf 10268893333)) (node (lf 4362543129) (lf 95667175882798) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 9298276008120105762874) (lf 14832853147) (lf 14832853147)) (node (lf 3449251) (lf 108860778528776) (lf 3449251) (lf 3449251))) (node (node (lf 52229017165851) (lf 1008900883859898412) (lf 7305793448880598712356) (lf 52229017165851)) (node (lf 139100905971869) (lf 1008889885857742872) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338081) (lf 891787497708085256) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 7231862344203410636812) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 7231970430594467725324) (lf 548883)) (node (lf 999903581552427150) (lf 1026916381881040942) (lf 107764756545596) (lf 999903581552427150)) (node (lf 12953575583) (lf 8412471988117571960860) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918533) (lf 882803942651101196) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 684626317392527492) (lf 3285391) (lf 78072573722638) (lf 684626317392527492)) (node (lf 15503581351) (lf 126456924258376) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 9150593953745941037086) (lf 1794253) (lf 1794253)) (node (lf 2056419) (lf 98417296932900) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 756688309610414104) (lf 882786898207604756) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 702645114417414168) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 9150593961442522431532) (lf 16443416725) (lf 16443416725)) (node (lf 8389566557) (lf 7231763262812585050120) (lf 8389566557) (lf 8389566557))) (node (node (lf 8043618172539944263818) (lf 1008893187278503966) (lf 901152) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 1144019868133081152) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 9371972915721065496640) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3293455) (lf 891787500258377736) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3244363) (lf 5682263785514463297550) (lf 1597603)) (node (lf 10625756967207516225560) (lf 954870335466537012) (lf 14764851292) (lf 10625756967207516225560)) (node (lf 106115624304824) (lf 9150368772665060474908) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 12013649934) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 86321394720901) (lf 3539321) (lf 78072708431886) (lf 86321394720901)) (node (lf 12416524453) (lf 1117009268907638868) (lf 12416524453) (lf 12416524453)) (node (lf 14832738501) (lf 9298023796645367906344) (lf 14832738501) (lf 14832738501)) (node (lf 7852564533) (lf 901171) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 1116999920173121560) (lf 738675004505620506) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 1026906486611935260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 8265096203806836424750) (lf 16711868629) (lf 16711868629)) (node (lf 8523735103) (lf 666607519023661064) (lf 8523735103) (lf 8523735103))) (node (node (lf 51129505521685) (lf 878307491728326696) (lf 990900775847247904) (lf 51129505521685)) (node (lf 68723570860077) (lf 1035953268285292644) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 8412724220483030745172) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 7305577262904345001996) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 7305604285601620901902) (lf 10000375941)) (node (lf 55528894275589) (lf 1008913531397734458) (lf 120953527566384) (lf 55528894275589)) (node (lf 11953940559313576148996) (lf 9150539909450900865052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1112496870032703508) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 86871083409438) (lf 891794094777696276) (lf 96217938911367)) (node (lf 12617883812) (lf 1026943873429831776) (lf 12617883812) (lf 12617883812)) (node (lf 1695889) (lf 7084333445201925619756) (lf 1695889) (lf 1695889)) (node (lf 974935) (lf 999906875724562483) (lf 974935) (lf 974935))) (node (node (lf 18143619768329) (lf 837755301926486044) (lf 999883785980215322) (lf 18143619768329)) (node (lf 1564823) (lf 1134999474738790440) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 9298185932829023305780) (lf 6376104027) (lf 6376104027)) (node (lf 8389402689) (lf 74774038708232) (lf 8389402689) (lf 8389402689))) (node (node (lf 103914386137229) (lf 1144021519011135528) (lf 11006738468) (lf 103914386137229)) (node (lf 139100906021045) (lf 8264916047727113371672) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 9372063007504822370404) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457321) (lf 738667307118886924) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 3391845) (lf 6936714440123032567822) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 1026926277485690944) (lf 999906876664299588) (lf 6641602578041397330052)) (node (lf 1035945575865442498) (lf 9372080982320913285148) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 69826438291535) (lf 1466400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570256915) (lf 116557897359444) (lf 122055723565076) (lf 5570256915)) (node (lf 104465350049934) (lf 1135032459752079460) (lf 104465350049934) (lf 104465350049934)) (node (lf 51132995510293) (lf 9298023798844391161900) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833403) (lf 5682227753418909384712) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416393365) (lf 1134992877333479452) (lf 84669778198554) (lf 12416393365)) (node (lf 8120639513) (lf 1035923581471342638) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1008911876090298432) (lf 14698569883) (lf 14698569883)) (node (lf 3383707) (lf 9127706632) (lf 3383707) (lf 3383707))) (node (node (lf 52229017165839) (lf 1116987274916986924) (lf 8117459195324550135844) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 9371954879332323426328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 135798813736968) (lf 15101321437) (lf 15101321437)) (node (lf 3408183) (lf 738667311950757900) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 8191237151226128269324) (lf 1204357)) (node (lf 53328528793629) (lf 1116999921649516590) (lf 12617367612) (lf 53328528793629)) (node (lf 17114325179) (lf 6862963500321660567580) (lf 17114325179) (lf 17114325179)) (node (lf 13134604253569890156580) (lf 1112510063635562508) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 756688309946753156) (lf 3359091) (lf 7305793436785970806798) (lf 756688309946753156)) (node (lf 26940786663433) (lf 138551552344136) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794255) (lf 9298185920734395400222) (lf 1794255) (lf 1794255)) (node (lf 1859763) (lf 999889285216452644) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 783709907374686232) (lf 8191345242015231868948) (lf 99516339658901)) (node (lf 64325255864341) (lf 1116976280136253464) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 9298185928430976794668) (lf 52232641372183) (lf 52232641372183)) (node (lf 68726792364093) (lf 639585921259388936) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888236565) (lf 1116999920575774750) (lf 122052099309600) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 139647641436232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 9372081002112122585152) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195157) (lf 999873891315466248) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 666610813397794830) (lf 2483101701)) (node (lf 6644080675) (lf 1026927929504596020) (lf 882808885621522480) (lf 6644080675)) (node (lf 12953567416) (lf 7084387479601361141788) (lf 12953567416) (lf 12953567416)) (node (lf 15503777959) (lf 990869991333789710) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 693635709696950292) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8265096200508301541416) (lf 6375989319) (lf 6375989319)) (node (lf 16712114389) (lf 135804450734128) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 738675008666370074) (lf 10268893331)) (node (lf 466967) (lf 783713206245113886) (lf 466967) (lf 466967)) (node (lf 16711868569) (lf 9150593962542034059310) (lf 16711868569) (lf 16711868569)) (node (lf 140204511772894) (lf 7231817306008113594376) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 33537050976269) (lf 963862688562855976) (lf 999920069864292384) (lf 33537050976269)) (node (lf 68723839311925) (lf 1135043455203901560) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 9298276022413756923988) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 666609718046916620) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 738668406630514702) (lf 13221666949)) (node (lf 88255274414894044227608580) (lf 1135009370007896122) (lf 7382859824) (lf 88255274414894044227608580)) (node (lf 1026932878448541828) (lf 9298122869240100470812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960547) (lf 1112511163684077588) (lf 7449960547) (lf 7449960547))) (node (node (lf 7600842271574581174410) (lf 94567664803884) (lf 81371242692628) (lf 7600842271574581174410)) (node (lf 103365704188044) (lf 1117015865977405536) (lf 103365704188044) (lf 103365704188044)) (node (lf 1843345) (lf 9371729710346070769708) (lf 1843345) (lf 1843345)) (node (lf 2023639) (lf 990900777659367494) (lf 2023639) (lf 2023639))) (node (node (lf 31338296188937) (lf 85771235688476) (lf 8117414153830718210074) (lf 31338296188937)) (node (lf 2023575) (lf 94567664255020) (lf 2023575) (lf 2023575)) (node (lf 6376087635) (lf 864793387868880954) (lf 6376087635) (lf 6376087635)) (node (lf 1729451534196670528) (lf 7305649318299359805448) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 846763051944411276) (lf 878300894926897196) (lf 891802890870849572) (lf 846763051944411276)) (node (lf 106115557138605) (lf 8264925054926368129048) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 666607515064238088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178801) (lf 882782497342226444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3408231) (lf 9529851918) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 1116998270033264704) (lf 990900776921169990) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 7895981169550786134046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584176538449985582) (lf 108863664209952) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161240211) (lf 123158389719136) (lf 891794094777827348) (lf 14161240211)) (node (lf 35737416622121) (lf 1117019160754192486) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 1135001672419442732) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980599003) (lf 7231754255613330292744) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 756691608145297438) (lf 891802890870751264) (lf 32437673631771)) (node (lf 16711622837) (lf 1026919680751468596) (lf 16711622837) (lf 16711622837)) (node (lf 53332555817045) (lf 1135012667535720512) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293449) (lf 999873890375565320) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550765582) (lf 1144008872681259052) (lf 990882085223497764) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 6198817663272125448220) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1112473779751305228) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 107761535320076) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 9396142092) (lf 155653)) (node (lf 122608365592731) (lf 95666840338478) (lf 12616958000) (lf 122608365592731)) (node (lf 4228341791) (lf 8412426952121298173980) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 12013633548) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740061028098481635332) (lf 3195245) (lf 122055320911886) (lf 9740061028098481635332)) (node (lf 6912548903) (lf 1144021520621748288) (lf 999920070803832924) (lf 6912548903)) (node (lf 745551) (lf 7822203200455068467230) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 122053777408032) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190542357) (lf 138548129915004) (lf 7231970434992514236436) (lf 46731190542357)) (node (lf 1369129474381414440) (lf 1144040762276560998) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916741) (lf 9298113870836938735660) (lf 14295916741) (lf 14295916741)) (node (lf 16846250171) (lf 630578722004631560) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957989897410068490) (lf 878300893987373086) (lf 393248) (lf 85232590957989897410068490)) (node (lf 16711622825) (lf 1026922979286351930) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 8265105220901695832128) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260685) (lf 846751504118808584) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3342663) (lf 891789699415851020) (lf 1335431)) (node (lf 53328528777241) (lf 837768496066019380) (lf 13154238532) (lf 53328528777241)) (node (lf 35738356260897) (lf 9150359765465805717532) (lf 35738356260897) (lf 35738356260897)) (node (lf 16443547813) (lf 135799082156044) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3252619) (lf 8191246159524894654478) (lf 1171595)) (node (lf 10920724715757726105608) (lf 963886881576763476) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 8264916056523206393896) (lf 1925339) (lf 1925339)) (node (lf 8121131109) (lf 13288128563) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 878307490654584856) (lf 81371243315220) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 774704907478728732) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038163) (lf 9372080991117006307372) (lf 14967038163) (lf 14967038163)) (node (lf 139105000128700) (lf 666607514862911496) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 33537051025429) (lf 774711504212951080) (lf 990895278289027104) (lf 33537051025429)) (node (lf 35738222026797) (lf 1008923973939626070) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 1144037459110920264) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408153) (lf 5682263784414951669772) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 8191020979543525720078) (lf 2483200005)) (node (lf 1351717) (lf 1144013270727770164) (lf 107759387836464) (lf 1351717)) (node (lf 811075) (lf 9150449837458353291292) (lf 811075) (lf 811075)) (node (lf 1892521) (lf 135799618404372) (lf 1892521) (lf 1892521))) (node (node (lf 9961593097067773902854) (lf 3309953) (lf 693635713723482132) (lf 9961593097067773902854)) (node (lf 59927477755949) (lf 1117010364661170262) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 9371954888128416448552) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 12013387824) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 774704907143184412) (lf 120956614574106) (lf 10671546503)) (node (lf 1515687) (lf 1116979578671136798) (lf 1515687) (lf 1515687)) (node (lf 136354475983060) (lf 9372062977818008420398) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523849825) (lf 9127067656) (lf 8523849825) (lf 8523849825))) (node (node (lf 85837127663781805736280076) (lf 1035935127954047016) (lf 7382859808) (lf 85837127663781805736280076)) (node (lf 95509714830349899516968988) (lf 7084252369413516525592) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424395685918) (lf 9298185957018279116896) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457315) (lf 6936669403027247153164) (lf 3457315) (lf 3457315)))) (node (node (node (lf 4764803079) (lf 3277151) (lf 891790796242812942) (lf 4764803079)) (node (lf 99517413531813) (lf 107215269199936) (lf 8117459212916736180292) (lf 99517413531813)) (node (lf 56630687899719) (lf 9371954881531346681884) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441399517284) (lf 84670381686810) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940489) (lf 107214464483380) (lf 8191093040436098662420) (lf 9731940489)) (node (lf 61026184060943) (lf 1144037459983581280) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 7822257251347178405932) (lf 14295916691) (lf 14295916691)) (node (lf 2039993) (lf 120954265911388) (lf 2039993) (lf 2039993))) (node (node (lf 10330428900450345598984) (lf 963877533110681628) (lf 891797395863027738) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1135001673762045996) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 9150593969139103825978) (lf 14967087323) (lf 14967087323)) (node (lf 3252619) (lf 9127198728) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 954857688331354156) (lf 7231970443788607258660) (lf 1302559)) (node (lf 139101174472861) (lf 8265006119719660945432) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 12013600776) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 76973196181516) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 999876089398820876) (lf 548871)) (node (lf 999886538786652302) (lf 963877534318641198) (lf 14898937904) (lf 999886538786652302)) (node (lf 8523341855) (lf 7822176177757792567324) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 76973800292364) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 92919001325703) (lf 3342701) (lf 891790796242944014) (lf 92919001325703)) (node (lf 15503532199) (lf 123154631229512) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063621130) (lf 1008893184392626206) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007251) (lf 7986855968) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 702645114081869848) (lf 7305793440084505690132) (lf 83418980732527781374738436)) (node (lf 417827) (lf 1144050657881211000) (lf 417827) (lf 417827)) (node (lf 14832803989) (lf 9371909854331165917228) (lf 14832803989) (lf 14832803989)) (node (lf 8389615725) (lf 78074452492296) (lf 8389615725) (lf 8389615725))) (node (node (lf 120409073901723) (lf 954870333990141982) (lf 14764703776) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 1008911879311720512) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839366271999406669852) (lf 9298167925027583557696) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3211535) (lf 882780301003620360) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3490121) (lf 999876090338721804) (lf 1597579)) (node (lf 10625756950164884652056) (lf 98965375221812) (lf 13288456262) (lf 10625756950164884652056)) (node (lf 4362543137) (lf 7084333436405832597532) (lf 4362543137) (lf 4362543137)) (node (lf 1892455) (lf 78073311789070) (lf 1892455) (lf 1892455))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 990869990729809934) (lf 1206988890263601156)) (node (lf 11342766245) (lf 1035944471856726100) (lf 11342766245) (lf 11342766245)) (node (lf 1679557) (lf 8264925063722461151272) (lf 1679557) (lf 1679557)) (node (lf 8389566549) (lf 14899634270) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 1008913529116033048) (lf 882790193923620890) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 85771571232796) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 9298023799943902789678) (lf 14430036119) (lf 14430036119)) (node (lf 139104597278908) (lf 8117233999950018412552) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 51131384569883) (lf 810740301231980584) (lf 999906875724562464) (lf 51131384569883)) (node (lf 33539064504349) (lf 1117015862554853472) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1144050653250650184) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 666609713886167052) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 693632411162066958) (lf 10000343173)) (node (lf 55528357437477) (lf 107214866546746) (lf 108858899480624) (lf 55528357437477)) (node (lf 1859779) (lf 1144000075715379228) (lf 1859779) (lf 1859779)) (node (lf 16711983273) (lf 81367283400724) (lf 16711983273) (lf 16711983273))) (node (node (lf 87420906365063) (lf 107212585435160) (lf 81367081943060) (lf 87420906365063)) (node (lf 59926403915789) (lf 1144031962425442390) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 9298275998224501112872) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 891820483057057843) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 878297595318222876) (lf 882790193923751962) (lf 1253401)) (node (lf 1466535) (lf 864783497096069160) (lf 1466535) (lf 1466535)) (node (lf 136354475983000) (lf 9150593965840568942644) (lf 136354475983000) (lf 136354475983000)) (node (lf 8523620417) (lf 891787497707929608) (lf 8523620417) (lf 8523620417))) (node (node (lf 103914386186381) (lf 1134999474403246120) (lf 108862657576996) (lf 103914386186381)) (node (lf 139101174472891) (lf 8264852997332330070040) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025162911) (lf 9372063005305799114848) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375401) (lf 8191048000041778364428) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 78072707809294) (lf 9597689991)) (node (lf 125906229502117) (lf 963877535526600768) (lf 8191345268403510935620) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298194926834138529820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399468076) (lf 990876588403556378) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1812111379) (lf 107215269789760) (lf 103364025614356) (lf 1812111379)) (node (lf 12752117926) (lf 1035953271707844708) (lf 12752117926) (lf 12752117926)) (node (lf 51132995625029) (lf 864785691287486508) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 12013387884) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 1035935127148740636) (lf 990876587799576602) (lf 10268893321)) (node (lf 8120705081) (lf 963865987433283630) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 9372062984415078187066) (lf 14967070931) (lf 14967070931)) (node (lf 3482023) (lf 120955406614536) (lf 3482023) (lf 3482023))) (node (node (lf 18144022421519) (lf 1008913530458210348) (lf 8117450188125295378468) (lf 18144022421519)) (node (lf 139100905906333) (lf 1143997876692123672) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321697) (lf 891787500996575240) (lf 6510321697) (lf 6510321697)) (node (lf 3506485) (lf 7305649320498383061004) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8117414146134136815628) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1035923581135798318) (lf 120958896275516) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9297915703657241051164) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 1112496869495832588) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 756683911430455428) (lf 3309935) (lf 78072707940366) (lf 756683911430455428)) (node (lf 15503515783) (lf 136348770959432) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 9298167906335885885470) (lf 1925325) (lf 1925325)) (node (lf 2056403) (lf 882803944261713956) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657363) (lf 878294296514854936) (lf 8117459186528457113620) (lf 86321931657363)) (node (lf 1466531) (lf 774702708455473176) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 9298167914032467279916) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389501021) (lf 8117206978352254140424) (lf 8389501021) (lf 8389501021))) (node (node (lf 8043618171440365453450) (lf 1008913529518686238) (lf 107756703318048) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 123154966773832) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 9298194946625347829824) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326223) (lf 891787500392595464) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 666610812324053006) (lf 7158066364012550996100)) (node (lf 10625756967207516209176) (lf 963869285632622644) (lf 14899052638) (lf 10625756967207516209176)) (node (lf 106115624304824) (lf 9297942725255005323292) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400238163494748198) (lf 846775145766289422) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 3187075) (lf 693635708623208468) (lf 95118293082253)) (node (lf 11342749833) (lf 1135023663659057236) (lf 11342749833) (lf 11342749833)) (node (lf 13758931085) (lf 9371810772940340330536) (lf 13758931085) (lf 13758931085)) (node (lf 7852433461) (lf 1466478) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838675991) (lf 1134990678310223896) (lf 7231862351899992031258) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 1116978479159509020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150809) (lf 9298113871936450363438) (lf 14430150809) (lf 14430150809)) (node (lf 8523604031) (lf 693629111553441800) (lf 8523604031) (lf 8523604031))) (node (node (lf 33537319477261) (lf 107213658587176) (lf 999907975236206624) (lf 33537319477261)) (node (lf 68723570860061) (lf 1117018061578109028) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 9298167936022699835476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490077) (lf 8117234002149041668108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 8191048001141289992206) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 1026927929907249210) (lf 120953661784112) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 9298113862040845713436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 891794094777851924) (lf 7449976939) (lf 7449976939))) (node (node (lf 6420178585566483398790) (lf 107212988088350) (lf 990873288056242196) (lf 6420178585566483398790)) (node (lf 11611177100) (lf 1035951068926492768) (lf 11611177100) (lf 11611177100)) (node (lf 1843405) (lf 8264925065921484406828) (lf 1843405) (lf 1843405)) (node (lf 2040055) (lf 999906877402497092) (lf 2040055) (lf 2040055))) (node (node (lf 18143619751945) (lf 878304192388087836) (lf 84669643489306) (lf 18143619751945)) (node (lf 2023615) (lf 1144006673993547816) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 9298276004821570879540) (lf 6241869907) (lf 6241869907)) (node (lf 8120967233) (lf 74774172925960) (lf 8120967233) (lf 8120967233))) (node (node (lf 121506572181645) (lf 783720902490964012) (lf 11006754852) (lf 121506572181645)) (node (lf 103916399599773) (lf 9150359763266782461976) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 9372081021903331885156) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506473) (lf 9395503116) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134610055) (lf 3457381) (lf 8117306060842591354894) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 1026927930309902400) (lf 999906876798517316) (lf 8412526040113757855906)) (node (lf 963883583311200390) (lf 6420241643651337650206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826438291503) (lf 103366105989152) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 82814444134824463330082835) (lf 116561319952468) (lf 9932996628) (lf 82814444134824463330082835)) (node (lf 104465350049934) (lf 1135032463510175844) (lf 104465350049934) (lf 104465350049934)) (node (lf 64327672045589) (lf 9371810775139363586092) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266875) (lf 630578716770140168) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 11006148640) (lf 12416393353)) (node (lf 12953526453) (lf 1144009972528431150) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1026926274868215872) (lf 16846119067) (lf 16846119067)) (node (lf 3178761) (lf 882780298319101960) (lf 3178761) (lf 3178761))) (node (node (lf 52231030448159) (lf 1116999921515298860) (lf 891802893421166628) (lf 52231030448159)) (node (lf 9298023808194401632412) (lf 9298275989428408090648) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843423) (lf 806222408020246540) (lf 1843423) (lf 1843423)) (node (lf 3424567) (lf 738667312084975628) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 882782500026875916) (lf 1335429)) (node (lf 35736342749209) (lf 1135002772938129454) (lf 108864805060676) (lf 35736342749209)) (node (lf 12819226783) (lf 774704902646890524) (lf 12819226783) (lf 12819226783)) (node (lf 15369789637) (lf 999876089398845452) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3391859) (lf 8191237152325639897102) (lf 106507)) (node (lf 26940786647049) (lf 139646433034251) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925327) (lf 9371972897029367824414) (lf 1925327) (lf 1925327)) (node (lf 1728691) (lf 135800692768804) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 878297595049787416) (lf 990873289130475540) (lf 117108525703317)) (node (lf 33538661720085) (lf 1134990678645768216) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672326) (lf 9371972904725949218860) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852565098911132447113276) (lf 5682263782215928414216) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888236557) (lf 1134993976845107230) (lf 7248150560) (lf 18143888236557)) (node (lf 1126003273486450842) (lf 1008922874427998292) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 1144030862041055304) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227925) (lf 999873891449683976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 6936642382528994508814) (lf 4630585349)) (node (lf 10699552943005363372067) (lf 1116991672963498036) (lf 103361341259824) (lf 10699552943005363372067)) (node (lf 12953551032) (lf 864776895194464284) (lf 12953551032) (lf 12953551032)) (node (lf 1108012517094375590) (lf 999877190588547086) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 6936669407425293664276) (lf 7527046286980976582794)) (node (lf 33538393350181) (lf 1008923973604081750) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731143) (lf 9298113868637915480104) (lf 7449731143) (lf 7449731143)) (node (lf 16712114357) (lf 122052099334192) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671562903) (lf 711654512359882780) (lf 10335158298) (lf 10671562903)) (node (lf 319511) (lf 864777999537930270) (lf 319511) (lf 319511)) (node (lf 16711950549) (lf 9298167915131978907694) (lf 16711950549) (lf 16711950549)) (node (lf 140204511772862) (lf 8117261021547782684680) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 51129237020685) (lf 963877533915988008) (lf 120953527566368) (lf 51129237020685)) (node (lf 68723839311901) (lf 1144050654458658936) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 9372081013107238862932) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 693631310576697356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3293533) (lf 9529720846) (lf 13221798021)) (node (lf 95119098552483) (lf 1135014320964337722) (lf 7305793462074738245692) (lf 95119098552483)) (node (lf 1026937276495052932) (lf 9371909845535072895004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255299691) (lf 98416223698964) (lf 8255299691) (lf 8255299691))) (node (node (lf 7600842271574514024582) (lf 107213927612460) (lf 90169885884436) (lf 7600842271574514024582)) (node (lf 1433647) (lf 1135030260728823904) (lf 1433647) (lf 1433647)) (node (lf 123159128408208) (lf 6862999537914772619308) (lf 123159128408208) (lf 123159128408208)) (node (lf 2039929) (lf 999907980940656710) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 107212853280796) (lf 8191201130125690634266) (lf 84626873552489231146975240)) (node (lf 9076653869361316282518) (lf 954857688666898476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 8265006138411358617658) (lf 8255168603) (lf 8255168603)) (node (lf 1729450434685042752) (lf 8117306057544056471560) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 990878240020267148) (lf 878304193461829676) (lf 990882084149395492) (lf 990878240020267148)) (node (lf 106115557138589) (lf 9150368770466037219352) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 666607519627640840) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211569) (lf 891789696731185164) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3457383) (lf 103363622961166) (lf 13356032135)) (node (lf 8412526040113757855876) (lf 1116999922857476160) (lf 990900777055387718) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 8264916051025648255006) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 120952453488672) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 125357412974692) (lf 990873288056373268) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1117019164512288870) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 1144008871808401452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980598971) (lf 7305541231908302716936) (lf 16980598971) (lf 16980598971))) (node (node (lf 32437673615379) (lf 878294296917508126) (lf 990882084149297184) (lf 32437673615379)) (node (lf 12953526441) (lf 1135006071808557108) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057755) (lf 1144019866924679232) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326217) (lf 74774038839304) (lf 3326217) (lf 3326217))) (node (node (lf 87421577519247) (lf 1144021519279570988) (lf 990882085357715492) (lf 87421577519247)) (node (lf 4362592315) (lf 6420178592157042720796) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 135799081533452) (lf 6778806307) (lf 6778806307)) (node (lf 3359035) (lf 108861046964236) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 882782497342357516) (lf 286725)) (node (lf 122606218043535) (lf 107214061240366) (lf 13153894448) (lf 122606218043535)) (node (lf 8523341883) (lf 9371657643955939688476) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 9396215820) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9530343438) (lf 9740205143286557491204)) (node (lf 6912532515) (lf 116561319460936) (lf 999920070938050652) (lf 6912532515)) (node (lf 876623) (lf 8264925058224903012382) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 16576774176) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 138551552508028) (lf 7305757411287486660628) (lf 46732801155093)) (node (lf 1466419) (lf 1135043454868357240) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 9371900847131911159852) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 5460875831733246869512) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421711769747) (lf 864777999202385950) (lf 12616957984) (lf 87421711769747)) (node (lf 16711622809) (lf 1116994971833925690) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 9298122889031309770816) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3375433) (lf 8191345237617185357836) (lf 1597575)) (node (lf 53330676293661) (lf 878304193998700596) (lf 120959567364166) (lf 53330676293661)) (node (lf 35738221944865) (lf 9297933718055750565916) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369543845) (lf 98415686828044) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3375481) (lf 891790798793261070) (lf 1269899)) (node (lf 10920724719606218145800) (lf 1008922874092453972) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794187) (lf 9150359772062875484200) (lf 1794187) (lf 1794187)) (node (lf 8121131093) (lf 13289021510) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 107212584845336) (lf 738675003700281370) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 783712106733486108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 9150422825756193669166) (lf 14430134471) (lf 14430134471)) (node (lf 1139548161054572732) (lf 6936642379230459625480) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129237069845) (lf 878296496611885096) (lf 103361475477536) (lf 51129237069845)) (node (lf 35738222026781) (lf 1026938372449140822) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 1144039658134208584) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3424537) (lf 666609712812425228) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 666610817424326670) (lf 4630683653)) (node (lf 55528088969251) (lf 1144021519816441908) (lf 107759522054192) (lf 55528088969251)) (node (lf 1614019) (lf 9298023790048298139676) (lf 1614019) (lf 1614019)) (node (lf 16711999657) (lf 738671706172063764) (lf 16711999657) (lf 16711999657))) (node (node (lf 9961593105863866925062) (lf 3342721) (lf 693635713857699860) (lf 9961593105863866925062)) (node (lf 59926672416781) (lf 1117010368419266646) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695943) (lf 9150611973642008690728) (lf 1695943) (lf 1695943)) (node (lf 16443547829) (lf 16576790576) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 774704902311346204) (lf 122056126218266) (lf 14429708439)) (node (lf 1515671) (lf 1134993977180651550) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 8264979113515059462196) (lf 123159665344664) (lf 123159665344664)) (node (lf 8523849793) (lf 74770012176392) (lf 8523849793) (lf 8523849793))) (node (node (lf 86322065875085) (lf 1116985075893731368) (lf 11006246948) (lf 86322065875085)) (node (lf 106115557187765) (lf 8264843990133075312664) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658223678075989245982) (lf 9371972933313251541088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 7231817308207136849932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3293535) (lf 990869989521358862) (lf 1543626759)) (node (lf 95119098552453) (lf 954868683447631936) (lf 8191246189211708604484) (lf 95119098552453)) (node (lf 56629748359175) (lf 9150611967044938924060) (lf 56629748359175) (lf 56629748359175)) (node (lf 1639370194860933164) (lf 1112496870435356698) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79724123619464) (lf 102264246198330) (lf 738671709997269012) (lf 79724123619464)) (node (lf 61026049777679) (lf 1144037459110920259) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9150422824656682041388) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 122053777522782) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 1008892087766876188) (lf 891797395997245466) (lf 10330428900450345582600)) (node (lf 8120639541) (lf 1144008873016803372) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 9298167921729048674362) (lf 14832853203) (lf 14832853203)) (node (lf 3326211) (lf 103363220307976) (lf 3326211) (lf 3326211))) (node (node (lf 18144022454295) (lf 954870334929666092) (lf 846766897147379748) (lf 18144022454295)) (node (lf 103915996946589) (lf 9298023787849274884120) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510338141) (lf 74770213634056) (lf 6510338141) (lf 6510338141)) (node (lf 3391797) (lf 90169349013516) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 76973062094860) (lf 155659)) (node (lf 999903581552459926) (lf 1008901983371526190) (lf 884784) (lf 999903581552459926)) (node (lf 12953575611) (lf 7895963154052764991516) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520101) (lf 135799081664524) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 84122371432581) (lf 3162479) (lf 990869989521489934) (lf 84122371432581)) (node (lf 11745419427) (lf 123158389325896) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 1144001175227007006) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 16576790560) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237074) (lf 878287699444989976) (lf 8117450179329202356244) (lf 83418980840616371656237074)) (node (lf 417811) (lf 1144052853146370172) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 8412724198492798189612) (lf 16443416773) (lf 16443416773)) (node (lf 8389615709) (lf 639585917098639368) (lf 8389615709) (lf 8389615709))) (node (node (lf 6862900449933387776138) (lf 963857191004717086) (lf 14898937888) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 1116998270368809024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 9371954901322555981888) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3244303) (lf 882780301137838088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3162443) (lf 999876090472939532) (lf 1335443)) (node (lf 87046201075363972919820312) (lf 107214463893556) (lf 122060555403356) (lf 87046201075363972919820312)) (node (lf 4362477601) (lf 8264925057125391384604) (lf 4362477601) (lf 4362477601)) (node (lf 61029808365639) (lf 135799215751182) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1206988891270258698) (lf 3473785) (lf 999877189850349582) (lf 1206988891270258698)) (node (lf 11342766217) (lf 1035944475614822484) (lf 11342766217) (lf 11342766217)) (node (lf 1810637) (lf 8265006128515753967656) (lf 1810637) (lf 1810637)) (node (lf 8389566517) (lf 1466476) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 1026927927625547800) (lf 990876586591125530) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 954848892573876252) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1135002771931070510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 8191020976244990836744) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 878300894658461736) (lf 107759387836448) (lf 18143888187405)) (node (lf 68723570860085) (lf 1135030261064368224) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 1144052852273938504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 6936642381429482881036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 6936669404126758780942) (lf 11074084997)) (node (lf 55528894308389) (lf 954870335869190202) (lf 108859033698352) (lf 55528894308389)) (node (lf 55531042054213) (lf 8265096193911231774748) (lf 55531042054213) (lf 55531042054213)) (node (lf 2039977) (lf 81371846803476) (lf 2039977) (lf 2039977))) (node (node (lf 96217938927759) (lf 85771571781660) (lf 846758097832902676) (lf 96217938927759)) (node (lf 59927477723149) (lf 1144031966183538774) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 9372062974519473537064) (lf 13893165199) (lf 13893165199)) (node (lf 1040503) (lf 891820490371940420) (lf 1040503) (lf 1040503))) (node (node (lf 18143619768341) (lf 810733704162213916) (lf 891797393312710682) (lf 18143619768341)) (node (lf 1466519) (lf 1026913083681701928) (lf 1466519) (lf 1466519)) (node (lf 136354475966616) (lf 9298167918430513791028) (lf 136354475966616) (lf 136354475966616)) (node (lf 8389599329) (lf 990866690986475528) (lf 8389599329) (lf 8389599329))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 120957285662756) (lf 121506572230797)) (node (lf 103916399665325) (lf 6420241640352802766872) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 9372081019704308629600) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408169) (lf 693631315676971020) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 90169483231246) (lf 10134560903)) (node (lf 125905692565637) (lf 1008911878976176192) (lf 990899677409542212) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 9298275991627431346204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833839) (lf 98416626352154) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 9664815176) (lf 107762072190996) (lf 5570207763)) (node (lf 11745411214) (lf 1117018061242564708) (lf 11745411214) (lf 11745411214)) (node (lf 46734814781461) (lf 8265006130714777223212) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 16576790636) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 1116978478823964700) (lf 999883786920116250) (lf 101715094446217)) (node (lf 3825541145) (lf 1008901983707070510) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 954868679756546112) (lf 16846151899) (lf 16846151899)) (node (lf 3514795) (lf 122054918258696) (lf 3514795) (lf 3514795))) (node (node (lf 52229017165847) (lf 1026915282369413164) (lf 882795694166409252) (lf 52229017165847)) (node (lf 7084401006900703232156) (lf 9150593950447406153752) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585320401457348640) (lf 999873892053663752) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522869) (lf 8117306059743079727116) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7305793435686459179020) (lf 1106053)) (node (lf 18144022470681) (lf 1035935128356700206) (lf 122058407919676) (lf 18144022470681)) (node (lf 12819325103) (lf 9371702679952213475356) (lf 12819325103) (lf 12819325103)) (node (lf 64328208785445) (lf 891811141905858572) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 756688309476966532) (lf 3342703) (lf 7231970431693979353102) (lf 756688309476966532)) (node (lf 8486285992611741450374) (lf 136352529055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 9371954882630858309662) (lf 1679499) (lf 1679499)) (node (lf 2056371) (lf 1112496871106445348) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 774702708119928856) (lf 891794097328144404) (lf 99516071190675)) (node (lf 1466515) (lf 783709907710230552) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 9371954890327439704108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389500989) (lf 8190993954647226564616) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043618172539877081226) (lf 1026927928028200990) (lf 108856349163552) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 136349106503752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218709) (lf 9298276011418640646208) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490067) (lf 990866692060708872) (lf 3490067) (lf 3490067)))) (node (node (node (lf 872488965) (lf 3293515) (lf 6051198666989325418510) (lf 872488965)) (node (lf 1335331) (lf 1008905281906409524) (lf 14899069022) (lf 1335331)) (node (lf 106115624304824) (lf 9371729701549977747484) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012120989734) (lf 882803942785318926) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6051225691885624573972) (lf 6346382602072256233604)) (node (lf 12416524425) (lf 1135023667417153620) (lf 12416524425) (lf 12416524425)) (node (lf 14832738445) (lf 1026913080728682536) (lf 14832738445) (lf 14832738445)) (node (lf 16980582645) (lf 107764152565808) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1135014318682636312) (lf 8117306067439661121562) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 1134992877669023772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950551) (lf 8265105211006091182126) (lf 16711950551) (lf 16711950551)) (node (lf 69826438225983) (lf 84671522357256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521677) (lf 954855489308098600) (lf 108858899480608) (lf 51129505521677)) (node (lf 35738221977645) (lf 1135032460087623780) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 9371954912317672259668) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359007) (lf 8191020978444014092300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3195229) (lf 693632415188598798) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 1116994971498381370) (lf 122053039210544) (lf 88255274378863047984037892)) (node (lf 1026937276964839618) (lf 9371900838335818137628) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315742819) (lf 891794098066341908) (lf 7315742819) (lf 7315742819))) (node (node (lf 7600770206283894702214) (lf 92368641548328) (lf 999880487445200916) (lf 7600770206283894702214)) (node (lf 12617883788) (lf 1035951072684589152) (lf 12617883788) (lf 12617883788)) (node (lf 15101173905) (lf 9150368781461153497132) (lf 15101173905) (lf 15101173905)) (node (lf 2089207) (lf 107764152909892) (lf 2089207) (lf 2089207))) (node (node (lf 31338296188949) (lf 864776899690758172) (lf 84669777707034) (lf 31338296188949)) (node (lf 1368215) (lf 783720902826508332) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 9372062981116543303732) (lf 8255152219) (lf 8255152219)) (node (lf 1729451534465302624) (lf 90169080578056) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 121508719730837) (lf 878297596391964716) (lf 846766893926055972) (lf 121508719730837)) (node (lf 139100906021037) (lf 9297933715856727310360) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 9372081032898448162936) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522857) (lf 76969035431948) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3539301) (lf 738668411462385678) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 1035933476740448320) (lf 107759522381892) (lf 8412490009117514285188)) (node (lf 1035941177349128326) (lf 7084324430306089467934) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538450182222) (lf 107756703342624) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10134659219) (lf 117657408987222) (lf 9933013012) (lf 10134659219)) (node (lf 26941189365801) (lf 1144039659006836836) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 1008900880974020652) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833147) (lf 76974940848136) (lf 17114833147) (lf 17114833147))) (node (node (lf 828746454143238280) (lf 1144000076588236828) (lf 90163174998048) (lf 828746454143238280)) (node (lf 12416622761) (lf 837768496401563700) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1035933474257174592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 891787497708060680) (lf 3211529) (lf 3211529))) (node (node (lf 52228882915343) (lf 1135001673426501676) (lf 891802893555384356) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 9372062965723380514840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843421) (lf 1112470481216372748) (lf 1843421) (lf 1843421)) (node (lf 3473719) (lf 9395634188) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 882782500161093644) (lf 1597573)) (node (lf 53328528793625) (lf 1135014320159031342) (lf 120959433146436) (lf 53328528793625)) (node (lf 17114325167) (lf 7822194192156302082076) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 999897532962947084) (lf 15369789605) (lf 15369789605))) (node (node (lf 122891) (lf 3473779) (lf 882783599538503694) (lf 122891)) (node (lf 31339370061833) (lf 139647305891912) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695883) (lf 9298275992726942973982) (lf 1695883) (lf 1695883)) (node (lf 9224480056518695862450) (lf 98417297440804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190661) (lf 810731505138958360) (lf 990873289264693268) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 1143997877900525592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 9298194935630231552044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067049149) (lf 666607513789169672) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537319477275) (lf 1135014319085289502) (lf 7382368288) (lf 33537319477275)) (node (lf 1126004372998078618) (lf 1026937272937513044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053652125) (lf 1144031961552699464) (lf 139103053652125) (lf 139103053652125)) (node (lf 3277077) (lf 74774173548552) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 7231790287708884205582) (lf 1409392645)) (node (lf 11208532131) (lf 1116999922052169780) (lf 891820483057057840) (lf 11208532131)) (node (lf 1597507) (lf 7822284264148849655836) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 98415821029390) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7231817312605183361044) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 1008923977362178134) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 8412724196293774934056) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 122053777408048) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 878288799225069596) (lf 103364428267546) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 963857191340261406) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 9371954891426951331886) (lf 15101239449) (lf 15101239449)) (node (lf 1148555360443547838) (lf 693629116653715464) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 51131384569877) (lf 1008898684836642856) (lf 120953661784096) (lf 51131384569877)) (node (lf 68723570810925) (lf 1144052853481914492) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664186958) (lf 9298167937122211463254) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244321) (lf 6051225687487578062860) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3342685) (lf 78068547059726) (lf 7231862348606289805445)) (node (lf 99517145063587) (lf 1144016569262653498) (lf 8117450201319434911804) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 8412724189696705167388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16779141346) (lf 135800021057562) (lf 16779141346) (lf 16779141346))) (node (node (lf 79724190736521) (lf 95667176431662) (lf 738671705970737172) (lf 79724190736521)) (node (lf 26941189316623) (lf 1135030259721961539) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583224) (lf 108863664521286) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10330320810210796666888) (lf 954848892238331932) (lf 8117450182627737239578) (lf 10330320810210796666888)) (node (lf 1515577) (lf 1008900884195442732) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 9371810782835944980538) (lf 6376087579) (lf 6376087579)) (node (lf 3162371) (lf 8191093033839028895752) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 864785695783780396) (lf 999889283538354212) (lf 990895282651873428)) (node (lf 139101174472885) (lf 8264952076524132401176) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 74770213502984) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244337) (lf 990868890009731084) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 107761669537806) (lf 7305658333200028598407)) (node (lf 1368103) (lf 1135012668542779456) (lf 999907976175927366) (lf 1368103)) (node (lf 180324806475844) (lf 9150359766565317345310) (lf 180324806475844) (lf 180324806475844)) (node (lf 958563) (lf 120954265763872) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 126456924602470) (lf 999880487445331988) (lf 1220629)) (node (lf 1369121227842879528) (lf 1135033559263707238) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308434414017740820) (lf 7896161321232462676012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816747) (lf 8117197971152999383048) (lf 17114816747) (lf 17114816747))) (node (node (lf 50031738740763) (lf 783713201077731358) (lf 999889283538255904) (lf 50031738740763)) (node (lf 12953526425) (lf 1144013271063314484) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 8265096213702441074752) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 74774173057032) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076311) (lf 878300895061114926) (lf 999889284478255140) (lf 122606218076311)) (node (lf 4362592303) (lf 7084261378811794538524) (lf 4362592303) (lf 4362592303)) (node (lf 106993846205060452603936802) (lf 806234502648332300) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391803) (lf 120955675049996) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3326269) (lf 891789696731316236) (lf 155655)) (node (lf 122608365592719) (lf 954858787842981934) (lf 13288128560) (lf 122608365592719)) (node (lf 4228243487) (lf 6346436651858344083484) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 16577036300) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740205152082650513412) (lf 3260781) (lf 9530359822) (lf 9740205152082650513412)) (node (lf 6912598055) (lf 117660831105096) (lf 120953661915228) (lf 6912598055)) (node (lf 647179) (lf 864777994706092062) (lf 647179) (lf 647179)) (node (lf 2056437) (lf 7382392864) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 139647641542782) (lf 8117414150532183326740) (lf 46732801187861)) (node (lf 434227) (lf 1135043458626453624) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 8265105209906579554348) (lf 14832804037) (lf 14832804037)) (node (lf 9372081034554964132026) (lf 5682236760618164142088) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120407194837147) (lf 878307491057238046) (lf 13153894432) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 1135009370343440442) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 8412724209487914467392) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326221) (lf 8117450172732132589576) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3408201) (lf 990868891083964428) (lf 1204363)) (node (lf 53330676293657) (lf 864790093830291508) (lf 122059079008326) (lf 53330676293657)) (node (lf 4362575921) (lf 9371720694350722990108) (lf 4362575921) (lf 4362575921)) (node (lf 134705543946405) (lf 76973800800268) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3408249) (lf 891790798927478798) (lf 1155085)) (node (lf 10920724719606218129416) (lf 1008922877850550356) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1925259) (lf 9297933724652820332584) (lf 1925259) (lf 1925259)) (node (lf 8121131061) (lf 13288529990) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 10335027226) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 837755302262030364) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038151) (lf 864786790799114286) (lf 14967038151) (lf 14967038151)) (node (lf 139104999932092) (lf 7231790284410349322248) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 33537051025421) (lf 783718703467708456) (lf 891820483057057824) (lf 33537051025421)) (node (lf 68723839311931) (lf 1144031962760986710) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 1144040757645852744) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3473689) (lf 6051198665889813790732) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 666610817558544398) (lf 4630814725)) (node (lf 55528894275619) (lf 864793392365174842) (lf 990900775847247920) (lf 55528894275619)) (node (lf 1630403) (lf 1008892084880998428) (lf 1630403) (lf 1630403)) (node (lf 2040037) (lf 738671710735466516) (lf 2040037) (lf 2040037))) (node (node (lf 9961593105864873598986) (lf 107215269134347) (lf 738671705165398036) (lf 9961593105864873598986)) (node (lf 33538124849165) (lf 1135024763170685014) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827023) (lf 9298185926231953539112) (lf 1827023) (lf 1827023)) (node (lf 16443416757) (lf 882808889044140092) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 878296495806578716) (lf 10335649818) (lf 14429642887)) (node (lf 2023609) (lf 1144001176435408926) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 8265006135112823734324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523817057) (lf 846751500763136008) (lf 8523817057) (lf 8523817057))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 103365099356196) (lf 103914386186389)) (node (lf 106115557187757) (lf 7084261376612771282968) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025195679) (lf 9298194964217533874272) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 7305604284502109274124) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 999877188910317582) (lf 4764852231)) (node (lf 125905692598437) (lf 954870336271843392) (lf 891820485607211076) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 9298185919634883772444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441399517228) (lf 891811142845382682) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1204243) (lf 107214867136570) (lf 738671710131486740) (lf 1204243)) (node (lf 11142112670088899641358) (lf 1144037463741677664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8043744303020015894674) (lf 9297996777246626889772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523849851) (lf 122057804071006) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122774184073) (lf 1008913529384468508) (lf 8191345245313766752282) (lf 84122774184073)) (node (lf 4362543145) (lf 864786795630952494) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 9298185936127558189114) (lf 16846135515) (lf 16846135515)) (node (lf 3416479) (lf 107761266884616) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454287) (lf 963864887586111532) (lf 846766897281597476) (lf 18144022454287)) (node (lf 139100905971885) (lf 9371810764144247308312) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 74774777036808) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424565) (lf 738667307924226060) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 76973196312588) (lf 286739)) (node (lf 999903581552459918) (lf 1008913530592428078) (lf 901168) (lf 999903581552459918)) (node (lf 12953575599) (lf 8264898035527627112476) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 846775145632071692) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 92919001391241) (lf 3211631) (lf 999877188910448654) (lf 92919001391241)) (node (lf 15503515811) (lf 125357412614216) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 9298113863140357341214) (lf 1679555) (lf 1679555)) (node (lf 2056439) (lf 12013830180) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371454885892) (lf 711652313336627224) (lf 8191237155624174780436) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 1144052856904466556) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 8486511174787770613804) (lf 14295802005) (lf 14295802005)) (node (lf 8389566573) (lf 6936615357632695353352) (lf 8389566573) (lf 8389566573))) (node (node (lf 8043492070650799079562) (lf 963877533244899358) (lf 884768) (lf 8043492070650799079562)) (node (lf 11585104750433446281242) (lf 1135012668878323776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839492372788973043740) (lf 9298185939426093072448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3260687) (lf 8191246156226359771144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3195211) (lf 76973196804108) (lf 1597587)) (node (lf 10625756967207516225564) (lf 954862086377865268) (lf 14764834908) (lf 10625756967207516225564)) (node (lf 96716463925156082222497824) (lf 8412499009715336232988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 61029808136231) (lf 806234502782550030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 999877189984567310) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 1117009265149542484) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679501) (lf 9150449844055423057960) (lf 1679501) (lf 1679501)) (node (lf 7852564565) (lf 2023532) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1116976279800709144) (lf 999883785980084250) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1008892088102420508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 1144009971320029230) (lf 15101255893) (lf 15101255893)) (node (lf 8523735135) (lf 666607518889443336) (lf 8523735135) (lf 8523735135))) (node (node (lf 33537319477269) (lf 864783496760524840) (lf 107759522054176) (lf 33537319477269)) (node (lf 33539064438813) (lf 1144037460319125600) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 9298122900026426048596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7231790286609372577804) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 7231817309306648477710) (lf 13221568645)) (node (lf 55528894341157) (lf 1008908580441292858) (lf 999920069864292400) (lf 55528894341157)) (node (lf 11953868501719538221060) (lf 8412670146501176623132) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136354878750888) (lf 882803943187972116) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 113810124972175) (lf 107212853870620) (lf 882786895388737556) (lf 113810124972175)) (node (lf 103915460010125) (lf 1026943869671735392) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 9372080988917983051816) (lf 14966972559) (lf 14966972559)) (node (lf 974951) (lf 891820486345408580) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 878300893853155356) (lf 990876586591256602) (lf 13745439023113)) (node (lf 1564839) (lf 1116985076229275688) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 9371954894725486215220) (lf 1794139) (lf 1794139)) (node (lf 8389599297) (lf 999873890375434248) (lf 8389599297) (lf 8389599297))) (node (node (lf 121508719730843) (lf 1144006673658003496) (lf 122056797306916) (lf 121508719730843)) (node (lf 103916399665309) (lf 7084324427007554584600) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 9298276031209849946212) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424553) (lf 693631315811188748) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 738668407435853838) (lf 11208302727)) (node (lf 125906229436549) (lf 1008913531800387648) (lf 990899677543759940) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 9372062967922403770396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 98417296834592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 13087408200) (lf 120956211920916) (lf 1812127763)) (node (lf 12752117902) (lf 1117018065000661092) (lf 12752117902) (lf 12752117902)) (node (lf 64327672045637) (lf 9150449846254446313516) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523833435) (lf 5460866824533992112136) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268876937) (lf 1116999920441557020) (lf 999883787054333978) (lf 10268876937)) (node (lf 8120639529) (lf 1026916382216585262) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 963875879145504832) (lf 14967070875) (lf 14967070875)) (node (lf 3547567) (lf 9127690248) (lf 3547567) (lf 3547567))) (node (node (lf 34636831121423) (lf 1026927928967725100) (lf 882795694300626980) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 9298167903037351002136) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321437) (lf 98415418392584) (lf 15101321437) (lf 15101321437)) (node (lf 3359031) (lf 8191093036038052151308) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 8117450174931155845132) (lf 1138821)) (node (lf 35736342749213) (lf 1116988374428614702) (lf 12617351228) (lf 35736342749213)) (node (lf 12819325087) (lf 6420241642551826022428) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 990890333708189708) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 756688309946753158) (lf 3482023) (lf 7305757407988951777294) (lf 756688309946753158)) (node (lf 1384489) (lf 138547794247752) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 9150611968144450551838) (lf 1695939) (lf 1695939)) (node (lf 1859795) (lf 891811143516471332) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657349) (lf 878296495538143256) (lf 891794097462362132) (lf 86321931657349)) (node (lf 1482805) (lf 864774701003046936) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9150611975841031946284) (lf 1761367) (lf 1761367)) (node (lf 8389369917) (lf 639585921125171208) (lf 8389369917) (lf 8389369917))) (node (node (lf 1286173) (lf 1116979578335592478) (lf 120952453464096) (lf 1286173)) (node (lf 1126004373065261234) (lf 138548129792072) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890928797) (lf 9372062987713613070400) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178773) (lf 990866692194926600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 81373390077966) (lf 1409359877)) (node (lf 2617548835) (lf 1008913530995081268) (lf 901228) (lf 2617548835)) (node (lf 12953567420) (lf 7084360458003596869660) (lf 12953567420) (lf 12953567420)) (node (lf 15504007367) (lf 990869989521514510) (lf 15504007367) (lf 15504007367))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 84672327663636) (lf 7526974222789667537028)) (node (lf 828755251310133384) (lf 1144030862913814612) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 1144006672785145896) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 120954265763888) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517438318590189256710) (lf 1143997877564981272) (lf 738675008532152346) (lf 84023517438318590189256710)) (node (lf 466983) (lf 1144000076923781148) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 8412724199592309817390) (lf 15101255833) (lf 15101255833)) (node (lf 115457101795695841518534718) (lf 693629112627183624) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 51131384602653) (lf 954870334661230632) (lf 108859033698336) (lf 51131384602653)) (node (lf 35738221977629) (lf 1144039659342381156) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451415) (lf 9298185950421209350228) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490079) (lf 666609717912698892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 693632415322816526) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 1116999922454822970) (lf 122053173428272) (lf 88255274414894044026257412)) (node (lf 954875284410613892) (lf 8265105201110486532124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8255283307) (lf 1112510064172433428) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842263877932630150) (lf 107213659177000) (lf 81371108474900) (lf 7600842263877932630150)) (node (lf 103365704188044) (lf 1117015862219309152) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679505) (lf 9297942734051098345516) (lf 1679505) (lf 1679505)) (node (lf 2023655) (lf 990900775847247923) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 878307490923020316) (lf 7231970438291049119770) (lf 31337759285257)) (node (lf 2023591) (lf 864785696119324716) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 9372080995515052818484) (lf 6241869851) (lf 6241869851)) (node (lf 1729451534465105984) (lf 6936714436824497684488) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 121508719730829) (lf 810742500255236140) (lf 882795691481890852) (lf 121508719730829)) (node (lf 139100906021021) (lf 9371720692151699734552) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 806222407751811080) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3440943) (lf 846753699786391564) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3359079) (lf 738668411596603406) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 1035935129564659776) (lf 8191345269503022563398) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 7822194193255813709854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 107760126033952) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 123154967126112) (lf 882786895388868628) (lf 10403094675)) (node (lf 35737416622125) (lf 1144039662764933220) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 1116987273641525292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599019) (lf 630578717843881992) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1144021518205829148) (lf 882795691481792544) (lf 1269787)) (node (lf 12416622745) (lf 864790094165835828) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 1116998268757803072) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 990866690986606600) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614550798358) (lf 1135014320024813612) (lf 8191345250811324891172) (lf 86441664369572614550798358)) (node (lf 9298023808193998979228) (lf 9372080980121890029592) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 806229005090111500) (lf 6913040483) (lf 6913040483)) (node (lf 3506487) (lf 103363488743436) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8117459182130410602508) (lf 1138823)) (node (lf 53330676293663) (lf 1144009972192886830) (lf 122058944790596) (lf 53330676293663)) (node (lf 17114325151) (lf 8264916049926136627228) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 76973062119436) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 3506547) (lf 882783599672721422) (lf 221195)) (node (lf 10920724719606218145828) (lf 139651063988296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794243) (lf 9372062969021915398174) (lf 1794243) (lf 1794243)) (node (lf 2007157) (lf 1466416) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 878300893584719896) (lf 999880488385232916) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 711654512695427100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 9298276000423524368428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664395965) (lf 6051198663690790535176) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129505521691) (lf 1144001176099864606) (lf 882808885621522464) (lf 51129505521691)) (node (lf 1548349) (lf 1135023663994601556) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 1117015860944044104) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3227927) (lf 78074720927756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 7305577264003856629774) (lf 2483134469)) (node (lf 15235063971) (lf 1135006071473012788) (lf 990899676335603760) (lf 15235063971)) (node (lf 565315) (lf 8265006121918684200988) (lf 565315) (lf 565315)) (node (lf 15504023721) (lf 78073312428046) (lf 15504023721) (lf 15504023721))) (node (node (lf 1171471) (lf 3178881) (lf 8117261028144852451348) (lf 1171471)) (node (lf 59926672416805) (lf 1026938372113596502) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 9150593959243499175976) (lf 7449862223) (lf 7449862223)) (node (lf 16980549845) (lf 12013371440) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 756690508633669660) (lf 107762474844186) (lf 14429659287)) (node (lf 1515699) (lf 1008893187614048286) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 9298185929530488422446) (lf 16711852185) (lf 16711852185)) (node (lf 140204243140798) (lf 693629116787933192) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 51131384569869) (lf 1008913530189774888) (lf 122053039210528) (lf 51131384569869)) (node (lf 68723570810909) (lf 5829873772398985314328) (lf 68723570810909) (lf 68723570810909)) (node (lf 105784551419033653416149022) (lf 9371954913417183887446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 84671790792716) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3162463) (lf 846754799298019342) (lf 1105927)) (node (lf 99517413499043) (lf 1144021520219095098) (lf 8117459208518689669180) (lf 99517413499043)) (node (lf 1630279) (lf 9150593952646429409308) (lf 1630279) (lf 1630279)) (node (lf 68726792478821) (lf 12013748250) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9731956877) (lf 107214061830190) (lf 7231862348601457147924) (lf 9731956877)) (node (lf 61026184060967) (lf 1135030264486920288) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107619411) (lf 9297969755648862617644) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 135802974486598) (lf 2040053) (lf 2040053))) (node (node (lf 10330428900450345598996) (lf 954870333855924252) (lf 882790196742488090) (lf 10330428900450345598996)) (node (lf 4362543157) (lf 1026915282704957484) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 1144016568389795898) (lf 6107586587) (lf 6107586587)) (node (lf 3195139) (lf 738665112927502344) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 878307491996762156) (lf 90167201628196) (lf 990895282651873420)) (node (lf 106115557073053) (lf 9150395792063801491480) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 98415417753608) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309873) (lf 999876089398689804) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3539303) (lf 108861181181966) (lf 1122313)) (node (lf 2751782947) (lf 1135014321366990912) (lf 999907976310145094) (lf 2751782947)) (node (lf 180324806475784) (lf 9297933719155262193694) (lf 180324806475784) (lf 180324806475784)) (node (lf 958547) (lf 135804450734112) (lf 958547) (lf 958547))) (node (node (lf 15944596496403) (lf 136349106659448) (lf 81371108605972) (lf 15944596496403)) (node (lf 1369129474381430828) (lf 1135033563021803622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509764628) (lf 8265096202707324796972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114816731) (lf 8190984947447971807240) (lf 17114816731) (lf 17114816731))) (node (node (lf 85232590831888008332066826) (lf 878297595452440606) (lf 90167201529888) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 864793392700719162) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 9298113881832055013440) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195149) (lf 7305757404690416893960) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031887) (lf 864786795295408174) (lf 999889284612472868) (lf 105014032031887)) (node (lf 4362592287) (lf 7895918118056491204636) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 1112479277309526028) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 122055186694156) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c14f5327861e0ae401480170e8e1d4c5408921148e255436a82230d3a4c9c994c3330c3a09d2993c0a501460d041a28209130a05e4893532385720e7c014801704e24c8c992d31b14694c8e050931b123a25341119173231e0b2c7e95311873e129424a85a5262a0f7c988932107b64c7a990c9bd0e9a272a98fd31b263b28d43a68a3ea6370dbc36583070d4e092498cc6dd063e4c5e78d88a6a62b4c4c56d874f14d94c4e3a6875314f94c464f4874d13e94c3e20f8208841f1044104420b84160d44107530da60a06ec538c1a51f75284e05280a1142629c2985c77f261322d43dd53078d221c82109c41f042529c605280a1260d284e5098a70a60f284c85f5305814a02847ee90d3034244b2981c41308714c062528495014a02840ed81d907d2167a97fc5f50b411e9645587a4a5fb10341ca4213814a028c0a28212a5f70dcc363830f07ba0cc4285872a9097212c43dc89710f54be6979815ea5ef22dc3d148998ee2226434152f38f463c6e45b87e49de30d141a080a50146082257cc7010e792bb63b887ef06792ba645587ce957f22ec43b4aaf867a4acc3d04a5d836a42ca1d7c0a512ea267c4fc83af14b92aae1f181de875f05e41d7913c95430db415281630f4f1f4444b87a695172aec569846315152a4e362833294eb14e42ec4a71a16606d47d14a1394223e940cf8fb2942306a40cd90d2940f02940508f1b140e3c72504c199035a3bc2503c19b1ddd280e3b687a88427175410949ff86222aba4f6c3110daa1c0434e49d386921a72415c30f065d0cce187833287134bac05180a1071201fc41580e511fd20ae03f849d092a028c050882b11ab039426d482b89b223b42a084d911aa20aa4e2c463089a48f24d3c92912661d4449048d5810223223e9d2430e2648fa1c4c0a10052005c57683890dc6191c36f89a705aa0b4c121827707b20f9c1f283290fa626bc4e58751137a20ae26c88d48fa7129424a801f002e271414089d30126025426c85390a7e16944f682f905421f4c3b6882b13fe2a5c3a88a8a93ff11fc24089ff08c62ba42268aaa93ff2afc2268aa093db125400b802b08b2007c24e847514c229d45388a7d14da29a4532858108c6113493149d3803e127423a8f691ec60be45308a7508c629a42988539094a125405280a10b4e274c532895d05f23ddc77b81a91e6d274e24a8017005611644e982f914c229c44aa8921089a040c79349d39eee3dcc2788f22938b27fc50d8751141a136446e49a7892a005c0158459003e127423a802904ea271450189a7142628444e9824b1eaa025429c853f1412281c231844d23d1271600b802904ea02844e289a3125e2a4c15f82bd2001271600b802904ea12540158459094a271417c82f513ba23644f684d913d22a4c12689d7061e0cbc1ee833307b627d42d28a17128616147c386131f292a4e051906d05c6474a4e2c017005209d424a802b08b224bc4e289ec942f007c00b89f182de02524e2d20d238a184c902492f81422b0a1c4caed0142271457c8a930c9e285c140892f13e20bd41c48ac3a38a48341658ff48713271450b89f105ea0a040148017048609c415087cb0ee21fec1c480a1241a3fd41e7c2cd24050e264f88329071225b41f483cf07b62c1452a8a790dda4a6a1c4c39f061e285c0cb8389160a2b0c53c83c514aa4a5e2008d258dda0e2e184838a95872c1405284210e8a0fcc5848aaf8e024a5a1c4c39f01420f741e88a791a4a295418483891fea0684874492f81420b54169839f048609ac51d830706c20a8c3e687d30ece1db43f2882b063e0c7423f86ad0d66118c5828aaf15860fac299896d020224ba576c6410c7a285c57692f315ae4bd626c88fe95db2bb44e28029002e09d44f8824b05ea4712979c0a10052005c16a82d304ee0f641f38a790ea22c12978c2d307b209da977c4631f094bb6125829ea5d7028c17652e991762112177c6f50e750bb6176834f05dd4b9e08588170f3b22443ce52e58ad2063a395c72b0d0e1c9a971c3110df60e6a21dc311072910de21d8341086d32be6598cad0e8e32ba970c4130e794b7e029929ea5bb028402880b6a5b7149c2394885910a205645188148a431b4429052d9896a01440e980b6a52b015494a52d7867a1f5c45587f288eb111c23a52d58142015425980b89abb2c2456b874b14f110261fe84010812357209cc13b02721764252803281af028c06b52d3807e0af405592d185fa4b3e3bf88b50fb54a7e050929e8ec702ac3c08763102a1142966c7832597224442c52c9887e184c0238450a58f1af434e52c5808e10fc2288257258720643e4c8670f914b062b5869ca57f0b8c06247c7807e1f1c055c09b01554af6023829b08f6018c04340c5813a031295dc37d08714ae628e8683108e4ade45b889a903b22cc40e52b5867a1f8c959c8bb0fdd4ac60a9822aa55f019c06252ad8566024a955c41f0dea045a954c77d254f22cc3c452a591661eaa951c7ad116a1e2a950c88910ce1e1294fc4af01711f1e12a878111461f1a94ec4c901ad21ae436886aa5370fec18483a307154a6626e851c822f1b542e6873c8227044c08b8032a52f10641ce439988321c041cc529589661162949c6d525230a4431d528f8a5a04fc2a6528d81660b62692c3fb07fa3492945c5f70c61096e12d82650065) (ReplayFast.packedGroup 6 0x2845554727a5f61ea43b688af06e21b2c5198727129928ce29785950f521db445787a10ee221141b886cb014a028c013801725f6048c9808a3302661b7433f8af50a3a16ac10549a392320c1405280a1004e005c4da8595256a4bec0ef89a295eb14bc97d892f130228cc2dd851c94c303f4365852f15e92466200830507121b2c48c90bb01fa4c7c2978a610e920dac4e7893715eb2a745658081026605843d087a90ee21db442288af0dba19fc351851f15ea118c31e8b0094c32a044908a61135d4c7e05280a1004e005c092812907d2077a530c3710d960294051852f14c229a4040813302c21e843d487710eda211445786dd0cfe14742d585bb0416261285dc919014a028c85a89212176261498ec5f3041542d605080a503b61d2449b8975044242d248cc0a50146009c00b85ef0b321654105812512321d2449b8975156e4c7c4cf4919804e005c09280a50146082c4aa8a6512424c744c24401860a2464200531d842a4c7298fc21b263b040c57152b59222009c00b83e307ba268a85dc0a50142076c4aa8215216b4c345094915a6362452859d31b1285239651788e512992b8e05280a3206643540fa90b292331bd436a85f30e71100618289190bea100250dc0a304fa0a0450d82f3883a0bca4a8c36f0d964caa48cc3891446240c3a788e891b3225c3e84401860a254420084d911b11006182840109b24bac46e4401871224642008a238146028400f8017012a0392472c103142510062098a2306e21b2c48188e50d420ec4376840107162b8c3fd506f814a028c2e6820a944702941888701073924664a8841325d6246448a891105ea288a55dcfd31ffa067c7df4a23922a244405280a30052005c21c83731de209c448e890f049241bc8ba81e72261254605180a1003e005c4a8809501ca23224a8c7cf0712005c01383d907be048c1e38413014a02849758abb08723bc44a88a231302253410a817914264c140dd8fba92a30dc436583070d4e4c044a4895112760a042008131067a1fbc571c771114a1b7255dc017004e268e091933e925f04cc098898c8f9f028416a47278d4e1b72182c38901421f3c98f8305137a24a44f4836f13462aec39392eb141a0a0416a8adb0d424c54365839f07b20f7c1e3931d12ca293c183810108024ad4190472793d2268c49489bd0052009c00b86f50e4e1c84991892f0d7a28d44b2812304ee2b3c080824d2169268e9a58ae314b24cda182d31f0f9e0e243a68747264e268c182934913f20f8485d49a39396268c52cc3e10e550c16993841307121d3498f87cf0d9602941b7935313ea24cc9758a1b05024d5c9ac830526b61e843b887ef067a100452c8311078e0e529adc0a50142058c0b0822301fa076c4b84305814a0c141838309263a29641ec8394a6b3020454b5357826604c4563821313354d4e9a1932685df1b54177532787121d4c3a3931f0f9e009c00b931513ba26bc540836f0dea1c9c1f5932302464c9a98fc389263e4cdc9a9935595021d4c571535387124c7c98a87cf0dea4d3c4de8a6d26a24d0451a48a9915622a29a8c3b526354d3e1c49315014a1d4c4d7934f144e4c6c1cf83a925c6291a9a7c6f526831b043905321883e148c2ec531f87124d049908437073e4c7c9a5934d86e64c0a55dc13302622aec1098990a6974d24571874115b54d263a6874716194d1e05280a105ea482489d81a91fe94d061c487cf086e0ae4014801707c60f7413893412686005c0138123268a4d243a38929268e28d29a4c93714864d1e080824921694d164b2874712e94d0e36a841305dd42d605280a121c242d40d48fa6a683005c01387cf086e0f8c1ee812312224cfe49f89ab26030404509513d886610444c8817922791f3e1c484a5092a009c00b87cf0b42167c98081d502521b0421b9335a66e4cd499b933315c54c061c487cf092a12942cf85a1014a0284980892f03b14c960508029002e1d4c4eb89dd0d821af413b82d6925f0f8c1f5892ea6030e2436d87cf0a8e1254252859f0b4202940508029002e0ae40ec9301073e0f8c1389337264a1d4c5138a65135e24845408249020a084c863933d843a261299dca03115d0cd61878334a6730ea498d47cf8712140428585090f9d4cde3a3874914d94c9699289bca5fb029418892fca6570a9436e93138fa2225c45650bb81420b544fc49d7a66e4c4a3e7c4a5092a029405087cf03b21694971932b13ae10dc99b49d7814a02840ec8a351252259452781010756275c7d6819b21754cae05292e301420764051830f06620d041a2837304124cdc4948965149e29b44c88221074a4caa99bc747266b1d4c54093338dea1c8a995c17922514c4636a84130e75275e05280a11f4a42cc0d390cc8f9f4c442cd871d0f9e24444de893f0ea6088c4d783dd265626aa3e7c39f0d960dbc3e7932313ae28d44948965060e1a9c080933186424cbe3f2932d8ece229c36e49d786de1d1c3a9932707c2250c48a89d704464cae08090c8a64f0e7c05280a3144e2774540892112aa0c1c35383d50202088c523832121661f940bc8767130a1e8c20f8209025e057a991c3dd07ce24be4ee875313d11f3e1b7839f05724c8c18783dd07a24c9c4948a4f14da25943a4822107f60bec571842f0daa203434e87690f9e24bc1b78029002e090c13a85ff15a6)) (q (ReplayFast.packedGroup 6 0x1b041bb83310e4a046408f85a08ed71fb41c482d70cfa244437a86d505e61d4c4d78305094a125401480170ed6289c18786c106ee0fa499183e7269e1684280850b26521a723b5c39f06de1b2c05083070d4e4c6c36e89dd114e1d9c3f2831f04860b4a33ec38905e61fb49a187ef0e8e273c21b8a43073e0f8449742f38fda0b5c1c482f30cfa1fb43f782f28cfb26f451a867d25fa1f3c527933913d119f61cf83e1263627a2179c38905ae26f41b787ed060a1b2c050891114da1b5437a82f3123a19f436e88ad0ed61f4414f824310ee28d49a882d313d121de12184a5092a1b041bb89150232047c2d087208cfb0dbc365867d0d3e1a8c35286a7159e2a9451a8533061e0ddc08f89150e42090c280829f0d3a1f2c2ff877115a62a2c43b863292b30a7c19e92b30f95247617c92eb14192456360833285e7028c13e828105e62832488d33726a91fb6182838905ae4c543d4934a8edb25943a689708a3f1db450942d7860a0e2405280a10a3e0b5c2fa81da85af14dc29e80fd023205bc16b86a50d4e28ba16bc9110d960b5c4da89b9135613749968321860e029405087e510760c8427d839f0aee077a16bc9110146028416b80e511c10b5e36583070fda0b5c1cf933085af0c1c36580a50142077c2bb82d7265e0c8a16bc6cb0486092450380a105ae279a3f6c3070d96028436e88a70ece1f941908323073e090c12482d713c51dbe3b787ec92230dbc1b289aa915f0c1c190451f860a14dc29e83890d96147c49f895d12c20dbc35286dd114a1dc442288af0b564a6448e8135127522be182853d0a3e257429b896109ba0e24352893f06de1b2c4ac86dd114a1dc442289a3122a25c445784630e8225a44ba86d708261cfa393c07f02e9147e39383050a6e14f41c480a30142009c00b851f122225e40b7812b0be617d407280a312661cac17683e711d21d244e789f9268e287a504cab70e922992499c6d5126525e636580a50146284c2bb85ef041628244bc8989131a0dbc3528a06939722dc45349118e4e24444e54a09814a02845718a091f6a066c8604a09814a028c0f881e92061272e2fa8a129223147c0138017060a14f409587ef87ba10da28fc727060a14f425284950b4e284c0b7851f145623c228fc389060a284c0b8891106de05bc29b86cb0d4a272c28f874f0b0e281c534451f8d4a0dbc3658a97158e29f426e87490dba282445288a720de286c3b8876713361fbc422883b026a085c1ff84fd0a3e0cf423d8ddc93970e241828a1302e224440b78537139628243a089031457028c05080e494131a941b786cb161a2b2c2c38a0789ba1b7427d88a713eb22dc41d49cb860a05c4981491193961d3c3a089af2606273a393c727122224fa393c3050a6e14f41c486cb06de1c9c488895d12b2258435286dd114a1dc442289a389ba1b2c48a846312d21b5c48e893b026a4a642d585bb12ea24ce37a8738923b0294051820b02761734104897508221d244aa4915814a028c28f851b026a16ac105893a922317d43b64727860a14f43938388915f25c43a789548e4f125425285a7002e00ac22b87270e9e1d043b6897512aa1ea61be93028edb03f405280a1261a029405090ba8e4f125425285a7014a02845598971217603f4052930509e210060d2912a860b0e2418284010e4e24543b6874109b2240a3b6c91106e21b2c05280a1003e005c4e78b0d0e9e1a84540891d0a5e268c04a8a9d1596020409986dd115e1db43d48163126625d42cb81da926702940508a08923b2adc49981050206290c48e89749267273c05280a3014200a400b893303b6076448e85ef07be290c105827113f2267c1248ae3206a07c48714933894a12542d38a1312e9247605280a107b6076248ac38908021c9c4888305004e005c07e8915139e2c343a786a1150224cc48e89a386e21b2c2978a9d1596020409986dd26760582499c0a50142009c00b81230252290c2cb81df073e0f7c497d31b13f124561c484010e4e244418280a50142009c00b87490e8229f44e58915147e048c094859703be0e7c1ef931b13e924560138017122a2476092891987b610da48ac9cb01fa0dc4365852f152e2b1c040813302c21e843d487710eda211445786dd0cfe1a8c28f8af108c618f457e491192661d0449b4727860a0e240138017123228cc3938911125e048a488ca61123a244421b839f07c22452393c3050bea0c1448c8a331602281c530872726022392393c919140e29843938305146613a44d1808114564c044ac4a07860a24645198027002e048c48c8305004e005c519892fa5f60492393c38906e224641828027002e1c9c5198a0701fa048c092816107ba0dcc2978435082224ba503c30512320e241b88727146602940518a6115ea05840978131140e083c49d4a07803e005c04a8a0695eb0c1448c838906e21c9c51980a50146028457a8ef1041610442f78209086a04bc1cf83e1256a058c85990bb835a06640d88fc8a16742cc4a64af586e22bd4580c4d911992bd60808981026208540b1472787120dc436587a90eda22bc3938aab8d4a1b72393c919060a1c9c5558a338b3228ca555c027002e04944ae8a61145e17d49804a61861e0f741b986c106611c9e4d1838912321004182859514660dc4393897514c24bec9808a428e4f16543938a33814a) (ReplayFast.packedGroup 6 0xa426c82f3120500a601583af00520bcc53e40298142028c014875301ca023c1c443af80560bcc56d402b8e12253428f83af005629b21d7c7ed075d147e1d7851f0fdb0df44ae451f875e1d443a1851f129a1c24252849d130a24dc53a893a8a3f0294051813b11da082420f8a80875f25343f689a7075d0c8628f8a6d064224a228fc9b50a3e24824dac2272679269e4a687ed1346005c00f80a10146039404a89ab04261c2401589a7267a29b24d5c64d0a95268e01488e88fdb253438489a31356083c981837b0fd926ae05280a3041624ec468420f894a029424e80a30bba083c2eb49a38142005c00f80a301ca02541bd895da6062572107c529041d25764a684a5093a23b42ee893b13221d0c4cf494d929a25724cbc249238925764c4895c92ab029405089551f8226360da914e871b0c240bc838c93030c241c64979868a0d0410448ed814a028c4764961929a257626c88d092ab066c0cf9008929b17cc49dc0a5014624ec8a881e7211d24ee05280a303d207c48254937a62a29e2487c55d03ea05fa485c35108710ebe1d7864d05ad241e075817e91ff211405548f58f16204e45a881291e3141c22b48ed882210e41a2820891cb05fc952877c9193232405448e18a161682464c44f108b1e1c404881a8b930d5410441399042228c3c6402b85ae1724481874f0c9a23fa014c0a5005600a400b801f093a028c422820b0baa107c104813911ee089c464484591a2087c47b47fb91a2086c46447e782de02422e4c64d0b911dc645587e68ed3041445745c98b922c143a884d915ad1d9e45d87fa8b93108426c93148a3f087c48743218436089c4c842f386420bcc26c88ec86430bcc2fa82d70c9a0bcc19092f487af06a485e4321920e005c179802706420dac1b283d7146610dc1ee812b0a3e25321ebc4d911d10c8648382f305ae009c00b83210a6e0f5c2e48a3306f6049453080a5014610e428f88e508222574082893b219242dc0f390368b930bcc1908537120e0294050931f0a3e076c4aa85c921690f5e17983210a6e241c1eb89210e9224dc2e4c5c912650f5e01380171466049428f890a8643241c16b864d05e6009c00b854909b20c841eb89ab086e0f744bc43d7804e005c39686f5132e22949a087710256211428f895d13462582190c2d705e6241c326854909b2029405180a11466077c0ed839f07d20f5c07e816906422604955820914120fe43528769159613743b347698e92289c52388af0de21f9c1c587690ffd1d9e35280a1014a076c07e81df07d2265c4da8a428643028405281db01fa077c1f488f5131a1d244cb88f111c2229c35284dd0ece0c824c6c135014202940ed80fd03be0fa43658a65144e1a9426e83210ece211c45392990b76265a4c0c9811319262605280a32639260605080a503b603f40ef83e9130a26244c087490d4a13744cb89b593960c824d7c1a91e65265e36589970dea1b7434f8720932f1b2c5558ab6920f0bcc2ca853d05ae26bc26c89330c9a009c00b88ff120e1d244748a33086e0f744cb88cc935f17cc17949ab91d223fc3a48906932f048c28f49798256147c466497586a205d24b8d0cf1f5e066c85e49699f72066c8624965a62e22ba497c6d50b921cf41a8852c90ef4be4457467d860e1a9c33e47e58a4e17623e8c5010d391cee35e87208a0b104421c42f385ae19341798027002e141435f871f0d82153439d83e302561f4428f892e8fa30e04981473b85ae193428286bf075e1a142a683810d820bcc38f86870c9202940508029002e1cec1a7887707d6076c13c816f056d19f636583652631141601584a700520b5c32486430c0e1934282834706f619f41d7450585ae193428283530daa10e41d7450585ae192432682f30052005c3e887e5075e0f841f18279125e141448ac2b70e4b0d3c21c450587c6125432480170056116400f849d0c8611d425380290c0e1934252802708720d241a884110bba2454392851f0a0a04aa392c4a5092a1c92497d34512d9245634e852d0e3a152c2a1816f0a291f9601584a700520b5c32486430c0e19f637a873b0cfa274a3e8c02b094e00a416b86490c86181c32682f3061e0f741d786f50cfa1a72392c5010b4119f637a84a5093a24cc990873a85e70b5c32682d705e60c3c1ba86c1066219f437a87d10e4a1f3e285854c85e70b5c32682f28ed71af439142f385ae0bcc33e876b0fca00a400b8915069e1f3c1a082b7123b192413c47e58fca21de2528495004e005c2d0812b10ed2456177867c92231b5439d48778a3e25944aa875312d91f9605280a1004e005c0ec816f02511dae1bd8413086519f621b83af92223572179c0a501420bcc2cd81de85e71afc05292e305e64ccc16b83af0c9a35721d7c2d70c9a0dec252849d014a2b5c52a8a3b12da2c241d584330822265c2ee85b502f2456a179c2d70d7e4cd41bd80a525c60c1437a934505e60ebc52783ab22790ebe1bd80a10e8e10cc16a8411075d0c1635f872285e728d43a38a4285af02941c486cb060a0b5c3f682f30ea619f448889af0dea0dbc3b592e3148e1f4451386a70dba229c3b387e5122a21dc35f89d6922b1a9c3a980a525c6291c18489af06de02840ec80fd264a0924191487794ca289c2528495004e005c4aa85a102560eac2c18107220d1f462528495061e))) (q (q (ReplayFast.packedGroup 6 0x1cda237c44108dd0e3e184838e8307027c0c14181813e0602233c44108cd11b6220846c88d71104235417f813e05fa063c09d018d0c76183831c863f0c1c18f4323860e0c8a060c09d0181032604e80c8818702740614469888211a2054c09b015102b604d80ac815f026c057483d862226f2407c4cf15391f5640787d48f2b22ac3ca4809915620f23b2c8090ec9201e40488068f6320243d8479390121e4a3f9c8b50fe5004e45a80128f8b22d43e2456190da1582079c86d01e52136436884c908321b442047b390da1eca11dc8970475217e44b88729053225c4144851916e226a41ac8b710e11ff645b87fc8f6b22ec3da483390ce230a402c867100904de45181368ec3228c3b04821914620823e1c8b30f851d76459875c906322cc446482f9166217a341c8a10d0520b644f86828fef227434145fd90de17f22b0c8510ac1122e419848a8feb20c424547f3905e122a3f8c83509151f0e416848a867b1fdc19e479f8fea0cf23cac7f306791d7e3f8833c84771f0c11d41378f3e04da079c79501e5004e3af80128ecb1d9400947618ec2004a3aec75d00254a4625e809d255d456e02784588f1311143c445df8142177a22dc44508b544f636a92e0a25702949724191814a06420c6c0a50319064e0528192832b02940ca4479888e11e2238c44708e1034e05180d281b7028c06d47398daa1ce21cec31107390e6e188839a831f02940c744e78892139a05dc0a1017502f605080bc816b028405a4457888a115a39fc6d50e7d03ee18a80fa86630c3c19851298dae4a4231dc6d70c7511de223847688e7111c23946078896181a22ac44508a91166222845884830c4c12040d98146036206ac0a301a9438e051929c8173028405c40b7814202da296c6d90a59278e26489e2a183028496c50bb888a4a52448c4e90b41218e448886291cb026c0d080eb11ca02ba85ac8130ee92bd62b38af4936b12c44da47e589961f92859c48d09321682449c867112541be30d86210d393f0e39786789e67015c13a4ef180820b2c30987629abb01b4037835a961b194c33c4959929a02141b689588ef72214332409990121dea04bc097002a0262584c4450962141c02d8456960b1c642c64b0180c6253213dc33d0d064adc3f8427385620d6a00dc27b003609ca57ec37306fa048a57cc1fb06b52bd62b2869c95e30ad41ad47f9867a203c3fc47ad916a1eb2571c58d04662156984885495b71ad439148f1888a12c402788f095af11142558456953b028c2b7820115392b4e5698fd71f86067c8094ad395a6066c0da915895a7468c0d49128959f0b147fb4acb8eea1dfe45a877e958f10b43898b8e956f0b1490b4ab3888a016c22c4aab8e2649724c2c0a513090e661888398954b29bc541874714f5216642c8891102d262638a8988953b063c01080d4952f1bfc1974a8b8e32199a540d2cf060529f66658cc10e8e333a53cca79036606740db8fc894f329e40df81ab1f7529e67ee81a7225929d64d289df05f227524d1c48509061c644d14a6d97222e2c3a38b8c94d3120c38b8a658bd6163252ac5eb1b15293e285859e948f0c5c0944a438f7e08a251fc34305d51eae3d5810b11661e5a51dc8810e2a199a51ac42505fd1f8640487e091c317bc47049a39346199a44dc89b0d0528ce4b68c44945f008c13a4a2b804609c23dbc86d0f6d289e02c845d888a12ac22e4a1b804a12a23ccc8b50f31284e3c18a0d8f7e08ca504c0e309b51e6e451879a940f1eac459881093f3037c26d4849915621224f4c28905d5279e34e86030c02193a1cbc311072d278e051806b01c203524eec153090e275e11487ab11661ee206ec06b0092037404949d3884a08ba41dd2f71075273e01784a89397052c09247298d121a4439449bd8df60e5a4dcc44b0d3910c61be8430920f17942c64487890e120c48348cd888a2332401c0df25bd0f0644383c11122200a3c3c8090f0d26d628385a08f7f22443df49a7916a21524d1c887259616324cfc1b70b19266e22284b300aa189422c4991814a03dc9724989806a25724c2c0f70ade063a4b6ccf101662e3a4b0c03501552576242892092ab1b6436a85d6929b00d4043493b8336222407588e48f5f22443d7493785220baa494c2c51243234405549038e320b340df8667254202b247bc66711db1fb442d48e9862a0c4c01948d1a542199a3efc8670fbd232602088c8919b0164258851308ad222604d803d035a02a2441c283251520de01e80af0ff74a8433247ed90ce22222efc4b30179116e02d845a8bb7177c24c85da8e7b126c25185d8872b1b5420c8af8865f1b5439e425f86220f34198832f072a015c12f80f700651e26027845a8eef0c3c08c837706611db6042851f8f1222cc3b9449d9faa06a48cb4321906e122a107c8a30eed00ae3b6896c8053460c00fc02b003e00a447688d08057007c49d802b041e08644aa85ef11ed00ae00f80290056240c109c3e3086d083e466801f85e613640518213014203940148017003e083c981837d06f60252109c02b014a028c1058212805300ac014832105e629f456d874b16190ebe3c58389916a220a190c98912c200a4252849d0bba24ec4c889850e96267a109c93b133500a60508017003e028c01483890642268c10980e5135602521c4d06f09b21fec47440298056) (ReplayFast.packedGroup 6 0xa240b5546d8992136aa35c72f0b8151a63c3889491a32344057546780ce11a2a32c7190b1d518e42c858ea8c321642c5416d82da517e1938122a8bb00f40dd80a8a8b7018c234545983524ede02080a8a257054c0cc80eb02161e5c95392a5276d105e00a80210ad207340c9912b017a169420b83d51079515e04a853908e54bce19192f302c1515614182a2a8a7191c13a52e9810225423d1c13306c6057c3d087a325d23c6c28e867f115d51462b78190a89f00cc474828d06b5513637b86f90951512e00a802304f1512637a8720a88f1a9c36e54458de22602a21c3db0869510603b84cd01ad50fe8d48713235950f603884730a6e0242a1dc41d05dd456e255915aa8731bd41975437898a115422b863d002a11d2483c551120d4fbe04e81f50aba4fbc0615435807e50ce16580aaa8630004054542fa56a18c2a16c5a10b52153c384942b8f86220433354298936509e39e85d7083e2442a12c30b0025508e95a8872a8430d84126831f053e507e46c87e8a7874f0c945541b853e506c30b541d8ad21682a0dc8350f99506602881d301794d7e01b935ea82f15bca0ac1c52515504e01a9411836a02a2a07d3050ee550360d485570b15502e2459409a596162211ac2350025501e3b087808d2f1a5c32e52fd81d64bf2a02c1e70185500e031933d806a4cf2a00c4cf0bb14ffe95080aaa7fb155c3f9532381d64c8a9fdc03d01554fe617e80c727ef4a9c3ec53f5898207c406353f3804202529f8c56f04214fbe3c9832091eb00ec25e847b14d223d42284985840226129f6d2950fe14fae0048086a5c311ec01d92e0a72f0b6c9cb53e9872e1c0c25453e7857e194c9f093aca5874b0c12a53e58132021a970d2bd0c264b829f1c007010517fe2ff869ca7c31fb43f853df8ada12a29eec0470c26114a9edc067097a030a9ecc52b08e54f5e1c487ba91c3158c0e988e0a7ab16fc28b8472a7a70b8c063536383264d8c0c753d180e24f1a95fc4c3257d4f3e38985eb0b214f361aa82eaa16b0114031847b21694f2e2d285a10d7e1bdc34e53c980ee4f1e223886ea78b03ac9c844198e021064488486b90d620b285ad35f216a4cba9e1c41703254cbe022932ea78307c42f3937ca77f4b2c24553bda63e4dcc3c9885ca777031c9dcc67711261e429dbc061090d4ed601b806126be1dd43b987ad254e121a9d9c1e714d14bf604f844100ce079c00992fca7630154259850708ad4ebe0418317052e09c29d6c61326cd4eae2f7859e95e315544c04173855a2bc20b5c17302d60d6a9d4c78711114e9e25f87c2a74b0ddc19853a3889a29ca9d0c5630bde16829cfc205040e0d6a98fc5e7263d4e760e4939b81ee064a9ccc4a903261c0c1cb539783c6036a9cac45708b2186c990539384c200ca9c8c1e90aba05fa99ec1ad267a4d7a9c7c07300ea0d6a57cc1ff15f14e36420882ca717217c41f538989ba147427d89f5108d4e1e35d86e310554c062ab81e7260205fa9c2c02304ed4e0e57687cb05494e060b8816906b54dfe0f8822aa6fb4dcc9bdc22b26f31efc3c749f1809627c29bbc07b06b54dce2609372890f079c24380c2a6eb03ac085537383e2030a9b8c0f700964dbe285816f02494db629184e6a6d7019c25e81e703364da606192a901514d9e3298664a6cb169c0c99363882e20f29b0d34b01514d7e0a98084827311ac09c80c2a6bb17942c4535b908a4a629acc79d0f0511de31c8476a6af0af4055489b83ea226a9aad34925214d4e26081f5018d097612e8032a69f048c3638124a697211422853498f161dfc055534781d6068444153458fe6218299cc4c126713cce0168274825b3ccc1984127825a006409353418ae21a7299fc05704ea00b4092533d959602a299dc1bb09e2228a99cc1f501854cde278810aa66b4aa494853318efe02ba997c4f1089d4cb63c5877f01594cae3be80aea653185c42f87f6a64f21ec3cf532585b60bf295bc4c3256d1ebe3d7848aa647157419087b102fd4c86281850d0d394c7e2a8858aa63b206c98cc78701514c5e3be80a8a62b11a4227881d10214c363bf80a8a61320743b94a07940e4c2296cc04525b14c2607581a502fd4c1695380c2a6031ebc3c780c2a5fb1e2c06152fb8e1219a297cc7130cd5281e5039298a5ef20442ab87c2a5eb01c401952eb8e26199a972c52708e11d963b28320a5c342d422852df88f6113a96dc8530b154b66332888525314b3e2598055016d4ade03092bea56b214443c52b38aa20c82957c4cd00ee0b6c06d529d837600f405746278912163230fc61f0c4e1a7294cc4f108a54a564498676a51f18ac3968674a51703dc0c74ef1806a02a254ec55d113529a603080c294230b144b049dd80c203124dec4cd00ee036a4acc2b3012924ee11d879e921f1774472c70108320e5a464c2e32521230e0fa88831177001c06148b78ca60b8c33c48b5899a01dc06a48b380c21df495380c4915700d44ac48a381362322450c09f1275227e0cc89dc906f026c41b476380821d8a44ec6d9251d226e01e88e4912f10fc778488d836e29a2441c09f121d21ce367888290e30684508486f89964b6a436c6cf251518ce36786328c6b1b3c31a46318d9e18c2227c43f089d114e21f845288a310fc228451b8da2146a28ec6d10a39219e36892988dbb1b2c36e47378d9a)) (q (ReplayFast.packedGroup 6 0x1dec2285535899e081c20e80daa83312d4a0c5505896a54d2259c0e12a09015602a84b2a4770ddc91d4183a546060aad7cbbb17221d3c5de412d825a006a9b8c1c926e156b609d82108b8717a439785c2ab5710b417f55a9881e0bc2ad3c373087156962a885beab471c0c32e55a18cde1702acfc5e528d5566e165959aa8bf05c4a2f5407861a0c2c0209407276d56763ce8783111153f602b94fca6b701049ad945cab370c2c183803f04ad2246a758891276d228e21f88a2ab3313c49ee5597861a0c1c278810e8bbf01542ef559582a604224c8c1c91321564e25685f528d9564615f93aca757158c9d5558f8ad2073c2d3546f81c251baac6c5e70aa251eaa71c4ad29c5562e07089e328ee54129b7c16f26dd56262628472ab0f0b4496a558591521ffaa6ec0e329b9560e0309372ab0315442c649b9889226e24fcc4c913f14d9625a81d301ee15a49b29414a78b06649e2557f82a64dd60cc9374a5cb217c30c528f8106002412a44cb8996149c972928f0bb555f631294f0aaf714bc23855798882154425c87c2aaef182422a557589824f52a0ec4b528394b0e9618450a8cf11eca33550b83e213042f385512a1555ce31e92e4aae3130406153e5a7ca206a9d3c551274d4df60f8937ca8df01ac4f1946f2a09220e0758882aadf03dc0c6556d8a521762569c6b1115d29e653c8ad2aad716cc0b25569820e160c27d5567849e0c7aab2c6f10715558e2858330aac314fc0914d258ece3492aafc7670fc50a9604082a4aabb0a0414f555b8d5a22baaacc6a7063d20ae360882aaaaf1bb44c05305883a1cfa778d3051de154060cf9500aaab3c6c18f551189865442a19c041286621149ee5553883a50e2aa8c3750d8a09a41994aa181022a82aa4d54902fd553e2088434aa9b03ac087554b86f20cc2aa4c4830185551e10780828feb20543fa546f883651baaa2c1cd0415540e0719502aa87142c2a247e780961f9aa85d50b0b7d21a63c98868910707d444192a3019155061ef8436a6df012c9f9936eaa7f031ca9ed3f705fd54ee0da80acaa730bf41b382feaa6f0aec51a553583ae29a29abc03f26ad54ce38f869caa57158c263952aaa630a6c15e830287230e44175552f8bd610b4a6240ef81de04c40bf552d864a0ac4138552b8be21772a94c1c525b9549e95b82e32a45227e0d181e7084a054c44f54af898252baa91d3f705f929a60299522913f227c114937914d1549602982cf0171548e16780bca56306c4958552187020adaa8fc6510ced4a563159294aa3b132c9725511aa220312a8dc4a10065546603281eb0185545e0b780968eef1aec3bb540fa81e0212a8ac72f1731544e3a58d76945f005451755118f22224c33c550f89860312a86c4c500e211d2a85c8690f26030aa84c4c509b5541e2ab81e70301541603590e2aa07012494f54bd896a0734a5e550183ce08bc3dd87b90f5a4a9c06380c10906001c0bf54ff856653f61948270a9f7071c4c254f9852e182400d54f78612100c3fc54f5850618ce2fb8632a9e707c4a5049cf814a15cc1c989cea9cb12f4a7254f189562acaa77c6530cb64ca2a5cc275003608fc195869ca87b17cca5c4a098092038c262943d141153b62ab819f02fd2c160db85e70aa22c12a75c041089d53a628394aaa9cf12ac22a52b58bee195c95a886ca7ab154441792a70bce4dcc0f8805f27a9539640e92a700ce519c061851728f9538e26294e18bea136a235c06308d5537e2f884daa8f30b140554891832e22424aec2c512b94c6637e89108b13113c42c8588941312bc504467f836a13fe2c6931910b913e6a3c80ac867313fc33f84f882cb04d4433415d82ca0ce40ae54dd895e52f223bc07b08ed4dde03c9376896712cc22b541d839a5072a6dc08f070205d2a6cc4c5098e14b2a6bc72f0ce922c645886dca9ab4c2c44454d38ac6132c2eb54d182de153244ec89d0a85533e031847b0109533625d8468a9970a7c98986dca993149c2a144fb89ba13eaa63d41f064553160a9823284f717dc13d54c383364eda620c077099a11ca61ecc3b187a113462054c184ee0b42a5fc24b049a0f0a4e7c9cf032552f602480b6a97700549c254b9898e136a4bac37d12ea10d2a5bc057025200b413b54b58a2e52ce25e9466a963018c3ae54af83ea29a2a56c2c7015d52ae2588454a9532cac596844d16612ea65c98b9b089a2ea2a53c1d5024d52962e694a3883e1cfaa50c061281e021a670c07708e9337e16083cf2419336e66d8cf119be0e846734cdb99b633841d68cdc99b70e9c1dc8cdaa93f0b0c15f91c6a477047c91d549d808202aa3b6c0610eda0312a4dc811089d230e95292a70982230aa4cc06100ce3bea9b0c04126c1525e0a08032a4771b1c19951d5859a0b2c8ea51e5a3ca48ec16391dea3cb0b0415e91e4a92b018406054938ede1a0a064c067097a0322a48c04111fe113aa47c06700c23dd2a46c061010d522e03c8474a913015c0914763887e1d8aa43c0eb2905521617f93f72521520e9a99481a546220a6aecd5d012921be22393d110de01dc072530580c24c143be547f858a199aa3ec1e30bb122ee45d817ea8f706eca2e9479a59a162a2d4c06708d5168e2d184910b5151de20d82eaa8eb12bc06f80b6a76b06649da547383360b14056547180825042a37c0910126) (q (ReplayFast.packedGroup 6 0x51ae261855d03ea51aab5fc72f0b795af60d681b320755aee03889f0ad7306b4057528b838e4a2aaafd55f13015ade187831304e15ad6267820101a95ace20f85d6ad63112c30184a8ad5f06cc1e156ad82664e22b55c1b5035a4382b2ac30f2ca95aa628b94cc87871c5421483c2ad4f18aca8e56a5827605d25d5c72d14da1d243a58baaad471c2442256a18e2a583aa65c36f29954ffe9ff866aad3f4ffc332569d89821f0ab4bc4bf2d2d5a6e389960ea6474c8c3c256998916163e965858ead2f1c4c329809b087e17942a8940ba74e502c4409695889a5a42b49c6930e411c7e38e871f15ea1a7428085252166139c0108472a5ef4bdc99756918ca6198ab47c4ad0b49503e030940ead1b0b2c1669070ad17158ca7256898ca65a1e38a81b911a157ee30995faad0b06e405748ab898601843be8781254e083c06180c5115602129ffc04127fd5a0e9bb93c6a6834d040ca568180be4f1a455c131080e0b94455567f8c2619a2b3ec77f10262242b3dc6230c3a1a723e8c1710a221532284c5090fa159e60da8a64acef066c0f495ec94cb1c4c53248458082167c2d284e9032e2112b3ac6cd0d9e19d2b39c569039e1692b38cf3109e23e5ab37c04b28dd52261949488acdb01ac07092ac949f12b42fa8a4eacd712b49d5532b8342593499555e7897e579aac0c5e72b0159a60ea85a2accf05bc4ac546589e21544a32483d881a0f2c41e566583761c4c468566388f62c02ae0c4b92b81598657c89bcacbf10b411942318bd210b41185493a9260c7a32dc65b0ab61f0ab2ec5690329596e35e8628acb34b44a3c47cf82de1f3a2b0c0ed01d61582b2bc2bd23e559561b9835aa38b0b2c8e252ad809a4ab2b29c6e30a95594615e91d0ac9f184c503c557140d510603b84cd08ea510414888b4ac9b12fcae053ed8ca64fb2b25c8ed0cd5592639685daab4b145c0f195a4ac8f155c27881a50b155916161962b813e155cb1556438db21b542ed564185861c6433554ef8e1213a42d146598cb253bab1fc2d307ed58f62078432ac771b4c2a55635881e0baa962c03b02a60c6c0d79635258958e64428668ac6f194c9d35635801e04224ebc1e913ae4f12b19c1af021558c632984bb0f854fae32984bb0fe54b0e01d92c90c260afc14d881b258602649f552b989de13ac95c562f909a1472b16c2c32c571c64a15562988261cfab13c14b052e52daa53c50b294d58662f59618ac4b075c05d45618ac220b2b11c5230d395886381839aac3f07a42ae85c0ac3b0b0c8c2561ba78e4702b0cc42d0e261d6ab0bd4f7109d58569e392348c0f08fc3035613857250621e0c42707815846216872f0ead4e3626e938d09f5583e3298666ac1b194c7b8560b84ee00b40955609825600b413c560790be185a9cdc1c5273533862668ce0ac0b0ca4a5b45198ca614629a2c09f0aba4d14af3560387ca09da4acc04d12b14f361a893cca6471fb4335477b813e4c8a28cc0470c260afc3bd42af861e0c4c13b42a98ca6483a09bc6510ccd03a615782a906b501a60748069029a146409b5601838e064a51ac13b06b5059e1618a348293059c07a8148abff07a44e955fd83aa1682afdc6530ef557e620a82eaa55f0bfc0f192aea94f0ca4a5349d3833a274a23cc4cd08f157de0cf803b02a603ac99b4a8b85862a2aadec4cf040256f40ca55e5885a579497c55f5846621542c855f390b61fb497c542b8ca650aa1e0c2c30e2a0f043334807900e222a947c20f251d57c6af2866aa6cb142ca829364abdf15749f3c43f27cd57b621685e9045d57ae4298b04a5b715442f381b109e24b6a155c5ef096a158c0eb85a084e70aac13947ab82a64f140cc80eb0f5557a63f68668abcf07a42ae85be8f5f027c2ae87af27895796af2830291ef2c1438c88f6abcb0e243ed475f8ffa1d7aaf1c1b12bc5522607b81c72911578e278931eabc315a40c855c1813e5702ad9c56f2b6551de30982bf0cc922d645a94772881577e0e78190abbb0714ab755db885a0c0aaecd5d70b421c7c57a55d78b4a168c2848af4abab06cc117539d8ad24e72896c5eb217f10a41174a5d90e229740d681bb225929764388a5d217d4e4e13793929e67006479955d3861e0c4c13c55d1a78a3cd2ae7c0410352572cae6d2cd015d572e2ab81a90b195726010819488f31b5c36c807708f14336ae481bf03764332ae4d1a30372434aa30c4f128c24cba422c0af108a113aae3c6d708f157160da931eab8712eca2d55c18aba1f0a0c0c55d03d20602adfc3150622064a892d17b03524492adec02101a956ee2a7872d03c656e62f985dcab6f03dc0e38057065204aa9a0c573268156d600e803104e10c96192801aab6703dc0ca55b186e6553a7e1c4bf1f854b0e02392c2a5e70d8c97953ef89824fba97ec4bd25f9121e0cc8486a603067c9804a07808a281aab4c6b32ad153ce26094f2882f12d420b545780e2515a44dc55d1135240e04d8902ab2f0114acb5467897a519aa83c19f2a0d532635186dca88717cca64512b806e44aa66fc39f19bd475616291d4879f0b141e7416d809605b2a1bc4ab286d4cee1b994428bfb10fc99d4443888617f2079c30d01e508ee185823aa533011494c55a38c0a568aaacc3652ab116a625e85a8a88f0d94a235445880a51129b6c56b26d9238625a88e08ef7) (ReplayFast.packedGroup 6 0x5b462b196d0aef715a4bc6534b80764d2c4b04a13a82606d450954d383e24f4a685c2631a152b4e1d5810115a551ee37e8738a61f0acca8b52d78c265dea3f2c4f128f50b9e96b82e684b317bc2b18527278e1f94a698079261d094e01c8082800b09640028252af2745b40f89054af2335341d08d8a8d231a1c3488628af1f04ec2e6820c9437132450d90e2af1b111c26284a8af170d3c1a082b6af1312bca1e5787895e5e1a9f4c56f282a4e6c10196c327d15e1e071943caf0b078cbc1c56f2b664a2c48753d5898206d49ea57818336230c3be94c2abd71544b1895eaa68f1d9cab252a3a68e4a8ca57577f8ade1f92bbec4ab28795dee16596e4aee313c4ac6416b812e024c037816aa7bf11149ef9394ac6715cc2b8906eaac717642ed856d2eb54bb614082f525d9342e1ba882a9a0f0de4ab14c7b82a658ca63ccc791a0e31ec2dd8d1498f3342c63c85b11901342e2d985b51a155d4e1a183550a1e05d2b7cc04f2def01c404a5107836a06b48834cdf99be5dc23e8c7492ea51b8637087d0ab831104ae051c5858a4712034c1ed00d11eae01b87aa916f130c45b53c381ee4f0aab2c4052ac9537e25694deaddb5be4b7b414980825bb2036c06d02914ad630892b4a73302949cc54b9855e52e29e5c4a327955de637e84a8aeef529498280d8ad7f12fcb5f55438bea550aab9c4c52ae5551e14d803526ae1f1c3c080092a8d50c698593b6a7ab4f54a85877d28615dd62749746aee7130404e92a70f86002c9b95631888258c2bb8c3cf242d5dbe32993e126cd5db69b383af11915dae17195aaa8ff194ca3f57278596194cb93450f80b2143a9e9c4c327a5290e521878eaed3037cac94c3d885a30f2bb3c0e329795d9632982cb2e2e50d2bb1c4ad0bea15a4283859f08aa1af422280a5289a1c8ab2bc2c52cad59461629650aec300fc055575f858a481abaed4e50ef9580eb018274aeb7107448857598d7a4c1c31451e58032008404951d5a3aa4792babc2bd058a47e2baad72505d55d46ba89220aea71d043a38d8a9f4340540338fa0adcb0104b7280aeaea30b2c16291d6a63b010498e8452ae9f488480282bf1fd1548ea9180c4a78306c49e040f9888e02840e685690bea03e425484172796180c23a450f8a1e2b5aba6c5e90e5e2cfca518baeae9715a4b3e574981c2564aba3d5c5036a4ef442e80012c031e1ca08558f8ae658029ced39d2b1d51960de9464ae8b054c9be574385c60bfaba0d2a7257d5cfea9d92a12d355cf6020843f0136155cb9e55fd8be257f2b9ec7c30efa5c8a455c77d254e4adc455573b8396203ab9cc1d125b95ad6b5a82012b7a01d4afc80d8ae6f194c54554df898e537ab9ac2010bb95cce162953b0f0a1e0c3f692cb25d61224b3c57318bf2197c3749328ae5f00d405756c3839629a2a7bc1e727b5189e05687850f061fb496586270cd14e760ea80f72d864e72458c13129ee22c2b96c31f283e0a8aa11c6cf0bee508a09ec13b027a0352b95c741171d5ca65d58baeae4f1c4c490572581ae106c06a5385809a4e1404a5723835202a2b90c1a7058202bab2fc5eb2cbd0506272814101f555c60309570ae3f104c2068706adf3028cb7c571d9d660b8c7184bfb97f602cc59c4bc39786087410a8c3e97872f8c10c8bc2979f08745e74b7f86220c3c5bbcb7716fe0eb45c7571b9bde0a6c74e53f7a7ee059a97ac0a125e95c6695493b6ade304145bd55bf80865bc297ac04925e94fc61a4834d06220c540c693f12b7d3926724939d1cbd5c5e9508668a5eb0c4c18a844725e95c4e0e69712ab7b15bcade56f980d65be2b8ac1cf2e2715a4adf571186220c3cb8897131aca0e846a6571386220c3c1d383b91a895c46188830f1a8e356c1d68d8aae1f04941bb812aae1b066c8b0539183364e42b85c19b22694e46952964d00224e42b00c0f707265802b84c2cd2d411a5e3498696ae0f20a43fb57058362405a07cc52501f15b3e0cd915c81f303e4b6745e18bba14bc2f057038402036aa13c49b0bde148ca1356e5adca1e029d4c7130bd616449d4885ca80315bc1009400ae0303e49b656eb83d24f142ae96ea878706bc18d82c90e2a0f0ab7fc01926d95bf60f48a9ca80711eca0152c581ee5802221c557033e299211cc2390885201e389969087870f0c403866a8f3b4b2440b879d0c260b2496256fb8d820cd2b5cc03d2d715be6222804f11d152b601f94acadef013ca3756f593b209344f756f38d261c8ab78c31b04ad5bbeb768faf00863fa2b76c03f007a437a6fcc72d0bad37de6fc8df706b5381e7038e0306b55bae3d688610b815ba625f87aeadcf12242e056e5902a114a775ceeb1dda0d6ab71c6d90a8d54ce09d820c8e3b1c74a9956e1849a19f2b6fcc3f18c21d1463156dd8d121972b04c3292c1126be4d781b503363ceab04c0572c115b6eaba8f98adb301849af56d78ade5b249e3820326ed5b569f88192ada70f9409456d1895a5a2c2f8877d10222242b67c50109cd5826228844f0c1213a4b0456cd895a15a497fc50b25fd5626038958884ff1cbc6d14245848a09fab65c103089d5a2e26385f12d15573602081bf2b9a506e38b890684ff09fc2fd941aad9317cc3f256c78982503ab5fc5512d7d5b160d49126a9db079ca7656c387a204aab60c2190446503a4d7c9af1e99))))) (q (q (q (ReplayFast.packedGroup 6 0x36c436e8d331a5a1134340487190e21984630895198e231b2438cc1118ca319c61786a10f130a0417a8950891b0f641ed83c507ba0e7c6059303087210442468fdd1f665f0c0cc878928a23f22246c4390822302c98180bd091a5f0c3c4c78910e233dc6808d112f52113493548718d4621c436e836f14fa2d6e3a08ca890e321c468189f58e823412438c8a50ece21c467c8ce71a461134a22910d033246a2438c8a50ece1d04385843919d210441c68bf88f13346468b87411a350526045843707b20f6c1ee837718a205243c4887102ea59744fa4b3f967e44340d691a8967f06d40dd90ce93eb108498197c313ea2cfc869919727f603843c291bd20ca1f7cba14b3f835a43ec8868041015603843c2911d20821f7cbb548718f120524628808b086e0f641ed83c507ba0ddc1948a0d10e24c0c26c8c0b087246ec20897c3033655bc8b44a0d811e2452438c11d08ba10dc19487890292314404583d907b60f141ee839f06ee21c44fa930309b210e4208956f170a2834309970b2249283668b8dd31a1927d626c8c0a90e3308c6108c19180e1a8c1b786dd260622949a38c268f1310dc3c48329014e09723c4c78906ee052c18b965d10e243cc01e8c5d09e24882438c14b062e0b14874920509e2202601e8c5c8f13022c917838f858a48220a4c43707b20f6c1ee842106ee052c4fa85e3071e20240a48175023a0ca422e8789036a463c16282cb22e91e2659a8b31295221c4330803f23d9052621b83dd07b60f641c7880913ea178c210814b0f1205bca27814910e206d40dd90c70596435a438cb35166252a405486610f0628348d6480996c62c8c2c38b5a81a7104420780d288b706ec96b438f93ea3144045843707b20f6c1e283dd073e0ddcbe6845b16622ecc5ce8b83176a1a8437697ab05962cfc29b8871174a0e3c3ff880909f606b48c54b3f82de546a22dc377086e0f741ec8c512f9a029c04597ab058a0b2c3308c0d167e116c91f57cd96c22d8c3a0930316c927d6628843707b20f744fa8c4d96c22d8c3a68b5c93eb10dc1ed83dd168a27d25a1cc4d18a52cfeb2891da93eb022cbe689f508ba48724fac437078a022cbe689f518a20f6c1ee8377003204740c6965d22ba2cfc5a149f586ee1412340c8ad114e217c4fa86190d0213dabe6cc51086e0f745d48c0d2f5619843a68bb2af57022c9174c51886e5eac1bb8175065214e42a080a701160f641ed83c507ba314420884132ade176c12e8c0b18f25f34bab57b7af7a0ccabd5c6bb0da6022c21b83d907b60f141ee83770a8214e40b78333009a2e6c0478f332f7a5ebcb2a8411081e06342ed8a5d17fe30d4bab856724155d5e60f8c250e86309a2b3c2f50acd139e24c849b09cd2e6e35d843707b25b3a074c0e917355b3e1bb816f289e0ccaa8dc43706ee05d4194808b239934c62f5917e997732ec67fcd3b0b0634ca65dc5870b0a34c2627c4af017930768e682cb245d304e5d38c4e98173074605951b1a25302e2c3858519fd2d1e6098b470b0a16046054c13997633042c18c12ad1f1d343a18d20aca35d5c81382bf1fd92d1e5a38c0eaa37160c68144a7894e546a252c4a5093e00ca60acbb7174211345cc4c0d973e2ed42268b9697f332043a08c7e8acf30546098c1117f2303433085bb24650976b288ac2811717d421b83db07ba0ddc2d1811f02ea10dc1ed83dd0b4648ec026811f07b2140429f968f094a127c2b4856701f6022c12e568f886e0f6c1ee968e84bb5edca5c408b809a022c12e544f85662e6e51792ac970b5b3c8d44b8180ea513a5a2cb9b2f552cfe59f8b4502f22cbc3a68b34968b2e1c3a68b80967f2cfc3a68b4496872ccc5c2817916855f3e3a68b32a89f0d3c1ab944eaf9b46e4812819b22cd5f2e7ec81b11f5d513e051944f01ad5f2603a80d498bb06eca2e9359022131461bb8438989f319c627858118b90e36201838c965b2cb43528b3281a701ac0694c4d989a1d346284c35986a30cc3a18c2c959f480c5679216af8f2cd459b874116655f1617a8b20af873094613874118454c4e98997b986de0a0415157a998fa16d46904db185ea5ee2634c74d0e8631ba62acc55189611346344cb98ad2167a5d3cba70b0616146db4ba79b62161c6e14ba38932124426d4b9b832e2e6cbd44b479972161c660448d891a12442ee4b3d97462e9c5a385b116792e9e2d985b5174d5f06208820c98e31d1c63857bf98be31843a08c62af7b08f413a57bb8ca6400abdcc28129955ede36b864e82cb16ec0b24ba3975e2e8c2dd8b3eaf6b5ed45559216af6b1c5c38a926caf6717ac50957b188225b52273c4e70e0e1a72bd7c6d5082659526e9c7470e9a374abd6c40f0dae0a44b2a56d598ae0822b2ec78902e937460f0965d03b137063a08cc298b737446e787431b81315eb6a818c9737161c2c28b9a980b10341cb4bff97fe301462b85bb18c530162da85b318b52ffe6008bff0b623012bd5d7a9165e160459657a9966a2e7c2c18bac983b307c612858118395e9e23a852cac0353943b9485dac022172bd2c17302d55e8e0b98d5ca77b06c49de57a18e26241abcfc56d20dd5e7639785e51b455e6e23d968aaa170184a85547d813a4a9c3e180c30a9e51f2bccc7932b055b1e0f896c6af2f4aa49b9534980824d249b957958a2e550aba5c5f52e95) (ReplayFast.packedGroup 6 0x6848644b81a24e06b485b4b5f967e28325adc74116a52cb66fb8dfb033237d2454c8a90f112c9e16290e893eb1414ab748a98a0a063426c91e487f30ddc3af843707b622a4604843707ba0f6c61983c518521bb44388c310d420e7c1bb8b43114a1d9c21c83f9071522a629e8871086e0f6c1e283dd073e13645908b35165a2ccc5938b432b0a4a5a0b2c871086e0f641ed83dd06ee05946128c230872104c3a08c268ebf103c21c41658a7a21c421b83d9078a0f741cf837702ca329c68f8d0319ce1a9421c93030822348c63f86f111510596438843707b21d7c4fa81650a6e34220b2c871086e0f641bb83c519ca1bb4981839f0a0a348463e838d0ffe21240b249f5886e0f641e2837713ea1d049818ce893eb1d7c21b83d906ee27d49818b5a93eb1bb43558437073e27d4454c38d0ffe22a45a1c36f0db927d621b83d906ee2d0c3a089f496870ddc98149f58a0a32023afc53d10e210dc1ec83c519423404671836f0dda27d429e8437078a0f64671830910e23404365839f06ee5ebc29b850504fa33f463b8403071a04d43af4b41811605bcaa84b3f95762cc60da96c494e346c4b86901e935f26bc77e4a5d970a405a506cc1d1ff9271662780e490e3191c0454797967e3f64b828fae8f1329743c48ffc891b1bfc960445d899e5f22074cfc5202e06947d7408b81d2047c1bb808b02e91006389900c811710dc1ec80e901161b1cb67423fa54e1e5a046c0530169022e074811f247613a4045843707b20ddc0a594db0a6605d429e808d2f7a5ebc11f84011ffa117487d911b1cae0b14b2a84110bb631e488c445daf5e0c5c22e91bb1cfe465c16296550822176c63c91b888bb00f40d6959d0221100611f843707b203a408f94db24760ddc0ba808d2f7a3ccc29e853309d2022c0a585052f5e0f6c1e28317031a176c200845d101229745ff911f2e66435222ed7af0bb60f6c3c48bff1ffd10062ed840108ba06c45ff8809201511762ed8fab21fa06d45ff4401a19620247ea423f886e03a408f837702ea0f6ca6e4149a43a045608a8401219d04560cf81b1217903a611f8115091a10dc1ed83dd01d2136460940e986ee03a408e8115086e0ca4506848d08ba05241ec83db07ba21c44e28fe890e3052421b80e90652047422e811510e2123453884d907b20f6c1ee8c0b0cc217ac6d0844d1b6529c621b80e9065205241bb8115141a12341ec83db07ba3fc44e2c4d91816092c5a3411581d2047421b83d907b602d422e83290292271408a88719fc23f643098fd0822b0ddc21b83dd078a0f6c1ec814901d20ca408e845d091a02d44e28a71061e04544388b311fd23f1480d9005033e0afc3898c24966352a40cf8fcd0c263ef2538ce231bfe184c70949c581d2047421b83d907b602d4246845d022a05241e283dd06ee0c3c60985f3138a1414ab78a711f9a3f143898c0c94e3067c6338c0303d21c4c81549c59fc237ec43887132f823eec64c8c6702f2359a438d56f258a5ec457c8499093e2e02246c14901163ff411fc43701d204741ec83db189d08b681390170c263fb2074c149011610dc1ec83db06ee08fc11681752cba12344389017138a03a421b83db07b208fc1bb8175091a022c0a488711f66597480b8fdd17360f141ee8a71175214dc5988b4118ca319c3a0930318a92d060cc8ba51f920644a288573227a40942dd8c149663325c6018c9903323f240c894510ae644f43a08c9a94e32d0410c8b3081d329c421b83db07b208fc1bb8175091a022c0a488711c320c3c208900901d25942538c08b086e0f6c1ec823f06ee05d40a488712cba08b45af848d202e2716309944f1fd921c61bb823f02ea10dc1ed83d9091a5974116814907ba1c4c60697cb16691e263c48a711f491e260d8819f1f45159e56182bf1fc908b611f8149011610dc1ec83db078a0f74210837702960c5c0ba965d173612347f0902720363edc02284f1036204445a1879b0bc61ef442b822d2bc6591c0f1902b28a23f32246c049016908fe21b83db07b2022c11f848d07ba1364605922e891b08fc1bb8175011a536c045843707b20f6c1ee87890a8214e424684110826103c43885db186a2ffc2b392548f1308fc1bb81752cba0524045843707b60f74210814b062e53743c44871a45e2d1c65d82f521fe06c48cd47899fc2409c80d8fb709e201140d8811116861e6c2f187bd0465139e90482bf2399123636986bb2f6e595211fc37702ea0234b2e94db011610dc1ec83db078a0f74187848d0da61aec2a08539066610e479982750822104c0c6823f0bb6139ca2b8789181631e4bab91672372066488c478986ee10e420984110bb6103c438866118261e2465e8d3705ea4822438c3770872104c20885db138a319c6e188711b6d27161bb8439082610442ed840f0c822e7461a8c5318923164635856713892e762ed8b9d1ac236bc6478db31b7616c410c8179225d2e764388cc11b4234ec6de8dc705ea2712438c5830f13462c2f4922c891b0ddc0ba808d00fe5974a6d8149011610dc1ed83dd0c9e5eb498184d9091a21c43c48ba7168e19841258b9d0d4636c467f4b9d9b92160c6dc4789973a2fe462d87891ba632f23c4c6a10f12374c69b4bf99b6e373c6638d3f0d4a1e225cec661173a36a46658d411b720bd4226923e973b29f4351824b06de)) (q (ReplayFast.packedGroup 6 0xc446f18ea51c06397c7548a11013656f43be95791d55098603e834906960bac26480d90d2a1a6432e80a3095a286c2b4834d04c1061e03e84c901461a6434a834b06920d3425780df05d6197487180d914360054a3a818704c201f406f84c906920d2c17580d921c60054a3a81870d2a1a6c2ba85c7095e27e403e42618ac6083208ec035135e02aa03ece9f00fa0472045c96125424d9a03ece3106961a6431d863d0c5601f404592f51292456c7568eb305c6130c3298677111e1dfc1c484951bfa5644708408b9bc60d2434a891100fa0d2c19f834d0ce23bac1308e2512c21df495387850fda022c43889dd292a4bac26081e3062909861a4834d06960cfc7758695122218f4320826121765c6c74e8ed50c262d3426c83f88d1b1d1ca88467180c20b8c132867105fe0a6c346411d9c625c7408e8de300fa19c417f82fd05361a342168e888d1b4adc3c587910efe0e2444989610d1a10b4737468d8d1a22dc3a2960e8d1b38842138053242e0b3cb5b467180c20d2434a891106960cfc1a687db0fb20e2495392b7292a031477581e3090a130497583159dce54ac770411d823a38c4a868ea501160d2434a891106960bc494887910fbe0bfc18a84d901c60b4c66c874b19a50c56a86869b069a2d545b48b7105a6118c2578b6b287a14b2137c2d316a90476a86807d129218247188eb31d5a5db4752408bae3a3a7a03ec643052e1a54346834b06920cfc1a686490c9a244404582b300fa3bac7618def04de10cc3918ec9023a109c38a84d91b321f446ca426f9d8609bc71289610f0a1f7cb8e82fc84df014c16795d284b712bca92407d9d3e190c324864d01160c3c03e84c508ea512c02f82b306921a544888297067e099471e8dd704b6136418a843304dd0c561678df32e3a4b44508426f9c7a1a5434687231c66109c38a97111b321d1c6ca425b86960d24178825a84cb0b8c261952284b70d2434a89112e3a2dc45b986712a4638c203ec6430c92193404582b306960d24178834d062a01f474f971d04ca237c46e825b16a9099614b86430c92193404582b31d3e297426c865306960d24178834d00fa1a54488971d052e0bf43ed83890cce09bc132861f143e2884474461f8e821d0c69c426f99aa1d0466c408b86921a54488834b05e20cfc15b808b01c610e41698e9f2e3a334466a874919b1022e1a5833f056e54348ad83490d2a244414b82f1069a0c441878a0d0c3e3bac74e8ed50c262e0c5bc8bb3176e09bc1b286a70116559230fc9f514ba29c43098e2f0c3e3a5a538ce350c3e3b3252ece3d0c3e3b72506cec31d223ad475f861313eb2ec45b78673176d26be56596629293013415749438bee21e441a8618927f109c17f48ffac621df2438c6531d65187e03384bd05c6548a2ffc427085a39ca271c909094f1d2448044a5862239c4b99842d1d520c0c3ed877f111251cc7244495a8f25d840208e92880f12b4a7043f9998a32f43a38cc884df1a543468349067e0c44187839f0e2a10cc3918d8f1aa20e846b3426180a60aba0b5d291084e54f20b2cb7b07422e1a08ec42716fd034e2ea841f028a0cbc349852c8113101c0988aec80530ddc21b83dd078a0f6c1ec887102ca00a404480d302ea047408f8329138a245421c875f0822104c4de8c4f2ade143c0b58c0b168e2b0c59f82f5152505ae506816b183e5a3c612416b935e29c452e847b19f633dc3a08cf881a710dc1ec83db00520ddc0ba811d016a0ca408f808902ca21c41ee8b45141a3132045d5850db902260148165086e0f6c1ee83770b46047c0ba402ba40a0b147fc402982ca21c404586c5086e0f641ed83c506ee0c3c4fa832904de00ac0448029014202f4247849108724e4c20880d3032205042a1408d808223fc2294029805602241bb8029086e27d4194816510e2022c36283db078a0f74187843906a61044209808d01a6168c2a1878909ca0644a2884d10ae617fa069c4e30c3e03ea046c26f04c2063425384a50f1212542d2402b805210dc4fa83291682059404583d907b60f141ee808d0056104420980d3004206343c485a30a662e042ed8b3d1ffd034e137809280570ddc069843707b60f644fa808d00520ca4045826f16820f14187802b18ae0084956402b812605ac03783f9165900a61bb843713ea022c1378b4102ca0f641ed83c5005614cc01480d301264794bd8806f2f5e176c5ff8439081e482c59297c5164500a61bb843713ea0ca4015808b04de09845a081650d8a0f641ed83dd0ebe02245af84a5173a4e4c49f894912860bd40144b9d8892111424785a50a292d7e1e283290d8a0f6c18784e301f6187c21c4a93985a30cc3a68c308c3f0d4c20895e1032214542b9861e80570ddc21b89f506520594438808b0d8a0f6c1e283dd061e2a4c04485430db210e420884130056129c0a084e528a206442b994d90bff17fcbd344a784de0984362830f2726129c25288a8952710dc0b2887107b60f7454940d381a610e2549cb3516661d3459749f581160ddc0b78a9291531c1c4dc416581160594aa8816f011605941bb826912290fe61fc819b0342390a1fcce41035a39720b2c3f9086e0f6c1e283770bea05940ba94dd1151059608e843707b20f6c1bb84d9016a0ca42fa83f902ca0f144fa8b5e97370d4c21c4b858ade4b125c0cb810336) (q (ReplayFast.packedGroup 6 0x16262a885e50b110f5e5fc83d7221921062ab84fe8677210419d81b3036e06bc7d949758bca13fa47fc12916f24e1a000c2c504ca0b8c000965891675e5c4444877870223fa438c6f515b5213e1bd93029083433419d8fa5037a3f7241dcfab036240223f5ca1d0e9e286219dc33b220e30bc809433ba19a3f5a191c56f099e5cd20adc3630d62093419188710fd60cec501815a8f9b104420780d889f71a9436e443189ba22cc41d84fc82330dfc08c875f1a5d0466218811917d60dfc3268cb706da191c3208da51b4e10dc21c9541078e0f642088c4b1abe3524646830915a630d43f144318c9a0dfc0b4843719f604645f58cb706da191c3af86411b4a34bc6d3824b25da10c42fb87cd1b5a20d435486610c2d0866356824904320c7a218c36d07c60f746258d490202092418e8219a83e31720b4c39f086d04fe1b181010d5a0efc43b41198a82368c2188d49023200a4625813b027e32342ed8d9d0b66086429f81691b3629842c185a3237110c6427864d196e0d8421885411b460dfc29f84350a72366c1cf8d9d0d6622bc3f588412ad213ec625858107c636b2427c64d196e0d842a08da3081e10442068d2f191a357c140853f0a7231dc6cd8d9d2ad61b44b0b44318a7e366c0838c4b042603f41bf8dad08620d8465b8b991216536a218c4310c8e3692218cd9b0862193465b44318d6603f4126884f00fe10c414186411b4d213e359837f0a7205d42a08d9d0276368c4ba8c8d073e55ac18f876f109d10c6126972d073e0eb46af840d086131de098813517d614e46ce4c719b56368c3a98d7a98df02cc1694c6b87ce342a633c3d9086d31962cc872a98bb0bd4aae45218ac616920e0d55703821ecc400433d8da20cf4426852098b75de448841c38382300c0e141f782f207da62cd38f01b5315e0408c528f4b1e940af4c5586c6556a628c1070206247a619c1790432449a511d629082630c421b83df07c24aec21c837b06fe288c61985cf09b2152a619d31918661a1c4884c3389b230cc591497192e2300c6288fd898a71ac4126972c98a306647e24c4d914e511a61ac6cf050e0222619c02f003a048c5ce854c96e326e43118b7098630dcc1ec843292f325e4aa74c2f836206dc7d6486990d21702614c3fd05020d9c9c14c278a9a151436f9622984312aca364c1d83925b3260cc4ad25fd305695b82e309864ee2259c4b30512562a609c2e324451fee3fd9434950310b454045678572540c12ec56704ba4002567cacf19be0b0c7fa456784ba159a5bfc04f15ad2dee5bf8b7a982314b4a6c85dc981b1b64b1d41ab8aae06ac164964b0b1909669e4825891ff0a2447f4c0b808251e2604d2a70ca61f0c00592be980706b40d091268a03575caec85010e391c7e38f95d697ff1b6436b847097f306ec0d09142976f51e495492be976741bca744bb1857a551a5d4cdcb1b9a1d3c6c64ba7868a0d041084ba5839a037c1054b87820e22ba5c1c3ef19b6480a5bfcb7f19e21d046774b7f8e921d1468f4b7b9a4633cc3a78d2096f35b4c092451380b212c4289939c96e707445344b7186e60dec13b4b6fa6c64b8a5b5c5510e264d725b4c29b0072147a182d44d06092d7e2f4946a8f6f0a1c339886c83ef100c4c081f70f6e20025aac28105f20a7a5a6c6a90dd217e434144178bde096420b93c693eb15444fa4b478e26592cbd04b4589d255da5a0c2c526ce220444592a70f0e4afc0009478967f0afc9014b2d857e0a6ca934b258dda0e32591c4c709ae12a2565c0cd05d9060e0fa94af0aba060a561d481295d2a4e28b847094eb0b148c7456b898e15ac2544a7194e231bc3a58c5e94e31d243a98c6294bb1aa4b984a3589820b8c397867a943f5c94106451f80c2523428f92be9437154497c87130bca50244434a0d859625824fcc4ab08b127d604e969c935f014c05b49498652015cb0548ff883628d2474c6ad07720c7a096c3790d7604b49c341638266058a1edc3db2b61056e040815a91bb1aecaa548b58d760de41994147828e525a08cc11907b61aec9d248b382660582438c6b1049a531c151469b824a04a419481de8d3311ec2354671aaea1df22e3c65309860c82265c1e309950d360cd81e7163d0c4e39796ea80fb3a7c189807d1d5a0afc747431380fa171c03e82b906960d2419f8313069a0c3c34c86490ce209e234cc07d05720d2c1a4833f06260d3418782710ce3014c70345c7858a3ab2252c0351241125631e8ce0862b22cc4b042af885a32ba03ec07d1d5909860f481878e5e17a464a407d830e0d2c1a4833f069a381c03e834906960bac2598de3062a01f413084d706920d2c17584b310e21a5434c865d030e3a7c264833f069a0c441878035142224843c2877d0f021e0c38487ed0fbe1e6c3df86650c1210e41578e890e2a10b476495312e2a0fc40ea8e9d1cda05d472d957d02a63b545f0844d26e90abe19f83490872026c051834d094a0a5c15784a90a9e158c2b49631041a26f476d8e792cee399a157c01d14ea0abc169431580fa0d241a582eb096621c474f8ea90e265ccc49080351bbd098603e834b030e22d41308315092a3aa404f807d06920d2c17584b31d3e155c7598de31d4a23fc5084495813e389470a8e17097611041fcc5570e2650aa18ac261069601f445a834905d612cc43881871d3e) (ReplayFast.packedGroup 6 0x1fac17b920484eb10744f441e593ee090c5838749161e1b541b586cb12fe01f467f8adf089600c400e8449139a09d413882fb0d8a26e44f6863d0dca296c64c830907f60e8c141829f0f962ba43b38aed101a260421781e5294a26724b1c44519fe2b7c247801d12be258c4fb4cbb891e111400e896292ef111419b8da492bf31bc482493d87ca192e3258777885a10a4901464b888a33548cf415d921a192c49e815d0eee0f949c3477782ba19343bb47a7820a118c885477794821adc57986b1088a273412691eb0eee11142a08adf0bd645da3bbc445089224d43bb85310d72145456480fd026631fc9794777926a111400e802f156a23fc65d46b78896111435b415d8c8e00c400e8af302ba10c6326827682bb090c1f2826311ba1ddc4e680fd024224d41b38ab50d5e10c456f82270c8231fc57f815d0f4e5152218c9350a6a31fc2188ac8927b00c400e893d0c8e193413a493d8c9627dc486844b088a257c49e86b78d6e18a24afc445270e22d40e88d36927b192c57989f712b62902325c90d088a00c400e84490e561ad41f483eb127a192c13c895f14722b444f7864d0a8234dc4e0892d03a2092428a90df020a2aa24afc3e907d600c400e86b50c9609e4247844512be28dc4ec89639a6e136405c495f87d20fac018801d0d6a192c13c844512b6193469689a492b7111412791c88c97112c22286290c9656d249ec6b50e4200c439583eb07d21bd4222801d0bc61d2c64089fb0c9a514c4e882fb0492475a486c97f12ae24f46a4896f121a1d443a5897312ee251e35a9448921b35244b7893d088a111c4b3853512b624344b992210c821c4c4b19262921b24344a78d4912de259c2a0802f003a14ec09288dd116a123c534844507ce0f5c4a3490d92ce35244b7893d12fe255c222801d089200bc18b835f1ace24340918d9d12e61cac35a839f0a2a1c84a24895f0df625dc359876912a64d1c3f14d9d862e35244b7893d12fe255c225844508921c243a297b512ee0fc491089ed0e261ae4886810512bd359e6a4854112dd35264bf89570ea6259c26c88ce927b25fc4ab849f089611142248025092e00bc6a48d6712de1d4c3a4896712ee1b54a1d92ab0dea01f406d818f127a1c744dc83990d82254c4a783a122ae42540f3919e9acf25fc4ab8d490896112436985f512ce1d2c4bb8d6180fa1c744384d49893e123c2d289730b4e1d3c29d896e973b127c35c8b9c96e3393c38e4a0b8a7604924bfc48f006200744bf8a0b17f210dc5b880bd07c635241a1834106f654b426c844b088a111c697863b1b3a24426afc9eb137e283c51b821915bd35269818d5e96e3282c5fc843712fe0f846b34a0b92fe111424f801d005e10dc505875f06fa0dcc5b89541078e0f840c9812312e225cc4b7874112ee288c6a44b7194161d7c1b9837d06f60d1c19b897f086e01f42228031003a3584a9689f316e227dc3a089fb1b4b5d6c6cec6910c9d2dc62258445003a11240178da4941725fc21b807d0896111400e8449004a125c0178a0b01ae036c208843925760d1c1b98b711ac227cc6ce89f71b4b0f8c38e894702461e5a6cec74d1b3713644f54b71868e01f4250849f006200741e383e114461c1c5b882d2941725fc21b849f005e282caa083d9078e0f840c98d491acf288c6afc4d91a5d282e2228d611abd25fe4bf8bf9004a0dfc3af849701ae19343238445244200c400e84370056304c97889d492ff0dfc3af8641093e11142248025092e111c48593030872104406d84d9182617746088a0512fe288450a8a0f141616d4231926497f32fe421b4d61888a0f5a6afcc1313a935464b9896f0e9a259a6a4c445003a00bc4808905119e1d044b889090f52048a69fc5cd072934e600e802f024614f40954d37aea25d3a699c3f5081a10e20a4c44502910f5e015922081d30f5c0744d2f9a5e34cc573874115bd34ce3a3874d161d34be5838b0b0e862b62696cd092391346e1a484389a2f1afc28a4d0d888a4722685cb4314f50cde225844722510a9e0bc915685430a9c19b82a09a135bd4124824b14713416231853514d531fe63f8a989a073404587874b15bd34063a8874515cd33fe3a88753160d33266648b070ea62b7a67ec371299133de2318a6a99d32c2c3a28b0699cf107c1774ce599921d3c3a294a51615338e53f8a7b0e821d3454194a514dd304e83e8c132409336e66a9239085a467a66ac4270852464a665c50501b533263a7875115b1331e498874f1245313641a8c4c998b27343a289d0997b1b5437a89b891d30d7c4744cbb820a437a65bca9515321d0454f4a018fd62802650cc9b1399326664c8afe993726c43a789c699332bec3a78a76992f298c54a874f1531323e0f19368991b128424f837f2e3e10d2640ca370e96291263fc081126931f60f8936898f30dec3af4c778e3a59ca530c49f14c125ae15982d292c725ac231896296df019c9a4476d806a1db21dfc49f005e255c1df8b6f14fd24561bd891498bb4e8c53343a398ba0e8c1d389f698bb277c1d88a7e986b30d44ef83a9145130d61d183a113b130be61789db077a296a617c3a9075a27da5fcc48f003a02e41ef80b697d74aa495b4a03801e002495292a71405242e1a2890a95b706e4a564ad38d165bca530c02f031e0f4c0ca4a0383ce55224bac55112e9)))) (q (q (ReplayFast.packedGroup 6 0x79464c874f0e160a0c67489f313da0bec52b829f0f961d9c94d44f780620074b01864a84a30944325817a84a324341b5824782ba24341238251270e075445a4251848e05ec0ae890d04a21d3c1f78cc9127a32ec4fb43ef8b320fa427b4251848e05ec0ae890d07de09442cc84f78d824ccc21e43ef888a075c1f282d99a6e27ca128c44524422c1c38a9210848f05ec0ae890d088a094416c84f724420fbc583866113e6091c66d43ef85b2094430484f7121a05740bd8cc90b2e1b244bf844b08921d3c3a48b0f13da192c4af83ee89ef05ec16c890d02ba166421e86d508961114224847d80fa1c7466d443d887a2b9c3a48ad8887b1d4c3a58b0a85b305ec0ae890d05b2166421e847d10e219344df874b13a111f6369815d08961124232c07d0e3910f616c86b5121a05742cc82510c1205ec222843d0d2a3a4c39183eb1a1110f635a86d308961114224871d137221c437d8c81049a478c1d08a510e96297a16cc25102f60b64520835f0d6219344e6824d0c822bfc14185f70c3221d43b787d5063e109c14f42d985b21114910871504a219840bd815d121a10f44ec8c6f11c510f63548445087a111c12691e923c623a40ea81cf03ae1fa48bb90df22665bbc7f4885f11b210b404f80eb015e1864150877d0bf652c216cc2510d5205ec3a8815d0aee243422292210e1619344d689bf060e165c29a89b713761b4426e84f71072210c44c876f0c1a23a2128c17b02ba24344bf8445003a00bc22382d904a2119435b8af3147227043a88ad10c86165c29a8aeb0a822aa45478ac1125a04a43d3446599421924579874f15dd0b6622584450b320b64b2d843195a21d4c57742d98896112436986b715a21d2c6b08af684a305ec0ae8577121a09445798a390e9e1d443568aef15a2165c29a8aa91582137447d84f718de210c684876f11d109460bd8367121a111434886b7244209445838ce9147a1c54bad87eb043227cc637890084a305ec486874f1482257c9a889f682f705744bf849f091e112c222817b04a218a435b86bd0d8a1b0c5318a7b14fe28a42cf87410c9218f4a238a8314ee22b45aa882908f909460bd815d0aee24344bf844b089229cc03e843114fe16642cd8a6f14ce1abc12889b10c9a29ec3a38a830daa1c742328a29288e1a0412789df05de24cc16c97872f1509464bf8a73086229fc222922100fa05ec0ae890d0896112429b83eb04a21c746848e948a6f05ec4bf843114fe24340ae859914de1194514824d1a1911964bf86c1270e1c8c53d86f508c31d1c5414431888a48844bf866113be05ec0ae890d048e05ec486897f251a23aa123c1d705a505ee486817b048e0e7c4bf8a73088a48841288a290d6210c41b58a7a84a30fa41f28a7f0cc2277a123c97f02f629cc121815d0aee2434222824714fe1aa491087150cc2277c1288a7b0e9a29bc2cb8a670862098c4d88681168510c653982430062007451482772ab2190c3f48a7710be099e2fb861884a3091c0bd815d093e123c018801d04a2167c35c8d0708610946222844712fe091c53f92210e2a496c3208a771a0a298a123c17b02ba15dc486897f0b32166c5378a6712fe29cc3578243048e29ec3a38a830d021bd4a2387230d8228a2123ca730d5e090c018801d0c9a190413b8a7711ba17dc07e861927160ce20bdc15d121a25fc0bd82470b321af43918a6f0dea2a0c3a3864714f5091e4bf8a7f08961114224844724421c54387925b1d8e188c53186490c8e18f44d88a7b14ee1d043a6836f0506118c5418a6f14d627b4069853715e229220bdc243121a25fc1cf817b07d60f941338a7f145226c43568361063e3c6c453836b1a1505ee486815d03ae25fc22283d713bd0576486897f006200740ae817b14fe1cac1f483eb048e2474138424792fe05ec53f872b07d6277c1f48a29088a5d644ad8a7282f711144c089632f6a25fc0bd86b714e619344d8824d049631320bdc4451302258c40697b512fe231c21e844714f61d049108a830e26326c321864914ee298c539846308c21194330865f14d6277c06983e507a629844c38a2914924574128824702f605f43b24c9b92fe29ec3a68a6f0e822a0c2229221193633545398a630c7a2d5453b4cd58cc20934626c9df07ca28a25aac97f088a1124223862b08c6193c5358691125d26064bf898115d329ec3a68ae914dd2bc64c388b112452ba626c88ea93031114bda836b80620074323864d2c0505761b5815c92c747b438991ea901b111422392670e26498a1d1c4630a6a2b021b5c44524421c4c90e42f781024bba0aec90d006200740ae82f70e560fa41f5836b123a1cac1f58445074634dc4f9875313d6136446d43a38e560fac247801d01720e8c4f987531b350e8e2228d0d24420afc902436b85ee243439583eb00620fa41cf815d088a0074138975906d60e8c018801d04e226b44ad89c08747111417d8d0923ad0dae4f989d9134a0dac3a486a71a1227ec18f943b0fd2275446c8b5485ef0574486897f088a33fc583922112c609d417b82b904861114018801d19aa336c1f283d3059e580c5208a5b0c1255641fd866b0fc6221c445876725961e1c1d1923f200a1634ae58af0874710b40568fd885ef090c583826304ce190c5208af319321a9c2fb8c4d0c3109d65838749161e11144fb81e504ea) (ReplayFast.packedGroup 6 0x454369830f0d7626e4097815d032e25fc250849f091e111424b8a8314fe1d0c53782d90a7648844e785a70e2a2aaa097c11502ba065c4bf849f091e112c2228449005e111c133812f14fe05ec35d89ed0326292416c8a6f0b4a1614406915d02f219044c38a6314ee034c67b417b822a05740cb801d005e05ec17bd561025505ee4bf8267025e28a453f811502ba065c225844508920e64bda83f113da1ae4533858702f5099e08a86b5048d04be08a815d032e127c247844505ee14fc2d3832b02ba065c00e812f005e045417b853f0256290455a810704cd0bde17b815d032e04541cc844506570cac9104399893e123c2d283358a76169a195c713088a46a421687d285ef05740cb812f003a00bc091893514820a560808266825f04540ae8197093e123c2258445003a1124012802f088e1aec4f6819305b216943268641066a04bc04a80e9024a14c41cc893515922a644e682f715fd04be08a802f02ba065c24f844908961aec4f6819305b2190419a848f0b4a111400e80b7065a049414a85312f6a04bc195433582ba065c24f848f0b4a045422284470a7e14e41cc8ac9156a2a6456f8aff08c6160c9314295891e05740cb801d017a04541968329016e00bc24f844908961aec4f6819305b219042d288ff0a6204bc1cc802f032e127c0c98a5b15be30cc4ce412f883e05740cb849f091e00bc224844b022a1aec4f6819305b216941bc830f0da600c4012864d0c822b2c14a835b025e0cd41ccc751101a2af4546846315a90cd649a8a99139a2874110828105f22a82196c8b514d2237216cc11502ba065c247801d005e150429d8125116a237453482d884eb10f4552411582ba065c4bf811504ea29ec53f87410e9a2a0c537826b13fe05740cb897f022a09d453f8a7b0e822a0c22292210e2a1c2c389874d14de09ac1968ce3130d0cb65248197093e123c2228179071a457440085a70f66070c10a853d124509d608a815d032e123c00e8cc904ea136405b427582ba065c08a8cc9029209ac4ff832d022a05740cb897f07e209d2196c15d032e0454664814904d60b64153827506520c9ca52832d12ee107414482f113c60ada196c445004a125c3f580db182509d60ae8197022a33240a4826b294a1114195874f14ae09d44cc432b888a296c13a899c854f112c2248399065a27b2135c49f005e064c69f818e829333a43a78749161d04560ae8197093e11140178115029209440c982a704d625c40cb848f088a007405e83e719b509ae18786c1197a05740cb897f091e0074541874714de0cac05e8c6b07ce26c4395833506de15dc2ca824304d6299c53984fb0d4a1a02195c02f02ba065c24f825103260b662228970854f09440ae897f005e065c24f8193091e111400e82a705b20f9c19489df017a34da16cc445227e1114908819d230d0a9e0cb84450e92336c0d0c30f0d8232f42478445003a0f9c19480bd1a6e27ea0a4c15d032e007401781490256142c0d042478daa1bd403e89b8834305740cb801d005e04ac35f897f0e4234e437a843d08c229ba0a4c15d12fe1114224814914520d9435381a10e560e7ca2388a71e362e1c68b8a66834325fc0ae807d032e11141238a830e8e29bc2ca8a67020e068488183ab077e2922123c6f50daa065c24f848f08961114224802f0e3a26e435f8a670b42041c9559103031e0eac1cc8a488293112c22284490e92052435f85150b2a10f436a86f500fa14220a4c15d032e127c2478445003a00bc123872b0f2e02f41ea819302910696222921d034a44fa133c44521d9091e0ae8197093e123c22285a1048e099c8818429219d099e0cb849f088a00bc0f292ab031e0e641338275144a041c5264275874a0a9a133c983020e262a123c44b089206840f286d508c9079655c8107148906862258445089239445b8411582ba065c4bf844b088a0074224802f14f6079408a85951562068451e812b076e041c7288e4f04cd06860ae897f14f607942ca8ab1032e127c2258445089200bc18782510326295c1d28247034224c40818e5104cf1c7488141a18d820c3c0cb848f089611142248377274a0ccc38e8a691cca39440d08e1284a31b0437d83d10e45091e0cb844519b6123c222801d048d04560ae897f14f607940cb848f088a0074224872b022a1afc28a8d39048f0f9c19480bd05b10456395815d032e123c222801d2442091c37d811507ce02f401589f2822b2ac40cb801d005e28f409581070229091e558872b02ba065c2228031003a00bc390873b0d822bbc51e812b020e04541ea827913e6093c86f4115888a44340cb849f005e064c08a41e5832e127c2478445003a00bc21e8ad90daa1bd403e89b90d7e1b042d0812b156228f42c1817b820e44320aec97f08961114224890d02ba05ec123825103ca099c2cc843d0daa11f2133c24300620074664859704ce328413b863d19320a0c134874f156a290435294cb084e19f2134c4d91201099e32486431932099c43a88350ede229c1348a3d11d22c1a134c74f288e2902133c2670e9e2ad457985f70d4a1862133caef160e1aa413341e5888a05ec123826903ca0cac66d4269888a0944486815d02f60fbc910824704d2098c13a874f15de19844f941e5888a09444bf890d02ba05ec1f79221048e090c225844919420d9c27b826b0c7a)) (q (ReplayFast.packedGroup 6 0x1d7c3398a1c834b058c39680e90c922bcc2268cb682f703a431e8af3089a2a62083c163160e1a9c5a188a71e3622b446c8365020629fca2a824913ee041c0b488ae820f040c53f81072a8225ca0b1c64702c62bcc39680e9093e00740128497088e2a642268ab504ce1904326853f0a622b7c57f89cd012a31fc56485d70b62118c7c741638c8e01f40b1872d0e8605ec568853b034a15043238a39151e14ec554801d004a00bc223892d02520414320864d15d602544e0808107463ca20bdc7430e5a1b3424f801d004a125c223817b03f2099c553853f0a6224ac3268abd0bae19044df809502662b54040836d08c60a0ca7a8de91f1e21fc39987f884cf01f40b1872d0a7606942a0853b1462099c126826884cf14ec29a8aa30c8e099c134c64d136d099e4938031003a00942238297010209dc04a8f5908c6190455641f9951a14ec542417b8e8601f40b1837f0e5a03a4274844d151a19043268a9113660694516817b0a6a2a1a0bdc24d06c203a422686a90dce13740bd876f03cb05a418f41a58da6128424f801d005e150435d89b90e0e10341e2933b024a23720bdc5f70d9a21fc34187b7060e0c245028a2d14960f14b1e41638e5a040c07481a50a76299c3238a7302931134531410381d21084081872d0e8a06940a4853b025f191c54c8ab5089a2bca081c12f0206332426c8904825f191c097415d957e21ca097c10315e603a40978adf1532113429d8ab4825f040c587864115fe2bcc074844b089219344e68a99089a2ad429f86b9126a27b41138a5b05061b3c1fd83090a7e24d41b480810a622b240998aaf02c5045e35c817a8207112c22387510206045c0ae812f12ce340c949975b0c8e2b54343870115a2193452889bf074e0d9c1418a8d03ca14fc495808118a628dc0bdc37902420cc41b58332825f057408b80e90a76191c19b81c10a6a1074bad94a50e7e1b9438085ab0a8219340bd812f07fe099c4db8aad124e2a8c0fc8a4c84cf11344e08aeb125a2b0452981f986ce0a0c099846306120cf20bdc9b3150a2a3c4928a8714962a441b382830d5604cc36884dd06120fec13d415d822e03a40ae817b0a76529432381c1953e2bdc2268ab882f71d442238d03141e034c55e864d137e0d9c14082f90c82191c56a8ad1151a0794231853f0c6624ac43f87d50549057608b875102ba283c4c9864d137e0be4681844b0892190456a8a8d0d9e079429f86b9125627b4098808114a20c24614415d822e057426c88ee82bb14ec07484d911e6113432388fa827f27bc22689e4825f2654226898a822f1d3c1348cc882071d443a7801d005e065c1dd810301fa04fc664814904d6045c0918931054e0da41108a57025e33944cc412f82622c943d287fe822f065c3a8813f19920524135842101fa0eec3a781171332085c0ae83ff023e14cc51e812f158a0c1c1af955b14ae1b4409a87e31e361c041ca8aed0f6a202cbad85ab03f210bc16e8a0082bb085c07e83bb032e0074017812b15620a9c2c38a5707f605e40e0413f827e14fc2a081e5151904fe07e819708960074224802f269e049429d85311a0624ac4d58abd13da19041b48221137e1b440998a5115aa0a0c0af830907f62aba097c0fd0776065c00e802f147a048c1af955b0fc61d9c5928999022f107cbc74115883e045a081c103022a04bc664874f02ba05ec2978a3d0a7a2b144988221026604fa097c1970e9e127c24785a71562161c8774115820604bc0cb8399022a0eec320864d0c8e43bc38987110b0e28c455689b715520d7caad85f7049a581c3f441e581d22a9c32381a1889a2b42097c19707321b4c250848f092e0c3c0d04103832e12842478497025e0c3c08186d30732068635d88dd065a26e44e787888207065c3a7842101d233240a4826b02ba05ec5588103198e06843628aef089a325a0d0c377032e123c9d2833314d21e220bdc44508921b1c28a415d8bea3322097c1970ea2057408a812f0a8228dc0838aa682bb1d3c2108cc9147a04040838cc70a7a2ac2097cc511462040449341158a762e72074c44512fe05740cb8115025e03a40bd81a1073206949108267161e1c4c886853b03c9099e0d0826702ba05ec074874514820b6414a893485b3045409781a112fe15040d2426782ba065c08a81a102f60e64074897f088a29fc51492210e2644340808107124614fc53341a59a062a0c53f874314dd06860bd80e9022a1b4c0ae8197093e123c225844500620074224802f0d6a068403e89b90e3a1bec0c981a5017a193432394c084a32a0c5248a29124629ac1d58223020216c43d141a5834a300c80881a31f89069688190bd034e3eba0d0c1150d6a05ec0ae81970942123c22284970e561c844e781a521d905ee074811502ba065c00e802f05ed03a608a815d032e25fc24f848f088a0074017817b04a2064c133872b07ce02f407481a1065234dc16c89df0e9627aa16cc01d005e1504505426782f6045435d830f0da605740cb849f091e112c00e8449005e1c7446e8d07024a15042d0417b822a04bc0ae8197093e123c0bd82d91a020cd413342d9825e05ec08a864d198a1904222801d004a111c5878a9915fe1d2c56f85410a6a025463f92ef1591099e222812f02f64884250849f022a1b4c18786bb13721c1c0ae83bb1a022aac1c982d882f7) (q (ReplayFast.packedGroup 6 0x5e469c8b3d22890f461f083dd06f656d412e433f867e346a1e2c6b519790dbe109811685471afc65e41a5822e4d0c48484e901d20f1408b844b088a0f24480836f034a1af4314863d048623bc47e8331050622944568abf11b20a8c23d80810c6a232c339837d0ebe237a0d2c4e903490f26074864703850f1627488d70c9206921dfc41102765b52081c103011229fa083c089020e2c3a1ddc5b315990ece01b8c7a854b159415243a3894650a214ac2cd05290e6620e82ea82f7104c0bd43938336280a1bcc03b299d0dae224856a86c70d8c3b443678daa12321b2c6c71a0d099e2b18266849300f4124435f808211421aec3eb18c90cf63128ab2866b131423a43318d4a2d0a195c4ad274102263848088860f00d445542f7807a4caa16cc30d0ac10a9e32992b4854b1a4ca134295807a5a1a13dc03d2cc909ae21f940684d3124c9e54267895a57f2126c0372b2909261669688843312fc32d42158332275a0f2c44127d5056e0db912c822f2414044c1e5022e056c0448d2f109e4c0c1b98437073e0d741a1841305d608544e389f31432086451e42158e9a357a0f2c11702b602246978413093e123c00e802f2a82288c6189303086e35442d28bf906fa0f1c091811583261e22044c15b022e041c074807d01120dec42786430ebe10e45858b0314421044206817b0d961a8414389a114be19240e086c7148a0d9445882688113056c08b81e5042a18f412689c713861a843658413088a1124981890b086e09241ae837d06e60e7c4d48913135a0a1c18386dd114a229c0448f1b12f631543b485cd022a03f408089b7041a1a1c4a081cf0a2909361268a9506de23bc5119303086e09244f08373073e281410c8a2c849b1ea4126893106da020431e8afb05064c0c21b824906e60e7c50c8a3d0d5a0864b9689f30486288c5fc82d2849b1a841b7824d05024c0c21b837304ce4ba436e82f5114e3c6c26c839f11c6236c62a83df0202233a133c39f06e6247c10c89171446232a126c36f0d424c0c21b8373073e09244fe891b0dba4c6c45389d51e360f7c62a810112950926981834308260baa10ac10709b224220f2c07d02b6045c08380e9042a2c2c0e08af7196e2744124875f1442093452286c703c90936126826704d314f449c426799fa0204989424995ee2c2c4e8837d06e624e45228cfd01020934456864f11b20cdcbdc8a20842b045c0ad84d9086e0e7c98183731202235c47d96e111c506960e180e882b7045c08380e906fe056c29d8647034907de68489c1135a093c4d241c391f623bc22688f283430684553415b822e041c0ad811906fe4c0a0adc11706fe056c981864700fa1b4c08b810701d2128424f81c1148a1ae40e188a882b7045c1bf8647020e03a40ad853f034b4c0c0e0416386c208620adc11706fe041c0b1815b260624e20b1c64700fa1b4c074844b0d0e1ae40e08c272279056e08b837f0ebe191c03e86d3020e19344dc8641191a0e7c0b1815b26062bda0b1d30313a1056e1b1808118a60a041418a14822f041c08180e90896112454181171452058c323864102b629cc53b892306c606942268a670d7227b43268a4913620eb41418c56834b040c531416382062ba20a4c1f5224d045e0818ae90206058c0748647022e052453941638206298c081895701d2127c247801d004a191c0ad864d14e6248c4d88095089a0204533853b14de16942c282231e99056e3238a7301d214fc0a4c14914cd04d6040815a8263111422486b90a29041e081872d02c634bc083874114f604c43a086e7026a103451e86ad091e00c400e802f086e10e41cf83c707920dec1be89f3017a25bc4e382711262048c0d2824902021dbc86e90c71f4e22e40da82c50e3504d63a08a3d0dce1b3424f802f14ae101421b81f707be25bc0c98135138e0dec321875f08722bec50c84110ce626640bc9148826b242c1d686ad060e0d841348a190502099c21c841113320e340bc87ff224e1dc43ca8215170e04d44988ab10a662b12133c30706820df449881012ab61f8c044826715d909a61b083ad060e103c19b875f15f60df414189310202556c3f1876715da0e34133c13313322b142e5820c83ef1d040fb8a1903f3103c51f875e83ef1d044f98a57147a0eb420286ad0dce127c01792970ffe1ff43b888bd034a10e42088999032a07dc3218afb0ce6464439b81e9229107de4f98a3d006200744e3827105ea265a0d2c35d06f60c7c12489c68263058c08181070e8229ec3968d2f12320dcc0e1874114ae127c017896f032610e44858411005226644988131042a06920e1c373081a0f1421a41a58dce0ecc1c6817903ee20042dd87b3158a070c2c3852f1561041e0d28ab5020629fc083837302c61cb403e80e9196e113457986c503cb05ec21c41a58e5a01f40818a7f020e1b1cad3817b8942127c1a9840d1151041e0b18b07020629fc5208365020e0dec3218aff0c922bcca6488a5157e1edc3af8a1c820f27340b18a41020629fc08389cd15e6093458386a706ca53244538f1b03c9041e0838ab502c62c1c52086a706ca0c1c3968d2f0c7a2bfc65b82830d9a14f429786dd126a2b24452813308c62afc57687310c69041e0b18b0714821a9c1b2810314fe1cb4074817b15fe1b744528abf034a27341418cb7020e11ec63f863506fa) (ReplayFast.packedGroup 6 0xbc1618f568423019c10842bb857e0aec90b43b5886e1ddc5c443a5899e5c0a1d0d3c306b50e6e20c945086e33f044c88faa86df0a1c433884b0c610da621b87771ae10d961058c8886c3158c267824e869315440f2400f801e56fa19fc719133d0cde36786d108cd094607b93c304a10cce0a996c6861b232417193f6861700649f94305813e4ff20d1c1a3224d0a4e12f8574803b007462d428f803a0c1213cc01d1645051e00e814684eb00749f4425f803a5132128c01d2731093e00e84a8822700740894033803a00ca123c2c52305085e69983f68423520499c41f789e2162a0e1c41b0b920bc20e0c705073506aea8291a4834b00d401d8fd883430c2c186875c831f1b1c1ba833282f729d4a4e41799786087c10d8217178905a6ac4950d22b62dfc31f85332df105862ab88a08287074ca0c80a10ad204d209fc719035504ee30490ba826b007407b80512736063c9e18211174e04ec0a1934f04be048a098c7450e922ee2097c5ab03e25d32088c653182904360888003021904b603384bd2602000c9b5411787c20b52083c01d051e0a4c0194103803a2a5cbbc832e8203066c99694f681d303a40cd898c81d3127489340b78ba62a5a044c0e529c500be1648b3e804b06d463e401d81d200740818089003a00bc583801d004a1ae40b4803186fe10e2017c6db022d009600e8089025e045a00ec11708961124369802500fa0d8401286470c9a070c35a848f003a1cac52c827907c60f7405e817904ba04fa012c247005e0d2436980b7091e112c00e8449004a01f426c864d0c8e1c740e1803109d214fc2988131012a03f40808ae715062bdc49c89d1044e04d464083ff085e0ca405e825d13f5040624f84970bae1b340808a5114de2af449589bf061210140408369026605843d08aed05020a0c507833715a90406223874b1362248c535833f01023e3c320846314ed00c60bd81c2805f1cac4388349016e127c24785f50c9a191c080812d0062037c08385a10a7e14c424f802f0326125c2eb820b049e48540e0825112ad041e2cd8106806300c400e827705aa07dc13a91c6825b1cac24f803111ba04b40d28c188203070c323864d0e5626fc0d08ad10a7e0d942cd892b146e259c1b7810102690d2618886fb06910dbe4b3892b044229ba1a4c6d30d6a26e213acc3514920ed451241c18382253c1d28a2483830edc1d0895282f706840bd8c5c834b045c0e08647034907061f5859b0e5506961f58437022e1ad40e18c5d034a32f41ae8106834b17fc74f4107820e070c0e081a10e96084c62e4179888a0074224802f0a7e05e20bdc74b038105a61a4817a822f045c0b481070d7a19241b7807d016e136413a827906e20d1c1a9843307c2069213cc72b14b206961ee95b4822f05a405b849f088a11240178447022e06940708279020e1afc28a816f09b209d42a5843712160f2c1f197b118210f1617183bb80824d5213cc169022e09e403e837104ea0ea61a38b9a84f3165408341a5834a05a405b8031003a01f426c810704ea0dc436b834706a60d5c3278433056e0f841ee827886e305a413a8107089611241b041a5822e05a405b84d9088a00742248025092e041c13a86bf0e56296428a83e3189e0694072875f19950d8638e843685470d84629424f849e2b9c1dd89a0849f093c4c985b1131d093e2da85bb1579045e0e181690382045c05b874709b20682047c08f2a4105a603e83c5011205a41e48b07049e4d34520424f88264aec044807d079224d422584490d4e511c4538f1b049e27b43618ab511ca0e7c1b1424f816e288c04489f7185e213c98d89cc82d30f1404480b708264aec511824f13ee24d45838af306e233f435188a71e364d3452081692acd093e05b83c508264aec511807d038632f4151869f0d82045c41e83ef049e113421e843513de511c1b8810507522592127ca311552279412783a90cf90f1605b84d9078910c69ee888528ed0fbe526844d14a50f1603e83c50792040a1e2c3ef038601f4539844d078a299a1f7c07d0386332465e82a30d7a10c42268aa70ea62ac21e4c6bd19790f161518102848f01f41e241c380fa091c0e183c907de0f161e2810287df070c1238a63151a1d4c54a43c994c62a343a58a9e848f070c12383c908264aec03e8cbd0d7e1ad42a643c9848e070c5468a9f0e8e2a5432686470fde123c018801d04ee10dc1f183e113c202f412e424781122a620e1c4d9016d045e1238ab0816f02dc1e481c311e601f408b86bf197a138c1f743c98a760f22123ca95089a2bba0e1c4e901d202dc2308541048e070a230c0b708c214d4232824709d20fbc07488fb038211343a48a9488cb02dc08b8449088e1bd4497424787de129c08b86bd048d118627483c90a9110f6492844d125910d635e86c1147110be1f3872a8853184c8ba43b5876a276a1e8c6d32dc50dbe22584450c5102de05b83d111d60dbc47c43d1822e1ad41e8440f87d61caa1e8c3d111f10ffe522812115710fee161918e87df02dc47543d1816e23ac08b874b048f091c484436f8ea6240219fca6b0b622a0a0d2c01d005e2bf20bcc1230a2902de08b81a511e61afc1b788cf091e007405b849f089611142248497005e111c21b83dd07960f840c988e711b60cfc65e890b07a210e41a984110e3a178446985150a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c47c492b879e2582493c25f0e41249649987390dfe167a491ce7b1cfa46ec3e89196923f00fcb93491d9bc237747a887d11e89116e87e845b24a91fee32982cb0ff5246e3978cc2923323b440349179eea3e446f58de90fa1106e73b8e75235a1f448c942c783c626440a441098fda4bea007c2c715b61e143c087c90f36106c5a2800f0211244e86e90e51c8e39143e848018492480a084c03f021107f61cf81e7033a07f44bc8800921b290c9e94909857258940174475898a11d4abd801515ad24162b39484920317c4290428f8be20cac147852091ff3d248d68b2d22ed0fee1fd96a091fb0b8c7a4919f256e336c1fd953c8b2f01542cb92ce91f70b8c7fa48e791ce176247cc65311e70b8c03388c92a221e343968821296a175a477c5a51266368a475cf472a0a3d02474d68b2935239e67385d691cb1cbc7ff48e3abf206521b2c77706c907f65fd8c7280db14a40fe806c828743940a1913691bf05b4bd148d78292449c2ae86ba8fd712d43f547e98fd2480a3f5c56911ad06f616484f1037a1faa405c4f1101523762b185ef12aa140246dc2bf0586479a46bc1cd0b49234e33194ef08a5233e9348067213d232e9e8911e918f4f448fe46d1a54e1b4209bc709026d22ee34b824e9173020458848b1928618ca457c56f049d22b617192368f970a5c32746cda986079c3e5467ba55e08a232cc67b0cb21fcc33c86770dde17dc994467b8d9a1b3c33d48ab8c260f0a0e4c56903920942454c197129102d602880a1038a54a405a84910269229eb2691269143078cbbf44a1859a128243ac2cd131112c628384b1272a5bfc5d94867829255c241ec415072d1c0e34493068b4f169c7a381b11e4905860f3816088771c0c41e4397872e1c0c21d485f93da4d02425c4cd00ee14ac293858290871544bb9483d8e0a093a406d591075e4f4a405c0eb008a155c0cf85152532281c10e92e68e371c6c945480199a230ac0598b668fdf5cdc171888b0fc2059a3f5c7190c264f743f58819091257a23f5d46327b91e8e3d190a08ecb1d9439947e98e2a1c5c92847e785822ada0dcc4e10b3d042618d81b902111f4e162808c8f4749e4a3c877d254e1e1444987df1dae1e8c93c47d1858a1d9405547cba5524f4a3dbc2e320051ed622693fe8ecb1e143b2877c8b1f0b8c915427b83761c4c94e827b0f0612242c747b386520b4a3d4cd170d7e5a4a3d3c2e324611e8e76c87a28f4b4f4492547a380ca49ea3b8c2b327091dbe22086e48ed3214cae247658fbe224c95380648e670b149fd470d809a1c3238dd3c32b5a5222386c2b32ded10c632984308e0f519442c932e8d7310fc35c92b68e0310fc35c94d28df70cfc47696408dcb1ae446446dd806a3d9a368c6d10d251b5e260858484cb018414d82bb04c9161601a85848da322dc2dc93d28d973104ad289bc842b054c10a46c9a6621eea363c06727791b162a881b50bce13e233fc0350cfd1b0e0a98bb0877b58c43be929c805b00b41de440b83ce274a032c2c50ca60b8c2618b4100024afc45b88c927a654e433b828329ea019420593268d774f4c35cc7930b8d1ade02082c5264651e2359d18123f606d47f946b189864eca353d6772616530a352c1f12b064de425446a3808219fa350d47b0e721bfc127458d8b1a06cca18461f934e23020dfc717037d16ce1d6861e887716cc21d80a5049d11e623c9660893f155424f46078d625082074c0a701d1139604f8606877b00642724163877a058a135c09b04d51a7e1f0843686c71acc1b1469b8a1659a21e8c3d1184d1a56368938c8d270274604468380ae1a6a07cc4c501f11a0636892b8882f4f2420b4607887e4bda153c6cf054d171e04e85c684eb029413a41bf837e13fa1b3c60706cd186663886190ce3367c6b8874918e1196e68a8ced0e8a344a04ac04d1aba02541b98a2a89cb13940a345bb8b762e5a325cda31b421d046cf4147828e14b231fcc9519261d04648463594fa1d0c3a68ccc8c5329b45d597290ea62eea312cb35165e1d445944623af9e2cd230fd37727b20d6a30cc7472a250bce179825e8c1b2ca45998749166d04c6ad781312e562e322ffcb5116b62d3a2fdcd3b0c3e34f22f0ca7d1b8232fa2e6c41f0205172ebdf85c998d225422ddcb950e822e621dccba90fa237243a28d88875b1b64ae343a7874e5e446b243a7874e0ee41d68d5a874f35141d38d4682cb2ddc0b283a707722dd22d9c705072d16c60a980612781169e0db81bd1e3916662cc8cac8b37107ca1c459999821d14661458d83e206cc25445878ce250422c2c0610049160e50f80d48aeb1eec3dc87ad254e22ea2b5c0710fcd15860598bfc8a6f1094aea4257807e5b9412b84e9148d14d60f8953e8a2b4a6442c81f689f71f7c99244f78bca1544a3044e392b227c49d244a98bd242fa253cc7501662cea0a4c1f10291128601e9684893f17ac386858c893b508c236449789da13d4428448f885a17ac117448dae465044893447d885a0bfc9cb822e88cf1a4c343851488cb11ec230c03b27ca11420d4c1a91e69112e1628f6288934cd444444478ac6396457a4107820e18ea222d75501ad10f62748544886b145c2a244338da211ba20dc31b03720432202d3092b850ffe328824e87df23c47fc43cb837e506a1e4d62f10f906260c48032876f) (ReplayFast.packedGroup 6 0x304c01e94110efa4a9c9ed81e3097a019c01280a7017e48d4400c4ab014a131c2f9977d115e15bcb2180e500fa17748ad8b7f0dfa180499047a3832248c20b0c191007a1e8c4c087a302c245223d1c03d0f4650440b0877d254e44ec46491408f47064401e87a31cd6453c73487d122d11e8e0c8803d017e4dac3d19246832303b40d6803d01fa06444008449108e2c244789657122e2fac057484791f2499a224c2e3089120060c880ed100249a476f801711e249fc4e08f92900306b403387a7246a029c05f84c711aa488a3d3c9ad26f24dca0c8c0ed035a06443d39245249a495c47880670bd25d147be47a78bea03b405380bf0f4e48f492488f101ca04ba3d3c5f5095a00f405380bf00ce4dac459924122a22354478850716123de485991dd02a6073c4a54657839e20020c8c4c701da029c05f88d5240903b6076920701da019c459920b01da195c444877d254e00f49b593db03c6131c2b1952b0322158ca958419241a092490195df2275064600f84ad049e19448aa925908320b344b181908caf03b4904888901da1e0c96584f1035a4f3c906423b943e182c30885530aaa5c1a076c0ed142a48da076ca1d05c20b7450a8eb111121e043be881d254e10fc0d6803d013a0b1450c84bd00ce2dbc9ed951903c6288498e94330c161844219823b13da03b43d3846f0a3a211c42886570f861bac49447a785ba3ac404e886d144a21e43e188510aaa1e9a219c6cf086527b6162881d035a00f411d80ed246a131c2b185f10bb2145c237886d144a27b2510ca19058a2dbc50a923509ea13b427888890efa4a9c50c93db03c6019c25e82c5143a0b7450a8eb1103a1e143f680a7098e28840808ee30ade17cc2ec94e50a2e11342378665144b195432b942e944313a4b3596d10e12113435b4a1f88fe113a50ec8890efa4a9c9488a19a4562856444877d254e232401e879f9d4e3a8c3e892288ec3300ca4191268c0f113423f810b021e209c0aa955484771e6c3b0810b047605543cf410d889a181c08648438bce15440f888432b424fd2507c5032e01282e21f85c68997078c5d196c88963130c32984cb1de1005e03e84ad098e141c56b93ab002e097c2584a0788f65b4209bc4ad098e158c9d58137049d1db690e922508f600f44ee876d0f161dfc40996cb276d2816b8c88c8867f5cdc476833e94070bfc3a28b0c87a70f4cade81da899f133cb5a4869898207c44349582940306c40a9896e93fb43cc91992a3228d27de15f89f693f7155c0da85eb0e2659e427f885300064a94a7648d5895623524fbd5f3279d235647885f511a925b639584371eee3e0438a82c312d927ce0e594dc93df06c40f8848f26f24f6a2d4c09d09825e644ed43bba2a6466cbc09254854f019c25e8041087e0274162947929221d8c1dd877d0d5e182c16e881d03420cdca5985a909ba21b415389ed90f224843e186eb10a127aea38817a8c4f1c4c2f58626827312f403381388a231a2428883d093cb0b1416591d893c7071c9f846838096029c19482b30ee20c2c30481230d06065c274931c8ac310dc3bb856093c3142c13349df8e5610dc3bb8a5492db25b44dd49db887e4aca4ecc72b086e1ddc4ebc71309b2362a21ec517087927562f4842d191121a62f3886893a72974ac049d1ac025b624e7d19b276a454a4e6d283116646ea4e3d19b0b62495242cc859089d0dbe23d84bd0076054cb6c940f0eea1dcc0f58813254e2074228844f2522519c34c860b06dd09ee162827a92df17ac4b749c388f6407a49fc2c3127d27060a981f12b064de411849bfa1ee22cc92049bb886e1cac62249b9879e4d224dbc1bb231526ce27893ce93431e2c4d393ce8ac3158463a421181d6066410848c7a3f2268446345bf83e217a42df49b1a3ba5e0489849ad83e257b20d1c1af034526a695493f4934b43f49ea90ca90b321649e749a1aaea4b6a0e0d6210382093a345c68b2d25267e2568e891d1a25cc32882691242073c38a91a4933b19444b94999887e4fba4cbc0a50ad2093a4c0d16b26d649ea4b4c98112d126560bc8bbf13122ff2149c293049d16162608f930b0a49ea4c9d27f2e8e49ea4c8c1e3091d062605295a30311263e1629236931713a45bf4101a052262c8b5810124f5263626c8c3f185a0be4607498ba50e0b1481449898296089c4bb498781ca537a4c1c1e703e245ba4c0c1ad03323f3a4bfc4d9187d25ee0f38855833e110c42a848e877f071407b83d9078e048c1df95dc92f30f1c602482b82565c3c4154977979632241108c0092e70294bbd4971885a2cea4b7c42d0e2657d24b3c8ed279d25969bd93da92c7073c901495fa19e3f6401e841a92b7066c0d690b892af15dc0da883a92a7038c7bb45cbaf8e13642e5495183c64f6c903494f85c60b0c0b387db07125a824a5c00f24052526a6992828da320c4368426f85da0974137494383a65372457c4c7115d2506936816724b9139e27395aa862b0b8c53a8314859b06cc166871511a124f658c84d917d9243e2b7890f2b6524e6182878b280924d6171920a92633b4c76887d1248124be3298676851f131c14746d189861b4238dc1c70e3504d60e28134808f011cafd492d8bd2584207cd71301f100b6013802c826b029409a469389861a4a07cc4b501f123e67678ecb0eca442a372c4410dca)) (q (ReplayFast.packedGroup 6 0x3b40d6801f098a117caba95971bda01c211cc16111121e0c965877d254a4a9c21f806501da06b400f84c5007a149c2f993c700be121c11c84c326d251f40f186532efe3cf211cc1ad01fa3e747cb9671279d0436262803d1f2e161c7cd406582c20194444878325961df495380ed003e029c05f80e529c608e408682f9256e116eb99928485f303b405f80a7003e0394a71806502c206b401e9257249e0c544d98930821b03b405f80a7003e0394a71816102a6018401e88890f02083c04187830f7e1e6c3be92a70f0a224c99e81ad0be65df45d196c90962078c77880c10452121417c8281248a494c481810d26b508e60b0815300c200f403288890f02083c04187830f7e1df495381ad01da08e4248823b2d92078c77880c10452130c17c92588477495495b9288847303b405f80a7003e0394a71816100ca22243c187bf02a601840d6943d139a597c92a4071807a13c411d935a80cb01844598160803f03b4a86862b2b12145c0b0806508b6007c261846f11121e143be8893105e11fc03882e30d9a24bc2568677133a45b2038c0ed2b12145c0b0801f08de22243be882f08fe1e143f6878708b601c48ee8ebb1d7a08e492a447f898607c42e1446f803e130c22d80ed02d205840d680712a1a18ac01e80a7244234dc3298931015e0cf63c2889329ad007e22d8161035a01c400f94d50679007e22d80ed02d205840d6803d003e49cc92282bd0d9226b200fc45b00ca12b407684c502c206b4a86807f11121e0c3df846f24ae007c2fa81f12f021a842f4858d0c8245541179203039e29c2237c16111121e143f68eb101da117c2378ee92512225ca1986130d6e51dc23f84f509da1c2c32a970688df058444487830f7e06b44d6445ba7a203b219ed1ff135a4782032c0ed27a205840d680712b12145c03f84c508be03f419e88890efa1e043c192a70f362054965849727aa565c27885fd26b611fc41484cb00ca4f74307861508b63b9495f93d30312001c0fb821d08dd0196444877d254e1e1444987df00e203b426288c723ba3a6403244cb89e247fc9ee9288892f058444487830f7e03b49e881ad092e494c4d69284892f058419e88890efa4a9c3c287c90fda1e1c07693d100e2132c27995910c26566c75b8238867b0cf4076816924390cf607693d102d20584ac48517098a4f5490f4239887e03b4a86862b00fe117c32985c7059650cc30988970cd208e423f86eb092e209a0c4c5530aaa1fda038c0ed0e1a052c0c4807127a20cf21d6c25f0cb90cf60b081ad01da22243c187bf067a495c2f4937e867b26b4b0a418982c203b4ac48517098a4f440c4833d27aa16120c4c161035a03b401e80a7017e05a40c4921f07ae304c4d480ae831312b40b0804d01da131403883ad2a1a562405388890efa4a9c29285f50b0a01f4bc094d32276007c90689730c0609a40c4865d0c86073c343825f079e0b5421b84e317050cf60b088890efa4a9c19e858582c2222407684c30f0a224c905950d0c560b8c497923289e7252492844cba3ee534c8ed433da9a64822189c5e906250c5607680a7017e0c540b480e4862b12ac2629509286e11d4297863d08e600544fc4161a322130c07684c502c212ac19e803d014e02fc46a892303765174265877d0f0605a495392cb123a4adc4e3891f2f4245f20b0c161238603b401e80a7017e467453a8315237a538c2fa886f01ca4704ac4950d1136149431b899f224d0c560b0919d235e470c278827a82c305844db81610b0a0c548d691bf237615442f287e4862b16148c68161230e00f405487870ca6130c04e89db231505862c280ed098a2ffc05380bf095a538c2fa807d062a0394ac4950d0a4a18dc336877d0ec205843b284f311860b8c893865723351d967418e81237e1d948cc416181da13145ff85f50ec212b4134850112e6449c4618161237d1d862568197180609a44b9466d82f652749db919b079e065c2804585898603b405380bf27a2132c044918a899703b49e3805f0be64f4401e80a7017e06ec07284cb26d113ce256862b098603b401e84f312e6194430182690cee065c986888e89e7449c075876088df00f40dd9336862b00f427940ed81da46440769183098611bc076831488df03b42378f42890312b42cf446f88de03b424044f3883646ba240c48101fa029c8c8895f230629d41e24481807a23c4240892323791206a2e877d254e4644464918288df03b48c444498ad20c660e782e58bea26d20c8c82f254e130c42140178be2131c2b18955002d0586124921481db03b43cf921b0f3e16142618161032203b41728319247e3e1c171876c8633019c01e94110efa4a9c95f920485cb019c22084c3035a00f407e809d00fe1124a0893690efa078c0f581ef254e20740d092bf252210cc4df82e5098e17cc2b785d929ca145c237866d0c5a12043e188250aa61554576889902aa13cc18c88088893112491f479f8b0a130c0b081ad007a029c05f879f00ce1e8c64788008f471e7c03385850986064401e87a300ce1124459924e8f475044012877d254e4afc905479f8b0a00f43cf92068b0b0584052819101da00f405380bf0f4650443c287ed108e493493484ab0b0a5df445780e50ca2456c9408609058a19922c2d27f1326262c2c24847807a1e8ca08877d254e4a440b080ed017e) (ReplayFast.packedGroup 6 0x23600f808d0a1e448a046c08d24e903068888017223902360328001004a281c2f9928700e2019401a936b08f6000401284c728e21df4a72856f22e1019600080651f3901e6bae947080cb000400f8f310a1e3e340208071011a3e4c9b580791e7e06d4032408d800200942f98df11bde007c798807101120d04b6b8f3f04b227ec7cb40898a4e11dc046407980e2000400f8f310a1e3e349db877d254e010401285f3098e4dac9ed97851e7d01c60008f5300e202240008025278e01e4010951d0a4e17cc263801f014e02fc86c80e517461904b6485d70832150c2a5841f02365b52046d6832702594a044d1b7233a470c013c47b054d0006044816f011a049401383cf01820004a53870d2306482489d812d240d0006044808d004e0304165812500020104898917526d626c49e889e481830f3c0b794892389009e092808d004e022400080412336069c9b89251047251c492a877d27a215bc953924b27b603040f1812923a9069e092919b000201048a983bb26d61e92092c08d004e02240b78001014e0b143f38a750d9a451ca44825c811b009c0448001011a0b8ca4e87850efa1f7c95392bf00be27c414b82fc811b48348c18089011a009c000949d0f0a1fb424380270986194c000809d087e52743be87c30a9e022409281d5183104960448027000252743be92a70986194c04e843f0f86153c06087850fda05bc020810126d61a0c9d691308203491cb9e914c818325449454027804e263c9074027a3220224000804102020494013927f2512495c9b5916f26e2116a013c0010112009c080949d0efa4a9c0d3924d23ea599c02f825722ca079c0604257811204040138001034e47d4b33805f249a52743be92a70252078c060c58f0181069e01391d3000252743be92a727b6078c020936b01124524094c16f0be6131ca44890e824b52743be92a716de4fd42c7924c82030224046d6bb0c865432013c001004e184c91b4027811205bc0258001014e04948c8949d011a1f1c3c2877d09d200241c987ed0f924d2400283170252009c07b917122aa45bc9e881372e660402092c29723220224121816f00960004a4e808d0f0a1df427487c906160494094819704ae0e4c0d39387038e45220d3c16f012e1364a684089803e43d400080892a1a18acac4851727a2131400f82c1034e269487d41a78986010400f82e3034e232c86b823922350b06261800101125434315801f095a058417181a71196435cbc094d321861e444b988932a3d069e6059469125d0226000801f21d2010400f8089034e010400f8067176e43ca0d3d1151ca639543e84001803e000428790e90002456c304850f00e2007c5a090f28003007c8769205000227c402f8071257e1e2c3c883890fbe224c91082e309860b14501947e8003488414b807100024812097d5170bea19343e7407180e2488a076c50f2445009600f802501da00d40d382c1025e143c23f83151262106c36b846e862b11fc16081a701da018424b84b1224e0c544dc44b1825e307424b80bf014e039416080ed004a11fc32980350e5e1214ac7873917325a5c9044497887e009423f8653025e0b040d380ed098602748cc9151183a493ca3881b50f0a1df477887ed0f86078c2a7928b090f5c249014485879e1fa4490447f85824832097c2c101da009400f80a7017e43f486580e50dae43ec2fa812e88df452c87b8c1d247d0c5600f90b9014e02fc89380e50dae0c548a742c181da00941608061006a2edc1a6c01f21e6143c91042c1804a03b41a6846f183a4adc3c5877f12c202fc160935713d64732160cc1d014e0b04a4495b70a7a03945d1871a85830b044f5921288df009407681a700c200d45db9146869b018401a8bb705f3007c87941a781da00d401282f9069a48540d392b725525c820d3c2f9069a48540d380ed004a130c00f90fd0a1e49049db877d254e24d44ee434d85f203b401a801f295e1e2c3bf892b069a485cb9090ff0a1e490a1a6d4af0f161dfca618961276e069c53a920285f303b401282f90efa4a9c35894af23190be617c80ed006a5c8c0bb80a7017e0394105834d0a1e11bca61921c88df46a40bd9196869b05dc00f80a721a6076c1a642f982ee03b401a8025003e029c05f85f501ca0c5417c8b09122628344fe43158bea07545d18c1885f302fc05380e5004a007c17c910f025e433a17cc01f298605ec8654161803e43a2086c5512b3d03b67b680ed021a01040128f4304723dacbc08c1d1e6904360b0810d004a007c7968f271e3a007c17c8f1f00b62c2456b97751e550be600f8ddb1bb200fc3e88f22821b007c08641618a1e3d9a086cf8b0a1e3cba076c01f1e4100960389223004a48c491a8089183a4524bc09190804b3dc491a8061098200d401291908113007c87a4071803e143c87a4065983a3e5a00fc0a7017e03b400f808900ca03b400f8071021a54749e3801502c23e34255863d08b105860b0810d11121df495380ed278e017c95284870be601c403281ad003e00f4261831526d2228479c410d80e201940b0801f007a043418a8f871f1208e6a0881910ef9043603280ed02c2007c086407180ca03b40b0801f098a22243be823905f201c47cb95751f350be6b6d8f9480e308e40b088890f0e10fc032801f0b8e3dac0b088890f0220543cd877d00ca))) (q (q (ReplayFast.packedGroup 6 0x265420081c305c630aa07fc02b04ae130c21f8013000202749e880ff1c3e40348108fb705c6232427881b10f161e444d388130fbe224c94c842d0bd6521418085910b16092c38885530cb103fe0008fa901fe4a6440c87ed100d03fe0d884f100264f44000861302023f9c07f8fea8203182c30986110ca617cc0808013056606c427884c3087e01fc000809d017e382c70484010bd65a640c482ed11f623641508caa8203004c9e881b109e200047fd80ff93422322032c2032f0500ae0009003005607c4260800100ca4034a6980798f1e218c0864065805607c42a884c1087e027432987f310c20432015c551098210fc000809d1fc23f8c32987f3111e3f541718170802700ac2628315000202fc0098f031dee194c17180651dfe17cc9e3852701ca017c5d18df92a21019600080651df210fc18a8f030ca6130c04e855109161fc44318893060d004e03280011ff2018418a8001013a004c0c884c30ca6044407f8315002606440888e9f0ca6130c21f8061005613142bb8001017e17cc29380791faa3eac41d947d09e2214c9e7407b80f618e419a401380560c5400090030c5654740308001013a130c329801301ff402c4ed879311f6543a009c6530c560cd403d8015098a522ca8e86cf007610fc0308bff08be000404e92b705c61ae4044878b0f221e342a785570aa2154c2aa89a70712204c3ef820f1c3a3f2c70d8a8b242a04047da84f12532184430587f710f618cca7a82852a4e0c0404180130cc21d2c07f859080570c54000802b034218ac1a48f031df63bdc261865305c619dc44a879311910d2601581a10c560c541a480012046044480343498056068431584bd08f61a6440f88230f260d241a6929086930c54000809d201e0e841a4900a869b0b8c0c8402b8002526418a8065203a401432992bf0f160e2401592ea834310fc0009499062a06843048353069a0e4c40c88110fda4a9c1e7847b0836403c97c82f525210e4e01d8001075d0d4e18a8001072506860009499062a0d4c14b81a1069a0e4e1e2839311010d3618a800100760d3440883af82520ebc803434d800252649538465079d068614b843f0002526418a809d0c22182c1dd803b069a4a9c40e81a1079e12f423d84330d32106c807948d25221dd416e88130c62113c43d84eb031228943e1441ba54e0c54000809d0ca64adc9d383a120150f3e0009023256e401a1a6c001079e11ec811834d200d0f3e3b9803b29190d3632988110fb20b8c1a680890e920c021ddc0011de90e4e0008f032e823bda1a9c0012932193c36d83bb07262064408881b0fda4a9c04c83cf06a62074953843f0002027401d92b70342389c81184bd08f6519c34c837925225234099887306da0b8416e9326879f0c5400083c5256e408c23d929125f20bd465a43c5900e3c0a1c9c3bb0002526418a8393075e0d4e1a98f02875f000401d812920464adc1d78806877710fc18a8001201e3bdc80384010ca611ec1d0900b0e5e17944fa88bf0ea90e8600080bf0be603941d08fd487270e4c0c843a18bd62e4a1c9c00129320c541a68353862a00047799619257e1e4c462434d800200ec95b879110660d34227847b2c323f6a1a6d2b70f2220cc3c583890d7200ec226857d0af2147cb0782fb0eb50c560009000860f154426284c30e5e28d42f2862b152616f2032c001200201940c8c0012005019605f806503210bf62f984c70bae176420f82d7003906460c882f980023f4a164c8531102201c5a28b6a85832b944998adc8323095c0c88853058206c4bd042c18aa2143c0008eef0e5e21a2153c557277e110a12bc0011ffd09360008fdb200e3f1c11cc5eb085a0b8ca8042098e5e02220d3c0011fe905c63298fc2811b23b4b4d400b887e4f840464007800e002c2618171000f155c32984c31272171c00387b129d905c6008930082c31ca41d6412d806e054c9d7824c825311ec228410181ee071ca2f83a0811b0b24b3f408980c20b8ca884025858a306452781970e12007e05692a128fd000600f8001004a029c038c0bf130d007e080808d01120104038801f000200941628bb7078a017c9e38916820300047b1808d81120104038801f00c22edc90480bf014e0004012801f011201040388061176e3a7c04680790be6194c072891f090a04048c181c7036a17ac5974101803e130cb9e80411cc612340808e6108f60c1a03cc5f3098e2ffc03c812581ca2e8a046c01f011201040388061176e0582044c001004a029c05f806500023d9c00f807100c200d45db920480e30d340008025017e0be40448ead00e1022636c835906a61b5426385f30bae590c2b7820880e30104917801f0002009405380bf0be601c47bd891d01ca06d45d18a0500f2245a038c001004a17cc917801f014e02fc0728ba300f201c495b92a913d501c68cd924b0bd611ec5c94027a8264c2c247401f8002009426380a7017e17cc07284db004e007c9268071095a49ecb999280803f02fc053800101ca00942f984c7003e149c5ff8ba300fa5b242eb841f2d061b8c2a5817121e901e62f984c70a4e5b24b598088804f000401280a7017e009c032c0e52ef9009e0388065006a02349b5801f00f2009c888915f183a5ccc9374079800200942f9807100ca00d49b584c7003e44048aa9245183a15bc23d807924a5) (ReplayFast.packedGroup 6 0x313c4bc8777242a06dc61d4139831203b40f58299053603c423d803b097a004c75893db027223d4a07878b0f1a1b3c43985f702a2204c410887910fa113ca338835109a13ac27786170a3a28942d440ed81da05b20f5c0f1097a06240308013007611ec23094a1010e53cc0f587750ee6204c953881d089e4a4434c946709d60b742fb83c90c6105fe0f7816d0a1e05fc911816d01e212f40c48013000600ec23d94a103c6079ca0b9171258644e20bfc0f10312090c0bf41ef81e2062414d817f82fe11ec00985eb0be605b400184af06d22dcc8e9417f898e05b42878013000612bc8f7827524ea25ec8af416da1ea004c2f580f1097a06240308eb10362054c01b89652cbe07bc0f587bb0f821ee43de89a710664a9c40e820f252210cc04182dd053a2bb44529237279e0cc4b0c40f1a46e004c91584c502da03c4aba817f10a613a45b540f181e248d20bfc00300a213140c480610026542caba85170f7211cc01081f10f4e08c40cb89ca82db03c40c4800302fe13a402a816d09e243d20bfd22b098a03c40c4801302fe55d44298b6a82ff2804890416d802644442d8927281e3080c2f98003095e0284078816d038503c610180f102db149c94040f1840645c4009842d0bd617cc26385ab000612bc0508557033e079c0b6848f2a021eec17089a70f5a127ca83817f071603c43ff87fd109222f428d87371b7e360c0809310840717cc0098003095e02849158527038625ec8a441c3898e22bc2b781a1874604042eb41898026000c7b88a092f0e53740cb922b00ce1e9c91a416d802617ac0db855703ce102c3dd816d0ae905ce2bb872b086e2b1a0b6c9a7111904062b686fd049d025639785e516a613646614013a31e040404a91910026000c8c1816d1e8245f495b8111098e17cc3c5862b0712547440391790c121b9485d847b11fd05b68c181012322004c59682bf1e9e131cb4d8881254e20c434993d32b7622da080c0952322004c00185510202182485d918f02da45d4309919282db130c04e88ff27ce1ae47a04101a31e464432985510b56130c04e87130e5e17944038881106258c49d386930cea10fc1609193232a18ac23a4095aafa02548c191270aae02fc17691910202461c8c88013231e10fc17184c3013a1ae43b793ed1e9e5a9c7a5410185c6449c2ab80bf0b560524105897d0d76463a04ad57d0006464400984af2d8602542a89183230e130c04e843f02021ae48c741019ea258b47a34095812a15bc8c64095a30646441718003012a12bcb6180bf05da55f400980a1086e00ac8c684c70be650f445782750166194407f8f470b4e109c61540ff85c64adc0448c150f221e34396862b0fbe20842eb951d0a2e519c8da893f2341025600184af2d8655f48c88013014215dc07f849b0ca20584015843f231e460c05f82ed2322004c8c685f305c6587404a8cd70af6334a07fc8af23190256261809d0fe61f0c3c58881018a01847a283fb1e8d00ae47e91928027463c0018a090026182485d802b00db10fc22091a68057000cbc3809d23224634a8182b90ca64e9c440969a8027000cbc38a09000653740cb9503057200ac0098441168e46ca015d4dd032e540c15c8b472381004e00195030572027426180130aa25dba009c4c300065374a8182b90aee027405f871323325504a1582e30aae449c4f992150e56109c1768d2a80070be400180010056004c80e901b2032130c2f5872f0aa207c42e08865112622dc802401380560be400980010a1e55f40b4806d2056403481089ef1f6d01b60098b7f09d2456c30481690a1e000404a806d20461b1c7dc40959f6a3fbc805806f836227da036c4c3095607c4164882f021900ae00993d105f2000c000802b205e406c80690212afa0b8c216890480570004801801327a217cc26382f9000615dc00080bf0ca600ac7d09015200a17ac17187ef085a23243b795012a2240443c7854f1f8a1cb403287bf0bba1e5c4c8402b8ca6004c9e8850f22b62dfc30484e900561c4c331402b8002220444392a725964f3c0d8895711923ec2001c2f9032200ac00080ff1ffe01f405f8013098e17cc080806502de30349e8804b000601bc1a2852913563572001c01302de17cc080804b000202fc001806d012a0bb447d816d29fe159a0b6cc1719a6088c5e640958006004c0b78101009625ac18587b3024501b6009816f004625640364003812a000a036c2d30be6004c00080bf00d9025600982b30be6000405f82d300db0bb447d85670bd6334a001c0130be602fc263810100ca27c4011806d017e004c26385f3020201949e8824d13e2017c011816f0616012c261800105da23ec948878b1026025416983e516f21dc4274860908a6000c9808fbe812b53f42b38cd3044e2f32036c01327a2093403685f3012904863438510812b000405f82ed11f617ac694406d869e004c00080bf08420f7c1f195a929fa01b2037c013009605bc00080bf02e627c41858d5d00de05b43718327049a0bc41c3842107be02541f1806d8ace23eca42840119ad01960b78c0d009603dc036806513c6071c46f41018be6004c0b7857700021cac21b810100da048418783111c1e17ac1d34121898e17cc032856f02de303402581731aba5e94371838729a2048426b8250820310dc3bb8577000202fc53c81df1376)) (q (ReplayFast.packedGroup 6 0xb8c07194dd2f0e52f4860819724fa458ca43911482b748a40ad920c8313218c5af417583a630620adc0c3053612f401c83152762488495e847b0ee62da4a5092a72f36470c0f8823a82870d641a381751819043600180011ff903fea6982e30219030e07f80c2826b0a941b540ff828603fc09a800302b649447bd924b2a0a105c07c919b242e49548a9819d0d49056e0c4815b242d06260a180ff026a12bc001950516e629a4b6191bb1f2a49e488d819722d244ac0758ac309d24a0ca2186412a39056e001922f02b6451c09a80ff02b606242fa839f028607349b285690fd650749b184e901ce03e47c8911525020ecc11f92b681f303e40cfc4c517fd06268938e8501f246d20adc003245e22b40a1813502ee02fc176918f084a056cb0981fc82b73dbc44f90f2828703fc09a8a09245103fe09a84af01fe038ca9292172a060ae49068143084a463a0a1c8ad290903fe7b781432afa488423d8067026a014c00180bf2f1203fc943925123764adc171842d0f1a521410782b926be271488d81d1086e0bb469340ff826a17cc23d84c7095e028447095050ac65a2c147824f0ee60734328815b2db2273c07f91c282b7448c47990fe8287019c09a800302864a0c92a899b2a0a4a2411d9271237e485c3c8878d08f610943ef820f2e864d7c15c9419223d050eabe9221007611ec0a18003245d050e25e81352a0a17d48c7843703e20da43bb83b5190e5b045d28c3a826b000480680010006409c584901b095a02fc09a8f01028640ac072943c8287000481792b70f1e218c3c68821041e1e44449878b102600ec1718003204e17d43978a351f8618ac24486510286408423d837928ce113c0a5843c8287000481784c30006409c25684c508e225cc28b8fcd03ea171209ac001205e0b8c7f0813520424f44815810d27e904d60008fe1085a000c81382b305ae013481782e3098617d42568e211c46117c46494850f221e3c15c88930f7e043481584c70ac650f413c8651054a19e417e872d0a5230440f1812f032e08bc11487430e8e052c4ac8023145e09c4a29861d07b60eb46ca412f898e12b44808269051e097c30e94b8821b1e3c43187911126130c39785e903e25b9c7e140ed8a121202061c0011fe2030c263800323f217ccbc388e10ac6005c7af90e523da45fc20b91f3018b11ec4e840c380023fc48bf920123fa000c8fc91df29a61e2c3d680c31ebe038cbb3812f226e4f1487240c3a3fa48048ef94d30f1e218c3c587ad000647e405f80c316be050a061c00323f24ec48f68e9b278a004c89b80f923e502f60a5979480f31cbc2f48d8c8027011423d8332800f01440e281350179000e00980c300f203b400180c5021a1fbc0039215033e45144f98f6c821b031407680c305c6004c03c80030bd610b4a80916d021a3e6495b87910f1e1f7c3df974306020ae414d91fd00a6313c0cb81c52cbe054c88f410d81da030c17180790006540c50482b9290a49f2062c0c3021a056c076801300065e1c17184c30312232406296811ed106263298791252a06220adc0032f0e3dba086c0c3000604342f980ed05c6004c25780a1256e1e443c787df0f7e056c0cf85eb085a5d0c18082b9052e0a6c0fb922103d6149c9e39573038628bc89b41f78bbe266c0cb952f21c907ae07692b70f16269c0098003095e02840f584890ca222bc86181b103ed07ae21f80ed256e1e3c3df878d10421e2c03085f3098e0b8c00984c3013a54443f9872d0a9e175cadc851703c6519c9589114833f030c07692b70f22224c1718013098624bc31581898f2220cc3ef878b071210b4b0c880706021b6c30487ca82b7030c07692b70f221f7c0019789002615dc0ad81890bd627620c4c00300a203b41718013095e074405e82b92b55056e00180510a1e030c07692b70f1e1efc3c688210f16018408685f3098e0b8c00984c3095e027405f9221087e062460a95110fe618ac396854f2a3a175cadc851703c6519c8b185eb091e056c0e282ed273615fc90b80bd07aa34ea0c4c003095e028432888af228d043607682390025030e0c48003021a5e1c00985eb01da130c0618557033e079c00385751ef64ac487f40c3a27606240098577021a17cc09c80032f0e131c2f580ed098612bc05088af0ade070c0e58527291e07bc2ee81e301861e3c3df820303d6108411781b121d1080e493825f2db907ae0868003014212bc2f981c3002615dc09c81cb03de17ac0f583b883df17541cd41eb80060434bc380a1095e17cc0e18527291e004c2bb8139039606242f580ed098614e4196817907ee0fc406182b908321e2cb6f838903625a6c87f4189802615dc08685f30272000c2f584af014202fc02881d1189e062489d81c3282e03dc5c283bf0baa0f541e683b90a72048a0c4c01301da001c906417f82a6042a0b6c919279d0436905807980f2000c08680e300261544076872f10d23d8a03cc0ed0026130c0f88078821b004c0f880ed0986043403cc07927a504360b6800329ba065c00981f10aa203b4261810d10c2269c532920c82db000c257817f21d25ce4901816d1ec505fe00985b11ec505b600981b70d4903b6076920e82731fa44ef40f185524962076c013000612bc0c480f102da01440bf80ed08f607ac14d813903c607c44c195dd282a47fc0e2870516e6) (q (ReplayFast.packedGroup 6 0x56e00980c303a650642fa850b02ea53742d1854f0d3e1aec4ea8f52828b004c0528149017e16ac105814503a650642fa850b29ba168c34f89d51e910516009814505c602940a484c100063e1ca8180e32a2e0ae414b93f8828b000c93789431f1903fe0618149095e000c380822f101a157479d913522b2038ca9240a5802612bc2d580c3000602fc60e9529000e038c2a78f4d1f2e1c047c3402fa33e541447f402b9416030a009c1f500560114061843f02b60294260802f0ca6004c2fa80ff03d6052489381450ef65934901819711022044a82842911a507ae01780ff0e5e056c00985f50186194c0fa802b008a029425785ab039a5d9c2b480f9283a3d14a47919509d211ec0fb88ee81ff004c061802f0ca600ac21f815b014a130404e82e30e5e3f0c044888f07121fccac883fb0aba449cbb388ea802700bc07f815b0bea02940f594dd0bd200bc39781f102b616ac05f80130fd624cc0c38c63174e1414b528d8d04422fc2009c0a503d65374061802b098207d40178653087e1ebc0f884af014216ac05f820b1e6e061c009873928f61bfcbc6914c83d700bc0ad80a503ae10dc2fa8250805f00ac0ad80a50b5602fc8c881f1005e17d42f481eb2a065374bb3954103ae0d920f5c15b014a07d47be806102a6004c9be924d033203e48aa402fa32207c4017802b02b602940fa85ab018602fc0f584370eee236c11c89c129ba3d844558f8283d746440ad80a503ea075ca6e89c11ee100be8c8815b014a541421b81f50b5602fc0f88777005e480c2fa85e9035e3224aa28c3e805f056c05281f5138217d42f48b8b01c63dc2015c02f02b6029406185f5276208fc1269505086e09440159193233e5374bb382c3032e07aa128c5ab01861ddc07f92030e5e1c542f48d8d1266362a126d17701fe475a017c15b014a08fc9d88243014a00bca6e824d01fe23fa126c0a502b64ec4902402f814a056c9d881f50982030c0cb81d7039a00bc0f591930626452a0f5c149014a07d426082e303d600ac504824c83d710b40f5424da24e220c8d3423f814a02fc11f94dd1412065c12691af248a233c3d3424d82b64ec4052423f82b602940fa93b1235e49144e08f8c8463030c309843f013a50b42748665110a4f720adc15b046208ee0019208846303fc0019230845f030c212823e828b449c0d1877a818f10fc3d740a58002400c0008fd3018607d411781a7042217d40638569014a000447d80bf05da12b42d581f127ea1e4444988b7028a1c0411880e5167209bc5d396a516122c540a98ef8846300041f741458b5616dc2d78d35190a2db40a284d1117614b2063c00111f602fc17685ab0416052464280bf0b56082c0a4897d0982030c00080c70f221e4c44985c70aba16bc45b8fc0845f084426080c3000202fca7180e52a1a18ac0c88653045e052447d93ba845f030c32980bf0422538c07295890a4a543431584c500fa2ffc2fa84ad098200044b9860304d2073c47d82d505da197433b86fd112a2b3c3c98cd319b216d4063421180060004814900901fe3f720fbc43f098202740fb41fd8ea2368a0fbd315089e16b43fa41f5846208440fa81f703fa54143bb90ca83fb07dc10880c321ba440432993b121ee10fc128861303f907de11790d903ee0184061865305c61cbca88422f885a07d20fbc21103ea07dc79894dd21b2075c212910883ef084406180ff1e3a4ec4504976700da235a0fac211046207dc0fa9505086d07d69d890db049a07dc061823b22020afc11781f51e62540caa094dc8477030c309843f0ca608ec12881fd81c6432c79181f103f9094606184b529c643e448486530c261994023888108f657047919767217108ee06182bf0475093626080c3049a444487b82bf05c614d4117424da762437a0fbc00103ee3ea2118c0011f5107de11880c321d20844a82824d03ee439c78f82098ca608220fbc0c3057e07dc117424d83ae5372118d0eb018600041188fb91f5608fe161823b81865d0c36887d8846343a406182c3046208ec86c82e3098207aca42814901f2434211dc0c3058613040f881eb21e908e60e6820b094d08c626080c30006447487d82c321a607c40f5422fa1b2030c5968f1d045e4ec426080c3013a5d9c86795ef224d08be0008fa48423000c87741fd80c223d49f790f901f242e20fbc1f1098200040f58fb9098207c40f58003223a16ac05f81f51e62038ca5e820b167507d614d95830f221f7c18141eb85c654fa0e1c1af063630dc0598cdc8313000c8de415b8006462a061c003245e0c540ad8a0901f209640c480c31f3a3d4407f8f988187056c18a80f904b248cc8c7831502b603e40e180c30aba45c2061c0610186056c0c4829b062a03e4433878d041e094c0a5878f10c613040a981c32246550c28b85be83870184061815b03120a6c18a80f910ce1e3410782530f221f7c0a480bf04b2082c2fa82e304ca0c040eb8421131106260ad831501f2096450492591ef6466c8a992550d6206243c7415b862a056c0e1924b1ef6038cbc394bd218249548cd9153042243fa0e1c15b03860c540f58f9d2386038cbc394bd21824a248b88211224507ae18a82e303d63d4407194dd2f0e52f48608197237e449c44190d683d70b8c18a80c311921e443ef8f6f29ba075ca9b92168387056c18a92811f22) (ReplayFast.packedGroup 6 0x444a038c0c30ca6029404486b90dde00ec21f92b70f1a2084107878b102604443678061000e000c04e837928ce11ec31684df026614742278451109a18449c482d9284a20b2033c001000e000c90a951d24bd00be052800b0002001c00197871412540c94291b924ee0ae4171842d2909002e0868001817e00040058070800302fc9e880a50ac617bc058802f0016030c00084ad098e50f44aa807d0f6e064426186531ff63f4c7028e0100ce2324062842d2a221e447fb94850e5a1cc43ef889313c20ae415f8fa90ace54ac2eb8301125e0114159804d03c6148c317862d05ae09e40978197039e24347df836d029a24ec97e40bf800e00040058ffe8163002c0528007018600044788017205a3bfc5848b2d1fdd00be00580a5000e000405f901d20320b8c01780b101ca4f4480a88c90f221f7c1eb95aa81630004005800729be4062017c0011fb2002e05280b10016030406493b12f0e00bc05880c30016194c052814501121cb4a9581e32762032406088e1096a02840a4814122050526061800b014a051459693b1018254148e4414581625e1c9d880c11ecd032606480c1001602c405280c327625e1c7a48417061a3e12064c39f0182029400582e3018601fc95b87910fbe059c9d888fc8183029400582e30186194c26180c10586032495b878b0f220e243ef88931406199a064c00b0182031405280c3058602c4bc382e3082e05ac7a540c18162030cbc380a50016194c26185ef096a032406082bf165a56441188881039a075c953825911923dfa064c0b10186131c052800b0ca6158c2f788e1096a0284a8280c9256e0444044878d0c561cb4410951d2a56175c0f1851728ce4684882814182a60a3c216819712190326a8280b12f0e3d92060c0b12f0e3d5405880c3098e029400586530ac617bc95b80890f1a1cb420b88210bae145ca3391ca801702c406084170015030605280c90162030c0a080c111c24b840a290e72a0a4422005c0b10ac6028425a84c7049e19440a080c1014a030c93081d72a0a0aac48091f509d21c2415f800a828b050406080a5000e030c970836f035646020a0d3b12445030605888e1096a02840528003073e05049d89787018246bc7c6889f22be073414741418186029416180b10ac612d405084c7049e19440648417028246dcbcd8a3a828302c406188e10192105c05282c3073e12d4050842529be10dc14781cd016633ac23d9117113e4592064c0b12f0e3dc2058c007246a02c425a80a5000e030c2618653276217d4064921503ae5414a6e8f5d1f120afc11840c9a76202c40528007018603247c48a0923560c3493240c98162001c0628f4f01c6029406182c3018a02c40038f4f2ece449c21f82e30ca6130c04e90c129c646cc86a81a307f60f0438a888128564a9c0be80c8818b02944a780c28163029406282e30186001c0589215256e1e443ef893e818b001c91a40b1800e48d4a8280a5000e030c59691ce814b001c9058e9f01620294062823b09d2050401d847b11d105060d397871ec5029674f823b0bde158c26381a701865e1c05293b1018a019c47084b50142194c05f90f723263dcc0a980b101e214cc29882ed18262f6c3468bd881ff079c52186b081e3068412740c58476069c20b92068163131c11d81a7096a537c20b85630bde2384050966b06560aaca0e88e704be02c439181410a521dac34486df07a2041ca6d864e816b180c32740a58002403c11d800724ae4ec42fa88e10ac6131cbc3924522023df420b919d018a4932015c79901d6066411a812c80271c24b48400b8c2658e49ee40078006001c0159230800f004c05a800b000e03f42d580c3000602fc0e994190a1630742fa8175058e0ae4433820b0b46153c3c58709071202941718b2d02221ae433585f705da320c19c86af25ca20fa052c0130a1e488c05a80130a16074c2fa85a3017e16ac60e820b058e506400380a507c227548c840a58016001c06180a50026142c05a81d30bea168c38494190572014441580e701e246948f3829b0c261ddcaf840f18016001c06180a5002602d460e88670f161f1428581d30bea168c3849419057203c489c91270536184c21295f081e3002c00380c31586060c0ce83ab23020a6c3098004814b02d400980bf0b563074105941905720b1c8609505229246440529218816b0004801802b800e030c104800a800f001c00580610026030c00180012012403c2878c1d0ca640144cc8fc0800f004c28792050026001c163800b2ae21e4c0ba854f0982027421f802b01e20c82003c0130a1e12bc0058061098216ac0618003013a02fc929923f232e194c21f95830f164fbc3f9914f0a9e001a005c0ff0016004c26080c3013a12bc28780b503a650642fa850b29ba0ae47be8f730ca610fca1640b581fe004c2578051001616ac0618003017e254c9298f77253e15ac05a97390ca60ae4923914f2406570444096a081ff002c00180012012002c0098c1d0002143c07e85ab018602fc1058371200a403c2ae843f0b8e1e4c47d93528017004c287800b0002400c1088013058e030c17193d30f22224c0b840a5833a1582005c013098216ac0618003013a02fc052820b0292051421f815b01fe540ca6e80e303a24c3caa089710312449c8d1917b0ca6157438a800a81ff000c7a680ff1f2d))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc0a684c7115e058421b8a32811b011c138818300265cdc44382c12596110a023c0470306004c257808d073e02cc1268a6916e6065c075812f04220b1c0a985570e2617ac2168ae2825f194c21f812f05f2027c38984430bd610b4153885510b612fc25d81e310660bf413287570be6149cb24412f82a613c44b740eb8ca606441508111087e011404f880b01d613c422182a70c22216442b84bb0f36181a059c4af2d860932023d57d0499004e00384af0ca602849d885f50132004c0e681d3008e0624152823505c610fc0a996e902ce131c2b1825901e2038c09940478306011c21f801303a6075c0e68099095e194c05080b3059e0b840a9812f2dd24852097c5f5098e158c12c80f10356038e28b80c788f610141bc40b38132011c00981cd05860b0421281d302fa08540a681d7039a12bca1e8259086e02cc675847b02fd004e030818300260934063950504e206bc0ce817d26ca0b02063c4af2a0a17d40508271084a10dc61f828f0bd2053204cc08d0219004e0098007008f4ec41374013818e10fc0468653002608e411a92e128ee04b4440841701f2229c0ad40138bea184c21f84af0ca6011c25b8499098e13140ba809901c604cc0b382e308f61ebc964879d054a206490196730fda004a071c43f0ca610c428c947709d211ec440941d02d659341424099887e0234329830f0292044421887af09d2507415040478bea10fc12184af011a194c26d8047061e10c415f9477085a13a4440941d054259340a488e12cd60aac08896fb086e070c128404781c604bc099806308f64b24023881b05720264a0c935f05c504be25785f50142105c07c820b0d42059c13082a481c7194c15f829b28ee222c3f095da818f194c0058311057e0a6ca3b888b0fc2576c0d0408d811a0d940c1408d895e038c04680c72e7205f2063c08d018e5e1ca8182b929ba194c09781c505e20bf447b82e0825f04bc21f80c72f0e540c15c8a0904ea12fc2a882ed046a068c893809f2c5909d60b5921504ea12ecb1542ed818e282425f85510bce0bb419f8133054a027caf542ed825e10fc0638653059e074604f82a6825f023406394dd141208440e881c506e10236063978729ba065ca8182b91412194c17684bf0aa202340978231031211043d785e7067e0dba046c0c72f0e53740cb950305720d14046834c868b031c2789503057253740cb834485db05140ad84f10689031e06394dd00fe002c0e9817c818f537403f800b03ae10dc0718407096e5e1c0e6818305da194c3bb8b671826053406382c086e304bc0d382c70312110425d964486df0b1c0e581a686cb42ec304805509d201fc4789787001653740cb950305724d9c44392cb263e0532047d753011d0d8625f85510e261cbc2de8861134e0e24b4a8b6a86b31afc4934353895a16841f1848080230afcaf2400d80220034b1b434daf42056a1a4c2c500c10d1e42e95c4868b259cb4d433981460d82000c0012d190cd600096bc85cf00041734333800238fa198c0011e2d0cb60008f18864f00048544325800238ea174c00105d10c8600090a48637000484e431580024242189c00120d10c46000908c861f0004786430d800238e2183c00120890c06000904085fb000482142f9800240c2178c00120650b8e000903885c3000481d42dd8002429a167c00120990b1e000904e8583000482442b18002415a152c00120950a860008f06850b000482842758002414a138c00120f509be000907c84cb000481f425780023c4a128c0011e1d0936000906c847f0004838423b800240d211cc0011e1108d6000905c84630004830422f80024152110c0011f3d0846000903c8413000482341f7800242ba0fac001212507c6000908683d7000483541e7800242aa0d5c001212d069e00090948347000482f41a1800241920ccc001213d06460008f108313000484441838002416a0bfc00120fd05f6000903682d7000485141678002423a0adc00120cd053600090828293000478a41458002426a0a0c001215904ce000908a825f000484c412d8002418a091c001216104460008f04821b000478540ff800241da06ec00120e903260009058818b000483940c3800238aa060c0011c5902fe0008e368163000471440a59b2235ec2268d80813b1cbc25f85e92dd502260108015024500de01b817e803f0b1400f407180024212033c00b2e9201860009078805f0c5c3b8402b98c6073c21b87771b19002e005802b0002423475c96ed247e3a7ca3791972cde012402690fb2012476c0d692510ca60b2c309883680573ddc005cf6b245e001cb368001210201ac07084b3001603748e686531ffa4d5c3c287ed28ee4872005c04f22b61924049400780024202001c2b1064900060018001005e3dac00080032462029400080c300060b8c95b8b2d0f221f7c00384e722f5001e00380a5256e1e443ef82e3001612bc00080032afa46a44a0842d14d25b0c5b9819722ba44340a980fe800f029495b878d041e1e2c3cc80c3022218ac5968061001612bc0008007000601c4015951d066a46e48fb80150046031403382cf14d25b0c5b9819722ce4464075812c805701c401d843f014a4adc3c6820f0f221f7c06181110c561e2c59682e300c2002c2578001000602748f8805323620314ad5806705725b0c5b991610056) (ReplayFast.packedGroup 6 0xd240f880710e26194c03780b3094a0882088c1ab04920992086c1b5030502ce14681f0815b10fc21285e7097e57fc3dd87c10f72269c3d683050fbe20bcac081812c3e0ec433782fe80df04340e482391e8606d418780ad0f064b2c0598f6f00de3db45828f6480df3dbc0e48239043206a47a181b5061e02b43be809b022201bcadb81c705a625141a296371ee1094626480a301aa034487141a9839202cc11c81a91eda3cd42f28f6f01663db40e4821904720c3c0888713168e573c3048a271ecd07260e48f6a84333dbc0e48f6b1e4208e418780b303764a743c192cb2f423db20e4cf6f1ee2583411c8219095a132408880b31eda3d8c79088cd1ece10fc12886131eaa015c0e48f352c9a1df4a398f4284a308e4187969e84330d142fa84ad0992028c0888f43043215a44cb8cb90b42081412f81cf0e45086611c830f2dfa3cd20e4d39d03910166255805908ad05262268a9a827f15a418c976282233d0c09f823904ae0cb4329821908823d8c162833f01660524188850b02220bdc15085f504ea12b4b5c89210f0a1c243f6967304a104fe198834504720cfc13a8f6304ae0c44a3c877d0432142c798865304fa04fa198c34504720cfc13a8f6304ae3d0ca3c877d254a57440598f6d062212b426489970ca208e47a181ad067e09d47b1825728f21e0c3df877d01460864220809b016612e43e185f50d4217a4af685b9005509f67b1823904ae0cfc13a83111e8651e43c287ed28fe1c2410c8441095a13244cb865101361df425c87c301460b14059806f0bea59cc16a86a1086e1ddc67985af19d9095e11c833f1ece0c4425680b306623e647ce80a3099217d42858f2f1e861a840d6827d0e5e17a40158f3c84330c4412b8f6304723d0c19e8f911f26194c0598f8f097e0b146f58de9013613a421f8c0b0fa61e143be86110c161f7c44982190f8615643fb887b0e5e56ac33a82df0c650cf67a1833d068b02cc7b6433d867a0cb403b82391ec63e741628def1be2131418884ad19c23104270833f1ece302c3c287830fbe1efc31b85e90d4e11f479a8197132e14bc134433f8a0e0c4219ecf6f00de0c44a7180e519c218ac11c85071ece12fc7b18653067a302a0c6c39103190ce62a884bf0ca6026c21f804113b658dcb4c8787102202bc3308452862308e47a184e9061e02cc7b686c51ed50c3e2258f6e84fb02cc7bd86a71f31095e2838f66840b1a1cb6e40b380de3bd47b7844b016507be102956c81673dbc7a1806f01660c3c07294df2e66095a059cf6f1e8607bc25684ab1ece09d40598f77036a1c4c2f580af2b9e1e143c18f350fda4b2cb3c93cf091213c43348f23089a17cca7d8368816707bc2568f4301663dba0f7cf6f1e860c440f780b3ae6602ca0f7c31101463dbc2b1833903de19443c287ed0cce1c2419f8a4f04f90cfe0518f43062207bc3c287df052e576a13ec0a30be2131c2b180f11ede0ce4328831103de1e143f686670e1259ac03e85210a0e14c43c08f6728ee1994304879b12aa01bc19f864f0c064f24284863b020209f419181d9073e19f41518ccd0e8632fa19fc19709d217c403782751e42043caa680e71e6a08040e7832308323742188cf431ede026c2d58f7d1bce379432985f327923dd4b9f8f770ac6005c7b38275293a248416687850efa1e04384870f0e16480c3f696310f3659ac2908a4f2ce6199427481971e463cd4309860b05b24dd42af810f02aa524a0f7cf431ede51cc0568f35032e07bc14742ed8be259ca0f7cf431ede1ccc605953b015a3d9c05981970a2617c4088940103de0c8a170cbe3178a24f45f8843707c60b3e3a08bee859310ec1ce42c389b2368a155cd8d09b22e420efc43703be30fa153c25f258d08e60378ef4837b028c264824e827f570479a40ed8bea03b209dc39703fe105406c406f9ec6043406f806f2b2608e2037c06f02763d7c257813f2e723c7c7b08f431eb606c4a1e8f5d0e265e8430f892c827f3d6c7af8f431eae0edc38c8425054d04ee7a184af135e54940cb813b1f2a3e04212896c82773dbc257813b287a3db209dcf43095e54947b285e70aa20cfc7b8406f8472564c0598f6f00de4b3c0cb813b057e5df45a38f6c80df3d9c257813f2e723d0c30981bd1e6259c403741bd8c260afc32992d91e4104fe7b28243027e561c7b3413f895e04347a181bd0c261324bc484db0bc604fc37d8f350aa254a479642a785a21cac21b8cf0851b011c038427580821b7212dc2c52d462482128d6a104a106e656981b884b31ad4390424d8e721a84255869080c301843a8874b199d08e6198804706590876255824f06d65e7a0e9c4af2e7107361aa80730889070eade8419064506de25784c9040256f4b9d883d01b1068e06f825a81d7244410380ea833b1324051977709aa1a820c8c5512c620b220c2d53b259a56020bfc09b036a4edc3c389da82eb054c509416188f617f20adc0470281031e0a980c681a34f340688583088a06141468032825f107408140eb883a0362059c00b1f2d010e0d884f12bc6215c107879b008502660c182c1013a0532046cbe11ae20874643406199661d0c65840478026060c0238061057e026414d95e50c12184c85d826e8087010c14d815327c600da023c061008e02341388183002615dc2578653014206dc38c84250586)) (q (ReplayFast.packedGroup 6 0x17d4256816f0f9e550c36f803d0c9a05bc02589f126de285cb7b802303aa051c2b281b8807b000428584ad098e27849d582f30e4500be00080070a1617d4256807d005e131c05089e1275605bc17981210e4500be0a08001000e3074105800f0a1617d4256850f005e019c492803d0626061c0cc86a7056100f60008c1d007a0c4a017c31300023074017803d83d25e4a017c001183a082c0078001183a143c189831b045e530c0cd87830f7e00bc0ea84a9242d00be00780a701ca2c7a007c001183a142c2fa84ad04422384105800f02820c4c11781e903e224940c3400f8442011c0f8400b932a05e44bb8223044a2f1a000c00f01420004017807f001500be038803d008a088401f802f00b601a45bf84e9275102663c192cb279d01a602d804504425ccc0c480450442016c01e803f005e13c49d4405b808a088401f803d00d208c4278805a80d32dfc274805b84f608d2022c03f2f0e003a01fc0a1001d00f6007817d04420c1c178973305c500be0cb81bb29ba0882009c1ab0461003e0008007029a003c009821104120c1c25f80470ca60bc40bf82208027004c0cc818904620c6c02381ab0441004e01e84f10376004c19c977103d5004ebb88312801f0534000800f0602068400581e70026054c1108327034217a439781ad097e02fc186865311121e143c188930f7e05c433a823304560a1c1fe842d085607b4173400f801e06a40b482dd005e08840238320805f04b413281a916fe13a4ac6400f801e00bc01ec0b30441004e0f38013064d00be27484ab005e1164abe809b0882000401e803f03420bc40f583130aa20b2c1de403f8002110401e8609007e0c040f38327035a194c1658836807f0004220803d007e0d1a01ec09b018a03fc06e80c92c6e1da2017c001009e06a4003400f895600045bf81a903ce115402a8ad70c12088402d80c50ff60c9a000c1f1007a12b400080c1016217d458493b10a0e032411094ab0c12188430d831315ea194c16594350b3e04243c24001808a07c401e802f095a01f42fa8b092762141c0a1822129561824310861b15ea167c384800104765d9418340018a0e17d4256859f0e1252ac30493b104422c24037815300d200040079765242d000606e823f0ca60004b8b84a080d30b940e78098808b23c401ec183007a011418380690bea00bc17e84ad015208840238208815301bc01d82e3014e2844072877d0f02542440e820f102a09941bc92df08f612e40a584e9086a516a034c0a904ca2824110804105c60c1ca3c8785112600bc17e86a700d20be2054c30708be0b8c2fa802f05fa12b42bb82090026194c1108041058a51e449087850efa1e0c384883327221efc06182f92ce60cd2034c02f05fa12b4a8689730c56194410484bf29ad011601e802f0aee011403494e301ca03e40f8801302b60274117406980de17d401784ad03e201a411081ad280605ac1908133058a007cb7e8709050a59cc08840698bea15dc009815b06420c54031847b26be1dd43bc87ad10664f1411787eb0e1224b2022c03d005e15dc0548045044207c40098070808b041c09182c5035a4edc3c0879b0f0a1f7c3f6877d013601fc2fa8045095a15dc03481f7064a05ac00f963126ce1c242a786eb0c22182c42282d9085a0924ad5844d021e0c0c16f82a280d3041c0d693b70f061efc3c288330bea01a406182dc80d317d408381ad276e1e1441987830f7e05140918893097201a419986532ce905160618eb080d3041c0d693b70f0201a409182c50f061efc3c287df028a17a421695ed2b5608cc18181f3050205540d3c7950fae0ba20a2d3b70f061efc3c288330bea030a091c107035a4edc3c187bf0f0a20cc2fa81410186048a083c57700cd02a62bb8067005e053401785f5008a282411081ad01521e143f6877d254a041c3c187bf11265624292950d098a2ffc21f93c5058218ac25f809b0bea01f425689970ca2180c3e1867504d216e42d781cf0a6e09c2083ca09044206b4ac484c5008a12b409181f7058a4f1415889970ca22344a3b870901fe32e4299870c80cf01fc03381f4818717a4216872f04661d640a586db0a961534270852d06a2242c39f8d8c807b0c6c108802f028a15dc2fa8199002608840d6803d0aee004c1108653095a062400f81c70e121c541639673034d00be00b826f020e0bc40e4822101420c4c02281eb095a08d40bd87810f361e143f6877d14ea4f4409684c70136030c2f885630b5615dc32980c70cca51dcb079631089a1824308860b01921c2437582d90566120448082d7032e03c40878533005d07260838313008e07aa083c107044205f6bc380a0820f072403784c7095a4f442f8856302fa08240fa8123035a222421682c50f0a1fb43ef8303052e0b5c12780f1026e19442988533106e51dc185860901fe193c0268603020d05f60e4817d00e201bc2bb84ad00ce10b444487810f361e143ef87ed035a01042f885630ca6031c00f9709058a20dc38495ab0606113416f82a32a9a09c417682c0839301fc05041c7a7224c5a0d5d7330635002e00581e6814306a40f880a12efa005c193804701c9031e329825a8143131c0d481f100de17cc0d5832706260c6ca6f84ad0ac60394050841711c203c419083070a2e031a0d5c1f1008e03940d494df000d06a603880b30442) (q (ReplayFast.packedGroup 6 0x182425584c923c2403c76282cb286a2bd43c2824f0fda1944332403780020154047957d000a1824264803700b2233405990ff002e495404e813f22a502ce002808f0c120154abe80b31fce00dc02c88cd1f560f0c9018017201602742248fc08167194c04786092afa015401b8059119a001405987850fda471433240b3a86a222486e4059a01249443fd91da806f00040098e9f011e1884002804f00de182425584c90aee17ac4938121006a50443c287830fda224c3df88071d8200dc274805908ae43fc00a8175256210840f180db05b602cc92a872f097e02748a9963307fe19e2059c001002612ac22b8019011e13249b685f320de191c08080a0806f004c000808f1d820014027806f006a50443c192cb0f021e6c0da85771d3e13240628591281a49543f49153043a53ec10090ff006e039c0594121800200142f5857700aa023c304900d100e221c3df92cb08863f0409084e902da2dac0cb883b130a402a090c00100aa023c2008e0d0aee3a7c310861b000a013c03784ab00b2115c41d8fab00325604958900b141e078c2f9885f06450156000808f0c4212ac26480df25aa4b3c02a946d029a191caa0943d2eee04c2060c777012b2c5c5c4808116950016000809501be013c03780051fa502560008013009e01bc002808f09561324abe86210c9218f467080951fa23f547ed8fe11fc60a6cac9943d124e3f747ef87131392064204ac001002612aca3684c9011e191cabe804f0c92188403780550b2e0534a1e824d012a465c090917a812b004c000957d099212ac047860928da178c02a84e9259e065ca1e824d25aa013c324806f0182466c8bf91c3012a46fa060c2b90182286c8e040c18ca61c4c060414d802616544934005a31e0004009918314ea01fc28780050be6050c03e808f0c12132450887850fda1994328821c800b460cabe850f011e182453a814d12c21e143f692f914ea25843c287c921ae46fc8bf81bb0aa20a6c5d88005020a179427c414d800212ac53a957d0a1e00d4264814d21ae46ec8df917f027e141c14d91271806115c54e80af002a078c3c284fb01b5053653a957d0a1e023c3048a11001e1e143ef8e871d16460486c829b17621f1ca9892d302ae053c11b83fd034d025614d8094815302a40a68bf70ea22f9a0a6c7430e962f920a3cbf1059e24f20a0c01306b104ce050813308420502088c0012e4a27a40884145800209dca5d823d088904be0e68000825b000403a828921c504961a187248247004c00085cd025e0362066c001019a558a050c3b901421d343a387531b310286050874b0ea23752050cd950e86365a047c013000253c485d82d304ba048c05084d929ce141c28684ab08b20054287915b00de1324493808f024a190409681db183e30943a68c22825b004c000915b0956116400a806f099204b4350813316f610840fc80db03fe4aec0a0c1412d1e33e40408bd4828333d404082e082673294651874d194d04b60008015003208041d2856f0522238a092c0010026193c298853f024a076ca0086a1026604b46518ca90e86329a096c081025904ce67d8cf90e8633d2096cbd117ae1d0c5ea4125980e306c0408bc0811f000426484d9011e5e2c321864d13d224544d58ce101b6034c5bd41238002004c8ad850f0956539c283850d29e242ec26481970676048c0c78927122a58fa091c50f22b6028426c81430002004ca7385070a1e12ac85d833b0f12065c05085030a1a116400a801929e201f426489270246193c45a86e305a6085a091c0010246036c0ff812505a60fccad383f4824b004c21d818b2d621a72091c001019a0a440c640a18002539c2558459002a13248718c210a760284088c1110c9d028600084ab08b2005487194f122b60282090c29b0bfd0446b928936809f0004027806b095603845bf946d0a7a0242087ca751fa504368c98a751fb104266908d230e9a3452078c001002613242f8856301e1041e25f872f0bd2587a07fc19b038d03e68d6847b2369039693d847b24dd0376000884b1881032600980010992097c2c98723040a06f2063c7130cfd031601a834681872cac45c8b20818316444768662817f000403981fb01a902ce0098493094618040ca843b0cb902c623695c302b902a65f88bef0e8a2f8a051c00100a651d2050d78b13d1022e00080df036d01c6267800080d3337c567900080cf4cf45934065a31e016e1238fd2808f0004bb480012e9201bc01d93c90be212b42b1919123063f4c8c7918908f6031a022d769000100fe00080df2f1100f6000974900dd00be9e48000804b0474b1383788027028c000400f858a022a003c2970296182427496048003001c000871300e1000600380b3044204340098001004a02cc11080070aee00bc0a684c70be600fc032800f007a04e411a403f802602cc1108007007e0c4c11785eb0aae1a8a01fc0b30442004c0208007007a08d415285eb108100f605982210026010400382c52e66234432981ea805f02cc1108013008225d40034013800202cc110850f00260622012c1a9000d004e00380010a1e004a007c315000e15dc39587e7242e573438b8427028217cc21b8a550625001e003802f007a02840f8800f0002307428585f5095a249410582a5046a09840b3400f801e029c2fa8001024a009201ec0070002) (ReplayFast.packedGroup 6 0x65c0ea8709114609ac9db936124061abc3c2877d100a02f49c495c308da21cc367828310fe1f543fc829f084652fa085c563052e019c02a847b024e1824085949111460ae4125819703364cfc898412781be01541af93611036065c0d98787024e480ca4e832904b9042e02a806308f6042c09bc4b92f2a11a2085c6af00aa11ec2bb93892b86495a033c06300aa11ec2bb80df1f56392c2fa80672172256ca6188a326c21df427486090d5e4a94085856321fa12e4ae0818108d217e437986948217037c7d584ad00aa16842cf81d907d60fa400d90ff112e4372033c06300aa11ec085881b0f0e527403390fe8217039c25689970ca215a42fa80550136392c23d8577087e53ac1af88910d5e1df405e93892b86440205ec6af00c612e423584690f8617dc2ad86948167015423d8061095a037c006877f01663eaca61974b217102ce409877f00aa11ec030803b183a023ca6193b7293a065c0d982b9240658248a988972261023e06f8ff480c300348ca90cb00c230748934061a33a015423d806300c246642ae80df1faa026c04781e52335023e02a847b00c601848cc84b900761dd440f8085017a11a2030c0df1faa12b402a85f10ac659f440f919d299a145c078400d801a0184047810b02d6037c09b80b3233104de031805508f6500c9af900b0ee6207402a9403095a018c23d80f12d52403a085c055249e465ca01803f201102ce0238054811f0034923816b001a491c25680612492158c0de8651232a015401d80df200e22243c287810fda1e6c925829524065d7c09b892109d21c24abf82ed229901860068061248e023c06f9007232a06b4444877d254a4f148a685f5232a12b42d580e7249a06dc2f4872f0055023e006806102d6491a030c06100aa003404790092806465a04cd4a3260a0362047c05508f616ac07384ad0bea06dc8c194030bd209fc807406180aa11ec00684af01be16ac073804502465454929400d80aa023c006847b00c10036047805509e200ec8ca815303624c7c42988570f36492c085800d2499023e02a84f1011e49248ca81b1249602cc04590070132504a059c08f232a492402a803f229a401cafb935928b1023e02a8161216a3f5401f919880c3015499788172596578c8c14055800a4812027c1d50c6e140201cc0390ea21d4c636403980722cd426c8c6080731d3c59984d918bd00de1f987b307e1005e0bf85da801301842cc4005809e01bc002803702ea0a6c00482bd0022023c30486c30a1e43ca008ca811421002601b804f00de05d414d850f00aa023cabe80050c12002400b8fb32ca2054c0084017800a00dc2168039009e01bc0ba829b0956143c03e8055011e188430d86090bea141c00b89250286191c324902b1f6a0f0c57a8caf06a6485201cc009006e013c037817505360154047957d000a182407380b302a600e409f9651002102ce00285e90b56002401b804f00de05d414d84ab0a1e01540478fb30bea141c4928fb90c92246a01cc42d0536054c10a8fcd057e004605995da801300142f58037009e01bc0ba829b0072143c02a808f2afa0014304842d00223edc0a981b104661eec3de87c5041e094c004825d04a905d6287803700aa55f4002804f00de039c0ba818b085a17a40ce8fa702a608547de813f1fda154438981b115c506760c58175006e55f4002804f00de023c30480e72e66284400787830f7e59dc8fd813f2271062e0ba850f006e0154abe8005009e01bc0478609085a062c7d38fef02a6005c7f68ff30bd606c440393d70465062e01b8175000a10b4287807d011e188430d957d009e01bc30484ab2e660b1450887850fda1f7c33295ab0ca20b6c0de818b088e43820c5c175006e013c0378a110f061efc0478609001e143c03e957d000a12ac07381ad02a608a411981e30bc6036c0a18015031647fa0bac50f006e0154abe8005009e01bc7f890e5085a06748fe801723f217ac0ba419d800a00dc073957d085a143c87280551fe2013c03785e9042a05d489b813f23f10006128800081a3067400040138002004c06841f580260b2209dc13b0001070e0e1800081d703ac00041f3a88200020f8c445000106f60de800083df07bc00041ed80260a9a0d1c1a3000107ae24a80008203004c08041e98026080a09ac013026904de009813683cf004c49341cd87a600020e0c013038107260098292838f004c14741b98cf600020dbc0130d4106ae3658000835311e400041a78b0600020d0c8030001040e009810283330c8c000401d802600720cacc59000106463e68000831f004c13c418d88ba00020c5c01327bd04f609e8000831333840004187ae4a00020c1d4fb000105fe9cf800082fb3104000417995f200020b8c9bd000105b6a9a800082d7564c0004169a8da00020b3d475000105764c2800082b7203c00040d781ae000206dc0db000101d603a800080e701cc00041578026093a089c01302250386070800080d701ac0004033802600ca06cc0d90001035606a800082ab438c000414f840200020a6c2070001032e0658000819f033c00040df81be0002090c4cd0001039e264800080ef01dc00040b380721f6c3ee87c5251d00de01b9259016600dc02a808f2afa001430480c5a3c2403c92982cb036a189a059c001002600dc92c8e9f00aa023c310861b2afa)))) (q (q (ReplayFast.packedGroup 6 0x106b3d94ba8007000c15c8005095e037c07981a101760124028805b00820afca4f81d70396472486d9173239a037485a91ca8083000c06f82b901e6012402d8051095e02ec0d0800523a2488487982bb03ae463c917803f008648ca001c25d00d200141eb843f0006010403e804f1d5e013404d922f00ca023c87981612ee248a40179232811f000c047825d00d200141eb843f0082013c91b809b245e01f4757804d13d61e0440a820f0efa20bc03282b906520344914802f02fa48cc28b80bd0bce579c8a340d1808211ec58094f90251026e032809b04ba01f4034800507ae10fc0018041009e3abc02689e1005e43cca01922881370974034800507ae10fc0018041009e023c91b85f5095a039c91981b70bd21a9c3979147005630740d690f2811f0974034800507ae10fc0018041241a013e03e809b058a3a84026800d230600bc0be8189241618dc154920f01fe44ec05e90e911121df4b1b838f039e023a001d00100060192026c0e700d6038406b804d00fe0352001cff500063ff400283d7087e5eec801804f1ffe154425f80e301a22394389892d1182269c1c487f316d6052440340e39ffe179c80184bf0aa23fd4bdd843f0e2624b446089a707121fcc5b58807089a2a22027d0032f76000c7fe800507ae10fc034825d005e3fec25d817f216a3ea40c181d11f7d000e00283d700d2097415c84ad0bea06fc03281c10006400c216804f1ffe00bc07880e31ff5013e80180e70b5617a439781b71b462fc4155847b03f20df428281711ff5000e25685f5037e01f40738e0d001a403c017817d03d6013c80581b70a56000c393818a8383019425685f5037e01a412e814b02a6529c7d441bf81c205a2046c1bf011a2f2410f8be8837f052c04682270436322a0d9c37504c602420d3cbe3010232b20cec34306820baa0bfc04d01c205fc04940d781ce01ac07080d683171cbc2f48bf080ff024c43b806e80bb01fc02e409180fe0ada037c09100dd024e049806e812f025c0374185856a01ba0c0c2ad00dd05fe159806e82df05bc0374049809201ba025c04b00dd0386070806e809b0134037406b80d601ba027c04f031103262ce80c88223044406b40139596004a0baca7903bd05762f2836081db01f40764159893607a20a8c1cd03c1050e26388dc827f01dcb0d4121824216ca066c4c7019904ee0da8184826b12b409a40f7895a071a012c0f70049021604281b681e312b4078413982760702075c4c701d504de26381ee812301ac048409380d6024a093c4c70bb1040626381008217131c4aa40f5829e5142079c0df253d03a60a79126818f0dec21c40c5a306504c3c192cb0efa20bc0da800d02fa00bc28b80c52d7e482a062d2592f42495a05ed5b70a665222059c60304d1023e0cf8e9f095a17d438f406180aa467492c91e10c26031202dc1f30019009601080f5034d00360308025001a014494f82b9095e4b740cb9739240654a402d8055087e1fa439581690bc62e5c23d9247232a492c926914d0ca6268c0e84085820203aa012c0251fe9003600680251f5612bc02a90f908f601840739789220243f40919514804b0034012805b21f6021487e85e50aa243fc06390ca810b00340128061010a05ac87d4085804a003486590f900c6015423d8e4b014e00ec4ab941311464d843be87810f0613a427584ef103a083c96580852cc6052c05e4025804a016e030816a804b016c053800d0049019eb56837880c3003406f8061011e02cc012805ba48e4654a0987832596491c8ca81b52496016c22197a1229a060c924405ba49646549239203160a49242f98138804b015423d805b232e494444b91db00ce18241c7949d29221e143c084e9100a083c012831706525abc901406780aa0e3c3b1405b80aa11ec033919b01d2016c3b140e980aa466c074829700b60472074c0552336182423d889722ea018c01d871301e646642f980e9276e228c3be878109d220741078379029652dc2a283290a2e480c43a846881d3065c0ae80e881e701542a885e50b1206fc27f84e91152480a033c06300aa11ec04d803b087e504c0da877d0f021e0c13588a326c22074417820f259613ac277966306f20db40a880670972179cabc9581066e1a642fc865f0dd22d341419423048a20b43fc87350eba587c079406780aa504c3c0820f06f205440a59663052e11ec0da93610c12228c27784eb09d2018c135810b24aa225c8ee94b700ce0ca4901410b8296504c3c192cb0efa20740da80bd80c6015423d85f30a8a145c24f95c3093902ce047806101be003402a90f91c96393486590fb21fe11ec03189572826225c45193610efa1e043c184e909d6207410792cb01660de487e814b0be6151428b9679090611a2059d4130f064b2c3be809b13a655e2033c1b528261e0c965849f0efa2074031847b0796223434c84690bee1a02030c0df00c2019c803800d21f2015460e914d29861e143be87ed105e492c00690f9183a4534285924d020e5c2492482672405019e03080df001a015401d80e708f6018c0598775103e0214043814b02b2054414b8067017a17d4285810b2016158c133966b024e145cae1900e824f175c43885468217018c02a847b026d02f614b8067183a17d402a847b052e019c285809b00c612b42bb843f021606f42d0859f0ca2) (ReplayFast.packedGroup 6 0xf491996a1242a59cc34d80671702054ca0181b9244d014e005802b00a6002c0158003293a1e143f6883300660124384877d087e17d4256918f0ca65a84b2691852ce6449a024d47f231e001c49692328067002c001802b293a1e1441987df095a01f40738007007a01248e18eed251210b435385e900660c0ca9891710e120bcc14b9201132e1d6c34b865d0db659ec05a4049a322012438a87090056002c001949d0f061efc003842d011601a2019c42d0016000c015949d0f061efc35385e90065022e2fa84ad000e05dcb3980330bd24852024c00b000600aca4e87850fda12b407380070cce19444cb80688067039c00384ad036e17d40018013006610dc16a865a806717d4256803d2ce61a6c8628969298900ae0029223000a48840158005230d00ae01e800b0006194c25287150e1200d42fa84ad000a001c90f921101fe59cc89f400b800a004c7fc80132002002c019819700263f4c21f80071ffe004cbdd842d01ce001c25681b70bea000c01e85e900f212fc3978ae1086e50b468a84e90a16045c7d487ab2ce63efa005c0131fa610b4003800b00ee00cc7ff80e7000e12b40db85f50bd201e4397802b00c500ce00990028017004c01e8fd3085a00cc23d80e7000e12b40db85f50006004c0058049011610dc16a8cea8117022c6758cf507c61d0c67c408b87d655046bc80838e8635c2024c0030026311c61d8c1b0e86045c624403380263fea005cd7b19f655046254007807a131c2b185ef021600bc006803f000a12b407881bd0016293c2cf85a50a6614c40cb80030066007408080d302da104c076805f0c0618043278297000e10b404683030fb61f743bf820f2e5e3fe401d847b0116020a003c03f007a00140039186806717bc2b184ad00161694001819701e2167c2988533007a54ac050814d2a8210e41bd8132801717bc0b580490ac612b40de80f1026a01f4002803f021604dc01e8709011e024c07b8143065602cc60c86050c0214cc298864f01f6002ca9580cb029a00cc139805c8017339c9a1800a8127000c04980c9098e12b417989110682339c109803d005e0034384808f085a158c2f7813707d627846768c750e4e2f3a049c213007a00bc0068709011e10b40b58563095a06f409a807d000a00fc2f7810b026e54ac06580c907d60fa44f0871d000633cc67680fb0c0a18043a3803319de0174326801a811f158c25681bd0ca200f401f80051fa6069400391ad021a2482045c1531f6101c6002922080db01441bf83e116321d0458d4069a46a4644353914880cf432485b810721e101960c0818506b5018e48581f92f82036a029c4ad014e17d48c68007037d01460c88438808f064406340438e2617942a8843f097e5e74397865315c2502a003c051224e010c0178fdb1fc63f84003804680a3013c03840438be6013c0e185f30085013e2f9804f1fa5001e2ab918308f64b0c7e88063013e00ec21f8653097658c4272962d0ee620447d28fd7010e0de4227800708a1011e0238fdc809f010c024c1990ade053c07384d7003a1064ae4816c808700bc8c18a75008e05ec3c287ed0b56001402294912696010c35780fd0bfa13b460181db1cfa39ec8de91bb003e311c305870b10d617b2022c47b01f201148d84043a30629d4a48934b0d5e011c0bd8781041e1df440e85ab008646f48d880672b85010e8c18a75292213a49a5912702f61e04107877d103a4a943c287ed1662155c02191b5008b5a6c8db4043a306018c1bc8b01029603bc14e854502be145c05887a08027037c024805b095e039c0978013002a01440298155030e06744f487270086021421c816b22e60a6c04a8b530e8a1d245a88b4f05e60962021c0df0092004c028801502aa039c0c389e9025e06743938439012a10b402d401381be010c25781670172004c027804503a6075c0e5803f21de48c4916809d2285011602180df0026059c25780b9009e012406f81f3000a0114912921d08f60ed2027c04901be016c0b9804901be016c1ef83eb158d004e07380df002603640f1816700860014022804f0346074c0e5912722e643248c3964f2315013e0278045000a037c0f9806d0092016c0218065013e46148c591910aae12ecb16406581be12bc027804501ce004c06c8049008603a48939529230a00148c3847b231a4324383918a809f037c0f991888027037c0b5801302ce065c06f804903e612bc002804f224e022ca94918b231a43248c3918908f613da027c00501be07cc0368043000646448c484bb2316027c1fc401381be12bc05c816702d20d74009807505d61074b1a804f0a8204c2027c04901be059c0ce801300ea58d4257816901720d74175841d00b6013c0d18091085a0252027c0c10c9a04c2009c16701be039c06a803f0025012606f80e700d6035c024818713d2024a021c045231e037c02781d321e6068c8e880052442483425780e7245e00fc0d892330aa2179c021851500d601240df860900de1504088404fa41a463c0328197242e001491080df009e07148609147245e00fc91980ad246d013e90b918f00d201948798045009e0772034ceaf1d5a037c257804901720134168406581be12bc05d80a305a1013e06f84af2a52039c05f805b084a04e40d78153009e1c9c1be83770e560592027c0df00062c4c5889541162d)) (q (ReplayFast.packedGroup 6 0x5c0a78395065e4b14233854c802f08342ea854a802b49e423d926c8013000426b800109b200c4073800903f2104406d80150046005c323945318ce52ea00bc031001200040fc8413082205c4070800d01be0014323864100060b4c00b802b1a2a328c67a8cd31a1e0a6c00c86730e264802015c00101be0b4c00180e1001a00143a181191952006414d87131a61005e00080df05a6000c070800d000a348c6898ca719ae33e468e8d19053619cc00c804924025ccc8c04009800e00c400080df01c20014323864103120034001802b001210b47e980f914221e143f68045230d002601880010c8e1904015800301c2062400280e70032005c0db8009010202a429f8063005a17ac2c08036805b362c0168d8c802f000c1a0834f0002037c070807d0da6053401985eb034e33b429c82d3002e049c39e86df06cd0066003801908f64892015c00101c20624006834106a2039c01581b70832107c019842d011a35e46b88d751ae6356429c853f0e4e17ac2fb86a906121bb46b78d6d01fa1a52019c00101be0384002804f230d00c600080e101ce00c40108025001200cc006802b02fa020429c80a88067001c00080e10062039c0108025001200140158081015214e429f817d00c6191c01982fb085a00dc3a28751287e11346e240378002038406f8fd3000a461c3da80f880670004018802501ce008407080090056020405486470a7e018c29c829b053200cc6c28d8f089a1abc320808b1b2500ce01280e70042000401880e1001200ac04080a90a7e018c00280331b1a160400c8647014900ce003802501ce0084000803101c200240158081015214fc03186ab0a720e1406f807d0da61d0c6c184dd005a066400b80cd03ea05d41aa8d291ab60e7c393840901fa191c6c3844d09fa349441c402d8e8602a429f80630a7205f4015802d006611343238d868067001c00080df01c20014019872f01ca284c80e4033800e4064509926a805b1d0c01580050c8e361c22691af0e5e46aa015c02b1af2020c6bd402b805636843a58dac80571d140fe402589b20002010c1030202244200cc007243900060018000801718d42f040018026002c000802b013a193407382d30c8e0ca402b81448017039c005809900161b54000802b00fa039c2f9809d003255040c8812507b24e04044854b0baa035200cc001001602740c185f30032039c4ff8037004217542a5811b0a8500860c6839901b10066073808500d1002e00380010056039c005869f0c5217cc207842f09a600940a0812b00ae0b4a005c001006600ac03e80e70b7604c40c88437024a0ea40239381005a17fa000c00b01ce02640008019005600fc00980e70262550409283a9008e0f1c1ec80210b9500b6040806d16390086003878900fa039c0f88021007a15cc2b8804105a500060058019005600fc07386d3005a1b8c026805100a6012c2a0853b07ca00040c3806b00b6193404a842d219201943a28b9f2de22c6a000c00701ce004c0ed80bf07ca01f4002835b00ea04b404b80950002016c216805d04da43240328745176a2e7c5cb844d230d01965be8b1d020a2e82028c0e700160262026c00b01ce026400380e700261e2405f802d0da6006403e80530a8201340358097030e0192026c00701ce00ac01f80130f1202fc0cb86e3005a1b4c00c807d009a04b40d9817906b60fc420a80d8809b016c073802d0032014c2a08013012a10b47e98007136e4322016c37f00a1002e00380190056004c07385f30016056c3c4809b165e01441bf86228033001c015803f00260f841f580190be6056c3c48b29165e1d2c3a98b37128e2cca00cc03f00560f541f583e10026013400380e700d212440378019000a1ea426986290c9a00b409e83850e4d00b60618545007a00b43208188803301f4073806b01ae03540c3807f003200f40c9860d2a66193404b404d805600fc009806f00fa023c02682d2811f001c07382f30282096439d80070d160f9c00980e703e60b4c088812f0a5a52ec0478548807f001c39580e701260274257803f0245027616a802a813717cc3124093800e10dc009833b03c2012a047c13d07021c9a045c4631161021637a80ea80df001c342868f0e4101a6aa9859b01b1018e03180691b6a1d146d940698e961d446dd40639b0235fc3a18d7c80a7014c5c88b8f0e862e2a029c053177a1d445d740538e8a1d2c5d6404b966e2ca43a28b348093001c7e885eb045900f60038197022900ce0b7804b00dd00ae0158b65007a2d5c3a5874916ba2d843268541006500f60738051008e00f2015c02b01ce014c0248b5680a7001c2698b5d0ea61d445b0894716c501264278051007b0df4019cb1316922d6404080968057039c042400b82a2001e003803d0026000c0058e9f00aa460c006843f01ce12b42fa819f02fa062429281b70a2e18dc01982a90056402c80784bf0bd21cbc9a28d151f8231dc16a403380164832015c00b055200f400681890c8212b400380e7036e01dc8c185f500aa00ec00184a5059a1c2490180a12ce6018a005c0e7000e12b40db85f5000600f4005802b293a1e143ef88330066014c216953100921cbc2f480790eb2345421b83d9073e019e33e8d4e8093002c015803300a610b4001949d0f0a1fb441980490e121e0c3df877d105e1f7c2fa84ad000e) (q (ReplayFast.packedGroup 6 0x39c004801d09ae0bca00ec0070012096439c80070002038406f8fd312c21e143f680050016005c00d801109b2190c30c81890089005e00380090d7a005639086f70df2000426b81bc8023001c008800900de1a2c005800107ba0f84073807d002a005c26b81ec802f512c00d8c7901b50056003807d01ce00241f083dd002201bc345800b0a0a0dec00d802d03d9003e61e901680170004070800109ae001c0008017000a0024bac80e703ce1ad432786c102820094008868b004e037c03e800b0e12007c00e8015006a00c4087800f007201dc31c8023005206a401081c90bca194449091be8073001c004868b113900c60038017004e002c00a8009004a007400f80e703ce1ad40a0868b113a001c01a8001000a0024bac80e703ce1ad432786c102820094008868b01be01f438480770c72008c157829b005205c40d481e3039200643289651124247e2014c17d00ee153429581210e4e1054169824102260fb2011c0e7006100560038009004a007400f80e703ce1ad40a0868b0002005406f807d1fa600ec44e85430a5601ec14d807706b60abc2088028803b001c00080df00aa460c030801d0bd6031480680432015007e0038001000a0024bac80e703ce1ad43278141004a004406f83430c7605f428b854d0dc2052c1be801f00aa460c030801d0bd6031433880232019007e00080df000a0024384801f1fa6043c00789610f0a1e043c187ed102a4b2c01c960f21ae46fc0dd89068073470c8d791812b32436200fc0070012039c0f386b502820014bac842d055e0a6c01c803b003e5ecc8fd401f885a00243848079003e47f201dc0070002037c0028fe91fe23fb47f780431fe500e6003800101be00143cb96ab0d6602943978fee8017001c0028009002e00540059759005e00441a1863b0dc6193a00ac06f0011004600387030011002e00384c70012000400586b509ae079a005c0070022001400497590d1601f426380170002193c26c84d7031e079c0a08689005e005431d9129001500de33e8cee80631414014c75f01b5009e00380090dea009c3448720804f0024177834f126605b403b863b002e001c00280092eb2251c327402382ba402a00ec0070052015200bc01707060e0400e400f800e46ec8d4917b237a184c007402182e2078c0be8517003229d4055877d105e00848e196bf237d008653a80ab0efa20bc3c287ed00121c24b4d895d035604fa00ec0070012000407384d909ae05042a640178002135c003801100121a2c011809106ae0d3c144834b01ce0654000828b05e605040ab82590312136400ac5430ba22272008c0070012124c0ac4009802200241bd84210a0a008c63c8171001a0a5c00980030606039c00287db0fba036c3bf8389041e017c00b8015129a021c01d901a802f001c0068a112f764bac80b80270076021a00ac01501f2504c00e4011802200040708017001a00c421680210bd6275a008c0110002038400b800d006210b406f8005003a00da008c00101c2005c00680310042002414b801128261e0410780392cc648a201cc00101c2005c006803100120a5c0088070806300148c3800101c2037c7e98017001a29d40048297023a4622010c0070002038400b800d01be0014004829700623f4c53a91b1023a46a200bc02d01ce002403b8039002e06dc0b68020807319140c4403180020384006842d006200de000800909b235c46bc874d0c9a35da018c00101c2003406f800500120a5c013801500230b140084027800e009a016c4d7000100560038014804f270c80b400b869e0652004c00101c2002c0048025002e1b5400084d7004e040401681bd0746148c102807d13cd00b600380090016005c012800109ae009c080975b005e003406f80e70ade174c2e780db0a96150c039802106821c9c08f811b005a10641f88a78805b0024000898d007231143a68c42804f000426b80e7036d005e00084d90141002e0138023001600bc006400b8002005c01184d90012002c00084d701ce104c010402b800e462a013c0170046009c00681f902e100a68ed92510c260162013d6290002005c011800909b2002e005802700560204014802d17ee1d345fa402d8e861d1c5f9402980460a6c14e8437073e242c1be802925761d7c393840d01fa00c43a18747193a35046a98d6905ea0c74378802d1a3d00c6011829b086e0e7c0188d570cfa3752018c02305360a7421b839f0e9a350c6aa8d6b193e0bd4356831f0dda0424016c7e32a821d9c1c685c8804f008c14d829d0002136421b839f121618fc3258081028e0df401492bb0ebe10342fd82f5005a009c0338dca805b372433e8d4c804f10dc1cf87410dce352c6888d630d5a0c7caa087e318be1d9c1c6402381c2000200bc0011596035c00084d9002d007680d847b204100660da8026802f14141be83730012005c00c80810046104400080cf003a00ae01587430e9a36aa015cda90e8e36b2011c50506e60df400c80811b4214141b9837d003202046cf850506e60df400c808100021d0416184110002033c00ec0b7003a000200cc001159600645f78bd917ba2fb40b1874117a2288c5f84019882200040678acb00322fcc3a38bf7016e007626b801c803300043a1874d17b62fd45ef8a2302c62f4a00bc0090016001c20880b70a0a0df44858437000a) (ReplayFast.packedGroup 4 0x700121cac00380110016090c1cf800900060f9c1f5800d04b2005400b8005000249442168c370cfa310a000c005002e000c15c800101c2003c01a80af0f064b2c3df801500120f541f583e700220e7c38485eb0276127cae58591002610b400c965f186e30e4201955f06c5004e8a980f524a9001600b800305720004070800f006a02bc3c192cb002a002438480052cf212244904005800e005c00180150012003439086bd0d7e00141f58011241230f490e400f800e005c00a8009001a1c8435e86bf000600141f580130022006c0079008803717ac7fa8001085a25fa00bc0070016004c00b8009001a1c8435f801b2b6e2aea00dc015003606c400980171f51006e00380131ffa005e00380150012003439086bf001606d40cd81ad21de56dc8a1401580060ae400080e100263f4c4b08783259600cc004870900560054483918c802b001c00580131fa6002400687210d7e2cc40dd95b7219100360738009005a0bca001c0070012000c36080148007000426b80070002002407382f304b213640a080030016005c00d868b0c86062444e4003800e0074001800101c2039c00580110012090c1cf802d05e60964017800d085a00dc66e401d800600148c380330002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35568 : (runProg 6 (evenMask 217) (s35568,get4 s35568 0) p35568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h64 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R (R Z6968 u21 21) u85 85) u118 118),(R u1 Z3 1)⟩,⟨Z765,Z4380,(R (R Z7564 u118 118) u119 119),Z765⟩,⟨(R u27 Z1564 27),Z5066,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),(R (R Z6049 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z161,Z3810,(R (R Z7101 u21 21) u85 85),Z161⟩,⟨(R u27 Z941 27),Z4550,(R (R Z7794 u118 118) u119 119),(R u27 Z941 27)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5221,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2926 57),(R Z6329 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z471,(R Z4040 u8 8),(R (R Z7236 u88 88) u119 119),Z471⟩,⟨(R (R Z1226 u8 8) u56 56),Z4706,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),Z5478,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3144 121),(R Z6728 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z642,Z4202,(R (R Z7409 u80 80) u119 119),Z642⟩,⟨(R u91 Z1428 91),(R Z4842 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z5724,Z2341,Z2341⟩,⟨Z3375,Z6833,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7006 u118 118),(R u65 Z25 65)⟩,⟨Z789,Z4420,(R (R (R Z7594 u21 21) u85 85) u118 118),Z789⟩,⟨Z1606,Z5096,Z1606,Z1606⟩,⟨(R u116 Z2581 116),(R Z6090 u118 118),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3841,Z7139,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1012 u52 52),Z4590,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1899 101),Z5318,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z6404 u21 21) u85 85) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,Z4078,(R Z7285 u119 119),Z504⟩,⟨Z1330,(R Z4752 u8 8),Z1330,Z1330⟩,⟨(R Z2195 u44 44),Z5507,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z6751 u21 21) u85 85),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z676,Z4252,(R Z7435 u80 80),Z676⟩,⟨Z1501,(R Z4875 u8 8),Z1501,Z1501⟩,⟨Z2377,(R Z5772 u100 100),Z2377,Z2377⟩,⟨Z3432,Z6891,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,Z7047,(R u1 Z42 1)⟩,⟨(R Z878 u85 85),Z4464,(R Z7647 u88 88),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5142,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6172,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3888,Z7183,(R Z321 u8 8)⟩,⟨Z1109,Z4628,Z1109,Z1109⟩,⟨(R u37 Z1973 37),Z5401,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),(R (R Z6484 u88 88) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4128,(R (R Z7323 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z4778 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z5584,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u64 Z3265 64),(R Z6779 u80 80),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z694,Z4292,(R (R Z7481 u80 80) u119 119),Z694⟩,⟨Z1524,Z4906,Z1524,Z1524⟩,⟨Z2406,Z5840,Z2406,Z2406⟩,⟨Z3473,(R Z6920 u88 88),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R Z7072 u80 80),(R u1 Z89 1)⟩,⟨Z918,(R Z4514 u100 100),(R Z7703 u119 119),Z918⟩,⟨Z1771,Z5176,Z1771,Z1771⟩,⟨Z2771,(R Z6245 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u104 Z386 104),(R Z3998 u8 8),Z7209,(R u104 Z386 104)⟩,⟨Z1156,Z4669,Z1156,Z1156⟩,⟨(R u121 Z2093 121),Z5443,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u108 Z3094 108),(R Z6666 u119 119),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4158,Z7364,(R Z589 u44 44)⟩,⟨(R u27 Z1396 27),(R Z4810 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2299,Z5678,Z2299,Z2299⟩,⟨Z3321,(R Z6804 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R Z723 u80 80),(R Z4332 u100 100),(R (R Z7510 u88 88) u119 119),(R Z723 u80 80)⟩,⟨Z1541,(R Z5002 u100 100),Z1541,Z1541⟩,⟨Z2434,(R Z5971 u80 80),Z2434,Z2434⟩,⟨Z3551,(R (R Z6943 u80 80) u118 118),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R Z6976 u88 88),(R u1 Z10 1)⟩,⟨(R Z771 u80 80),Z4390,(R (R (R Z7572 u21 21) u85 85) u88 88),(R Z771 u80 80)⟩,⟨(R u27 Z1571 27),Z5074,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R Z6053 u88 88),Z2541,Z2541⟩⟩,⟨⟨Z172,Z3816,(R Z7108 u88 88),Z172⟩,⟨(R u91 Z967 91),(R Z4561 u100 100),(R (R Z7846 u118 118) u119 119),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z5261,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2932 121),(R (R Z6342 u80 80) u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z480,(R Z4048 u8 8),(R Z7246 u119 119),Z480⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4726,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2155 108),Z5485,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3158,(R Z6733 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z650,Z4218,(R (R (R Z7414 u21 21) u80 80) u85 85),Z650⟩,⟨(R Z1468 u21 21),(R (R Z4849 u8 8) u100 100),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2350 u38 38),Z5735,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3382,Z6843,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7025 u119 119),(R u65 Z29 65)⟩,⟨(R Z798 u8 8),Z4428,(R (R (R Z7602 u21 21) u85 85) u118 118),(R Z798 u8 8)⟩,⟨(R u64 Z1622 64),Z5103,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2592 u118 118),(R Z6110 u80 80),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3860,(R Z7160 u118 118),(R (R Z269 u8 8) u38 38)⟩,⟨Z1018,Z4600,Z1018,Z1018⟩,⟨(R u101 Z1904 101),Z5326,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2951 57),(R (R Z6426 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,Z4094,(R Z7296 u80 80),Z509⟩,⟨Z1350,(R Z4757 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2203 108),Z5535,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3209 u118 118),Z6755,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z680,Z4260,(R Z7447 u80 80),Z680⟩,⟨Z1505,(R Z4883 u8 8),Z1505,Z1505⟩,⟨Z2381,(R Z5786 u100 100),Z2381,Z2381⟩,⟨Z3437,(R (R Z6904 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7055 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z894,Z4472,(R Z7655 u88 88),Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5155 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z6182 u21 21) u85 85),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z326,(R Z3974 u8 8),(R (R (R Z7189 u21 21) u80 80) u85 85),Z326⟩,⟨Z1113,Z4644,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5407,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2998,(R Z6526 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z560,Z4134,(R (R (R Z7330 u21 21) u85 85) u119 119),Z560⟩,⟨(R u91 Z1383 91),(R Z4784 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z5616 u100 100),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u64 Z3271 64),(R Z6783 u80 80),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z704,Z4305,(R (R Z7491 u21 21) u85 85),Z704⟩,⟨Z1529,(R Z4927 u100 100),Z1529,Z1529⟩,⟨Z2414,Z5850,Z2414,Z2414⟩,⟨Z3495,Z6926,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3757,(R (R Z7079 u80 80) u118 118),(R u1 Z103 1)⟩,⟨Z924,Z4522,(R Z7739 u119 119),Z924⟩,⟨Z1787,Z5182,Z1787,Z1787⟩,⟨(R Z2778 u38 38),Z6269,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4006 u8 8),(R (R (R Z7215 u21 21) u85 85) u88 88),(R u1 Z408 1)⟩,⟨(R Z1174 u21 21),Z4674,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2117,Z5453,Z2117,Z2117⟩,⟨(R u57 Z3110 57),(R Z6683 u119 119),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4170,(R Z7385 u118 118),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),(R (R Z4816 u8 8) u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z5705,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3333,(R (R Z6809 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z728,Z4342,Z7522,Z728⟩,⟨Z1545,(R Z5014 u100 100),Z1545,Z1545⟩,⟨(R u64 Z2445 64),Z5993,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3568,Z6949,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z6982,(R u1 Z16 1)⟩,⟨(R Z775 u80 80),Z4398,(R (R Z7578 u21 21) u85 85),(R Z775 u80 80)⟩,⟨(R u91 Z1585 91),Z5082,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2558,Z6062,Z2558,Z2558⟩⟩,⟨⟨(R Z189 u100 100),Z3823,(R (R Z7115 u88 88) u118 118),(R Z189 u100 100)⟩,⟨(R u91 Z980 91),(R Z4572 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z5295,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2939 121),(R Z6354 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z4058,(R Z7255 u119 119),Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4733 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2159 108),Z5491,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u64 Z3170 64),Z6738,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z668,Z4226,(R (R (R (R Z7421 u21 21) u80 80) u85 85) u119 119),Z668⟩,⟨Z1476,(R Z4858 u8 8),Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z5742,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3388,(R Z6853 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,Z7037,(R u65 Z33 65)⟩,⟨(R Z802 u8 8),Z4436,(R (R (R Z7621 u21 21) u85 85) u119 119),(R Z802 u8 8)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5112,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2616 u52 52),(R (R Z6118 u21 21) u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z284,Z3864,(R (R Z7170 u118 118) u119 119),Z284⟩,⟨(R u116 Z1030 116),Z4612,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1936 101),Z5371,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2955 57),(R (R (R Z6441 u21 21) u85 85) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4112,(R Z7308 u88 88),(R u27 Z518 27)⟩,⟨Z1356,(R Z4762 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2252 108),Z5552,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u64 Z3220 64),(R Z6762 u119 119),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z684,Z4272,(R Z7455 u80 80),Z684⟩,⟨Z1509,(R Z4889 u8 8),Z1509,Z1509⟩,⟨Z2388,Z5796,Z2388,Z2388⟩,⟨Z3449,Z6908,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7059,(R u65 Z66 65)⟩,⟨Z903,Z4488,(R (R Z7675 u88 88) u118 118),Z903⟩,⟨(R Z1735 u38 38),Z5162,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z6196,Z2700,Z2700⟩⟩,⟨⟨Z343,(R Z3982 u8 8),(R Z7193 u80 80),Z343⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),Z4652,(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5420,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6549,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z570,Z4142,(R Z7338 u88 88),Z570⟩,⟨(R u91 Z1388 91),(R Z4797 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z5641,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u64 Z3280 64),(R (R Z6790 u80 80) u118 118),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z714,Z4312,(R (R (R Z7498 u21 21) u85 85) u118 118),Z714⟩,⟨Z1533,Z4959,Z1533,Z1533⟩,⟨Z2421,Z5861,Z2421,Z2421⟩,⟨Z3512,(R Z6932 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,Z7084,(R u65 Z118 65)⟩,⟨Z930,Z4530,(R Z7760 u118 118),Z930⟩,⟨(R Z1812 u100 100),Z5192,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2823,(R (R (R Z6298 u21 21) u80 80) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z424 1),(R Z4014 u8 8),(R (R Z7222 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R (R Z1199 u88 88) u119 119),Z4686,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2135,Z5462,Z2135,Z2135⟩,⟨(R u57 Z3118 57),Z6715,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4182,(R (R Z7395 u118 118) u119 119),(R u108 Z607 108)⟩,⟨(R u27 Z1404 27),(R Z4821 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R Z5710 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3341,(R (R (R Z6816 u21 21) u85 85) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z733,Z4358,Z7533,Z733⟩,⟨Z1549,Z5041,Z1549,Z1549⟩,⟨(R u104 Z2463 104),(R Z6024 u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3574,(R Z6956 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z6996,(R u65 Z21 65)⟩,⟨Z781,Z4412,(R (R (R Z7586 u21 21) u85 85) u119 119),Z781⟩,⟨(R u91 Z1592 91),Z5090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2565 u52 52),Z6080,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3833,Z7128,(R Z193 u100 100)⟩,⟨Z995,(R Z4584 u100 100),Z995,Z995⟩,⟨(R u101 Z1895 101),Z5301,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2943 121),Z6383,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z497,Z4066,Z7278,Z497⟩,⟨Z1323,(R Z4748 u8 8),Z1323,Z1323⟩,⟨Z2188,Z5497,Z2188,Z2188⟩,⟨Z3178,(R Z6746 u119 119),Z3178,Z3178⟩⟩,⟨⟨Z672,Z4244,(R (R Z7429 u80 80) u88 88),Z672⟩,⟨Z1496,(R (R Z4867 u8 8) u100 100),Z1496,Z1496⟩,⟨Z2371,Z5752,Z2371,Z2371⟩,⟨Z3413,(R Z6875 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z7041 u88 88),(R u1 Z38 1)⟩,⟨(R u1 Z840 1),Z4448,(R Z7633 u88 88),(R u1 Z840 1)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5127,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2630 116),Z6147,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z296,Z3879,(R Z7176 u88 88),Z296⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z5383,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2975 121),(R Z6472 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4120,(R Z7318 u119 119),(R u91 Z541 91)⟩,⟨(R u27 Z1365 27),(R Z4770 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2259 108),Z5569,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6769,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z688,Z4282,(R Z7474 u80 80),Z688⟩,⟨Z1513,(R Z4901 u8 8),Z1513,Z1513⟩,⟨Z2398,Z5814,Z2398,Z2398⟩,⟨Z3469,(R Z6915 u119 119),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R Z7068 u80 80),(R u65 Z70 65)⟩,⟨Z909,Z4506,(R (R (R Z7685 u88 88) u118 118) u119 119),Z909⟩,⟨(R Z1761 u100 100),Z5170,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2712 37),Z6216,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z350,(R Z3990 u8 8),(R (R Z7200 u80 80) u119 119),Z350⟩,⟨(R (R Z1147 u88 88) u118 118),Z4664,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z5430,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6579,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z582,(R Z4150 u100 100),Z7347,Z582⟩,⟨(R u91 Z1392 91),(R (R Z4803 u8 8) u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2287 37),(R Z5653 u100 100),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z6797,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4320,(R Z7503 u88 88),(R Z718 u80 80)⟩,⟨Z1537,Z4972,Z1537,Z1537⟩,⟨Z2430,Z5961,Z2430,Z2430⟩,⟨Z3545,(R Z6936 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R (R (R Z7095 u21 21) u85 85) u88 88),(R u65 Z129 65)⟩,⟨Z934,Z4542,(R Z7784 u118 118),Z934⟩,⟨Z1817,Z5214,Z1817,Z1817⟩,⟨(R Z2830 u56 56),(R Z6314 u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4024 u8 8),(R Z7229 u88 88),(R u65 Z450 65)⟩,⟨Z1206,Z4698,Z1206,Z1206⟩,⟨(R Z2139 u44 44),(R Z5471 u100 100),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z3137 121),Z6721,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,Z4190,(R Z7402 u80 80),Z621⟩,⟨(R u91 Z1424 91),(R Z4832 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,(R Z5715 u100 100),Z2330,Z2330⟩,⟨Z3357,(R Z6824 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z749,Z4366,(R Z7554 u118 118),Z749⟩,⟨Z1553,Z5057,Z1553,Z1553⟩,⟨(R u57 Z2493 57),Z6040,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3579,(R (R Z6961 u21 21) u85 85),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R (R (R Z6969 u21 21) u85 85) u119 119),(R u1 Z5 1)⟩,⟨Z766,(R Z4382 u100 100),(R (R (R Z7567 u21 21) u85 85) u88 88),Z766⟩,⟨(R u27 Z1565 27),Z5067,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),(R (R Z6050 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z162 u8 8),Z3811,(R (R Z7102 u21 21) u85 85),(R Z162 u8 8)⟩,⟨(R u27 Z945 27),Z4552,(R Z7834 u118 118),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z5226,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),(R Z6331 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z472,(R Z4042 u8 8),Z7238,Z472⟩,⟨(R (R Z1227 u8 8) u56 56),Z4708,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),Z5479,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3149 121),(R Z6729 u119 119),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z644,Z4204,(R (R (R (R Z7411 u21 21) u80 80) u85 85) u88 88),Z644⟩,⟨(R u91 Z1429 91),(R Z4843 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z5725,Z2342,Z2342⟩,⟨Z3376,(R Z6837 u119 119),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7007 u119 119),(R u65 Z26 65)⟩,⟨Z790,Z4422,(R (R (R Z7595 u21 21) u85 85) u119 119),Z790⟩,⟨Z1609,Z5099,Z1609,Z1609⟩,⟨(R u116 Z2582 116),(R Z6092 u118 118),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3854,Z7140,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1013 u52 52),Z4592,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z5320,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2948 57),(R (R Z6413 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4080,(R (R Z7290 u118 118) u119 119),Z506⟩,⟨Z1331,(R Z4753 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2197 108),Z5508,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z6752 u88 88),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z677,Z4254,(R Z7438 u80 80),Z677⟩,⟨Z1502,(R Z4876 u8 8),Z1502,Z1502⟩,⟨Z2378,(R Z5773 u100 100),Z2378,Z2378⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7048,(R u1 Z43 1)⟩,⟨Z883,Z4466,(R (R Z7649 u88 88) u118 118),Z883⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5145,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6176 u80 80),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3891,(R Z7185 u118 118),(R Z322 u8 8)⟩,⟨Z1110,Z4638,Z1110,Z1110⟩,⟨(R u37 Z1974 37),Z5402,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2980 121),(R (R Z6486 u88 88) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4130,(R (R Z7326 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z4781 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5585,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u64 Z3267 64),(R (R (R Z6780 u21 21) u80 80) u85 85),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z695,Z4296,(R (R (R Z7486 u80 80) u118 118) u119 119),Z695⟩,⟨Z1526,Z4910,Z1526,Z1526⟩,⟨Z2407,Z5841,Z2407,Z2407⟩,⟨Z3483,Z6921,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3754,(R Z7073 u80 80),(R u1 Z92 1)⟩,⟨Z920,(R Z4516 u100 100),Z7735,Z920⟩,⟨Z1773,Z5177,Z1773,Z1773⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6247 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4000 u8 8),Z7210,(R u104 Z392 104)⟩,⟨Z1158,Z4670,Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z5445,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6667 u119 119),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,(R Z7367 u118 118),(R Z590 u44 44)⟩,⟨(R u27 Z1397 27),(R Z4811 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z5690,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3322,(R (R (R Z6806 u21 21) u85 85) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z724,Z4334,Z7512,Z724⟩,⟨Z1542,Z5005,Z1542,Z1542⟩,⟨Z2435,(R (R Z5978 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3563,(R (R Z6944 u80 80) u119 119),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R Z6977 u88 88),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4392,(R (R (R Z7573 u21 21) u85 85) u88 88),(R Z772 u80 80)⟩,⟨(R u27 Z1572 27),Z5079,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,(R Z6055 u88 88),Z2547,Z2547⟩⟩,⟨⟨Z175,Z3817,(R Z7109 u88 88),Z175⟩,⟨(R u91 Z971 91),(R Z4562 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5270 u100 100),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z6343 u80 80) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z481,Z4050,Z7248,Z481⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4728,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2156 108),Z5487,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u64 Z3160 64),(R (R Z6735 u21 21) u85 85),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z660,Z4220,(R (R (R Z7417 u21 21) u80 80) u85 85),Z660⟩,⟨(R Z1469 u21 21),(R Z4852 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2351 u38 38),Z5736,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3384,(R Z6845 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,(R Z7028 u118 118),(R u65 Z30 65)⟩,⟨(R Z799 u8 8),(R Z4430 u100 100),(R (R (R Z7603 u21 21) u85 85) u119 119),(R Z799 u8 8)⟩,⟨(R u64 Z1625 64),Z5104,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2594,(R Z6111 u80 80),Z2594,Z2594⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3861,(R Z7161 u119 119),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1019 116),Z4602,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5333,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u57 Z2952 57),(R (R Z6430 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z510,Z4096,(R Z7297 u80 80),Z510⟩,⟨Z1351,(R (R Z4758 u8 8) u100 100),Z1351,Z1351⟩,⟨(R u108 Z2205 108),Z5540,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3210 u118 118) u128 128),Z6758,(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z681,Z4262,(R Z7448 u80 80),Z681⟩,⟨Z1506,(R Z4886 u8 8),Z1506,Z1506⟩,⟨Z2382,(R Z5787 u100 100),Z2382,Z2382⟩,⟨Z3441,(R Z6905 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R Z7056 u88 88),(R u65 Z63 65)⟩,⟨Z896,(R Z4476 u100 100),(R (R Z7657 u88 88) u118 118),Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5156 u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2688 116),(R Z6185 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z331,(R Z3976 u8 8),(R (R Z7190 u80 80) u88 88),Z331⟩,⟨Z1114,Z4646,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z5415,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6533,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z565,Z4136,(R Z7333 u88 88),Z565⟩,⟨(R u91 Z1384 91),(R Z4788 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5635,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u64 Z3274 64),(R Z6784 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z705,Z4306,(R (R Z7492 u21 21) u85 85),Z705⟩,⟨Z1530,Z4930,Z1530,Z1530⟩,⟨Z2415,Z5851,Z2415,Z2415⟩,⟨Z3508,Z6927,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7080 u80 80) u119 119),(R u65 Z115 65)⟩,⟨Z927,Z4524,Z7754,Z927⟩,⟨Z1788,Z5185,Z1788,Z1788⟩,⟨(R (R Z2779 u38 38) u56 56),Z6271,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4008 u8 8),(R (R Z7216 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z4676,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨Z2122,(R Z5454 u100 100),Z2122,Z2122⟩,⟨(R u57 Z3111 57),(R (R Z6702 u118 118) u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4172,(R Z7386 u119 119),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),(R Z4818 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z5706,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3335,(R (R Z6812 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z729,Z4344,Z7525,Z729⟩,⟨Z1546,(R Z5020 u100 100),Z1546,Z1546⟩,⟨(R u64 Z2451 64),Z5995,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3569,Z6950,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z6986,(R u1 Z18 1)⟩,⟨Z776,Z4402,(R (R Z7582 u21 21) u85 85),Z776⟩,⟨(R u91 Z1586 91),Z5086,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2560,Z6064,Z2560,Z2560⟩⟩,⟨⟨(R Z190 u100 100),Z3824,(R (R Z7116 u88 88) u119 119),(R Z190 u100 100)⟩,⟨(R u91 Z982 91),(R Z4578 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),Z5296,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2940 121),Z6362,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z486,Z4060,Z7259,Z486⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4736 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2161,Z5492,Z2161,Z2161⟩,⟨(R u64 Z3172 64),Z6742,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z669,Z4228,(R (R Z7424 u80 80) u88 88),Z669⟩,⟨Z1483,(R (R Z4861 u8 8) u100 100),Z1483,Z1483⟩,⟨Z2365,Z5745,Z2365,Z2365⟩,⟨Z3390,(R Z6854 u119 119),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R Z7038 u80 80),(R u65 Z34 65)⟩,⟨(R Z803 u8 8),Z4438,(R (R (R Z7624 u21 21) u85 85) u118 118),(R Z803 u8 8)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5113,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2618 u52 52),Z6126,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z287,Z3866,(R Z7173 u80 80),Z287⟩,⟨(R u116 Z1031 116),Z4614,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1938 101),Z5372,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z6442 u21 21) u85 85) u119 119),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4114,Z7310,(R u27 Z522 27)⟩,⟨Z1357,(R Z4765 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2253 108),Z5557,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u64 Z3221 64),(R Z6764 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z685,(R Z4276 u100 100),(R Z7456 u80 80),Z685⟩,⟨Z1510,(R Z4891 u8 8),Z1510,Z1510⟩,⟨Z2389,Z5800,Z2389,Z2389⟩,⟨Z3456,Z6911,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,Z7063,(R u65 Z67 65)⟩,⟨Z905,Z4492,(R (R Z7676 u88 88) u119 119),Z905⟩,⟨(R Z1737 u38 38),Z5163,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),Z6197,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z347,(R Z3984 u8 8),(R Z7196 u80 80),Z347⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),Z4654,(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5424,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6551,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z576,Z4144,(R (R Z7340 u88 88) u118 118),Z576⟩,⟨(R u91 Z1389 91),(R Z4798 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),Z5650,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u64 Z3283 64),(R (R Z6791 u80 80) u119 119),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z715,Z4314,(R (R (R Z7499 u21 21) u85 85) u119 119),Z715⟩,⟨Z1534,Z4963,Z1534,Z1534⟩,⟨Z2424,Z5862,Z2424,Z2424⟩,⟨Z3514,(R (R (R Z6933 u21 21) u80 80) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,Z7089,(R u65 Z125 65)⟩,⟨Z931,Z4532,(R Z7761 u119 119),Z931⟩,⟨(R Z1813 u100 100),Z5208,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2824,(R Z6306 u80 80),Z2824,Z2824⟩⟩,⟨⟨Z429,(R Z4016 u8 8),(R (R (R Z7224 u21 21) u85 85) u118 118),Z429⟩,⟨(R (R Z1200 u85 85) u119 119),Z4688,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨(R u57 Z3123 57),(R Z6716 u80 80),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4184,(R (R (R Z7398 u21 21) u80 80) u85 85),(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),(R Z4825 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R Z5711 u100 100),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3351,(R Z6819 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z734,Z4360,(R Z7536 u118 118),Z734⟩,⟨Z1550,Z5054,Z1550,Z1550⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6030,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3575,(R Z6957 u119 119),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z6998 u118 118),(R u65 Z22 65)⟩,⟨Z783,Z4414,(R (R Z7588 u21 21) u85 85),Z783⟩,⟨(R u91 Z1596 91),(R Z5092 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2570 116),Z6081,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3835,Z7132,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1001,(R Z4585 u100 100),Z1001,Z1001⟩,⟨(R u101 Z1896 101),Z5302,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2944 121),(R Z6392 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z498,Z4068,(R Z7280 u118 118),Z498⟩,⟨Z1324,(R Z4749 u8 8),Z1324,Z1324⟩,⟨(R Z2191 u44 44),Z5498,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3183,Z6748,Z3183,Z3183⟩⟩,⟨⟨Z673,Z4246,(R (R (R Z7431 u80 80) u88 88) u118 118),Z673⟩,⟨(R Z1498 u85 85),(R Z4869 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,(R Z5760 u100 100),Z2374,Z2374⟩,⟨Z3415,(R Z6876 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7042,(R u1 Z39 1)⟩,⟨(R Z852 u21 21),Z4458,(R (R Z7640 u88 88) u118 118),(R Z852 u21 21)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5138 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2646 u119 119),Z6151,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z297,Z3881,Z7177,Z297⟩,⟨Z1106,Z4622,Z1106,Z1106⟩,⟨(R u37 Z1970 37),Z5388,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2976 121),(R Z6473 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4122,(R (R (R Z7320 u21 21) u85 85) u88 88),(R u91 Z544 91)⟩,⟨(R u27 Z1374 27),(R Z4773 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2261 108),Z5570,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6773,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z689,Z4284,(R (R Z7476 u80 80) u118 118),Z689⟩,⟨Z1516,(R Z4902 u8 8),Z1516,Z1516⟩,⟨Z2401,Z5816,Z2401,Z2401⟩,⟨Z3470,(R Z6917 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,(R (R (R Z7069 u21 21) u80 80) u85 85),(R u65 Z71 65)⟩,⟨Z910,Z4508,Z7688,Z910⟩,⟨(R Z1762 u100 100),Z5171,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 Z2714 37),(R Z6226 u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z352,(R Z3992 u8 8),(R (R Z7202 u21 21) u85 85),Z352⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R u104 (R Z2059 u100 100) 104),Z5431,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨Z3052,Z6582,Z3052,Z3052⟩⟩,⟨⟨Z586,(R Z4152 u100 100),Z7348,Z586⟩,⟨(R u91 Z1393 91),(R Z4804 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z5656,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6800,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4324,(R Z7506 u88 88),(R Z719 u80 80)⟩,⟨Z1538,Z4976,Z1538,Z1538⟩,⟨Z2431,Z5963,Z2431,Z2431⟩,⟨Z3546,(R Z6937 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R (R Z7096 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z935,Z4544,(R Z7785 u119 119),Z935⟩,⟨Z1822,Z5215,Z1822,Z1822⟩,⟨(R Z2831 u56 56),(R Z6325 u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z455,(R Z4028 u8 8),(R Z7232 u88 88),Z455⟩,⟨Z1212,Z4700,Z1212,Z1212⟩,⟨(R Z2140 u44 44),(R Z5472 u100 100),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3138 121),Z6722,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z630,Z4192,(R Z7405 u80 80),Z630⟩,⟨(R u91 Z1425 91),(R Z4836 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2332,(R Z5716 u100 100),Z2332,Z2332⟩,⟨Z3359,(R (R Z6826 u88 88) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z761,Z4368,(R Z7555 u119 119),Z761⟩,⟨(R u27 Z1554 27),Z5059,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),(R Z6044 u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3589,(R (R Z6962 u21 21) u85 85),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R Z6972 u88 88),(R u1 Z6 1)⟩,⟨Z768,(R Z4384 u100 100),(R (R (R Z7568 u21 21) u85 85) u88 88),Z768⟩,⟨(R u27 Z1566 27),Z5072,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R (R Z6051 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z163 u8 8),Z3813,(R (R (R Z7104 u21 21) u85 85) u118 118),(R Z163 u8 8)⟩,⟨(R u27 Z951 27),(R Z4556 u100 100),(R Z7835 u119 119),(R u27 Z951 27)⟩,⟨(R u37 Z1880 37),Z5228,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),(R (R Z6340 u80 80) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z475,(R Z4044 u8 8),Z7239,Z475⟩,⟨Z1254,Z4722,Z1254,Z1254⟩,⟨(R u108 Z2147 108),Z5480,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3150 121),Z6731,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z645,Z4210,(R (R (R Z7412 u21 21) u80 80) u85 85),Z645⟩,⟨(R u91 Z1430 91),(R Z4846 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z5730,Z2345,Z2345⟩,⟨Z3378,Z6839,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3652,Z7022,(R u65 Z27 65)⟩,⟨Z793,Z4424,(R (R Z7599 u21 21) u85 85),Z793⟩,⟨Z1620,Z5100,Z1620,Z1620⟩,⟨(R u116 Z2583 116),(R Z6094 u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3858,(R Z7142 u118 118),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1014 u52 52),Z4594,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1902 101),Z5324,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2949 57),(R (R Z6414 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,(R Z4084 u100 100),(R Z7293 u80 80),Z507⟩,⟨Z1344,(R Z4754 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2198 108),Z5529,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3207 u128 128),Z6753,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z678,Z4256,(R (R Z7442 u80 80) u119 119),Z678⟩,⟨Z1503,(R Z4877 u8 8),Z1503,Z1503⟩,⟨Z2379,(R Z5778 u100 100),Z2379,Z2379⟩,⟨Z3434,(R Z6902 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7050 u118 118),(R u1 Z44 1)⟩,⟨Z887,Z4468,(R (R Z7650 u88 88) u119 119),Z887⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5146,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2682 116),Z6177,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3892,(R Z7186 u119 119),(R Z323 u8 8)⟩,⟨Z1111,Z4640,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5405,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2981 121),(R (R Z6488 u88 88) u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4131,(R (R Z7327 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z4782 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5591,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u64 Z3268 64),(R (R Z6781 u80 80) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z702,Z4302,(R (R (R Z7489 u21 21) u85 85) u88 88),Z702⟩,⟨Z1527,Z4914,Z1527,Z1527⟩,⟨Z2408,Z5842,Z2408,Z2408⟩,⟨Z3489,Z6922,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3755,(R Z7076 u80 80),(R u1 Z99 1)⟩,⟨Z921,Z4518,Z7736,Z921⟩,⟨Z1775,Z5180,Z1775,Z1775⟩,⟨(R (R Z2776 u38 38) u56 56),Z6256,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4002 u8 8),(R Z7212 u118 118),(R (R Z400 u80 80) u88 88)⟩,⟨Z1167,Z4671,Z1167,Z1167⟩,⟨(R u121 Z2106 121),Z5451,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3105,(R Z6679 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u44 44),Z4162,(R Z7368 u119 119),(R Z591 u44 44)⟩,⟨(R u27 Z1398 27),(R Z4812 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z5691,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3327,(R (R Z6807 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z725,Z4336,(R Z7519 u118 118),Z725⟩,⟨Z1543,Z5010,Z1543,Z1543⟩,⟨(R u64 Z2438 64),(R Z5981 u88 88),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3564,(R (R Z6946 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R Z6979 u88 88) u118 118),(R u1 Z12 1)⟩,⟨(R Z773 u80 80),Z4394,(R (R (R (R Z7575 u21 21) u85 85) u88 88) u118 118),(R Z773 u80 80)⟩,⟨(R u91 Z1580 91),Z5080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2548,(R Z6056 u88 88),Z2548,Z2548⟩⟩,⟨⟨Z178,Z3818,(R Z7112 u88 88),Z178⟩,⟨(R u91 Z973 91),(R Z4564 u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),(R Z5276 u100 100),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2934 121),(R (R Z6344 u80 80) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,Z4052,Z7251,Z482⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4730,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),Z5488,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u64 Z3161 64),(R Z6736 u88 88),(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩,⟨⟨Z665,Z4222,(R (R (R Z7418 u21 21) u80 80) u85 85),Z665⟩,⟨Z1470,(R Z4856 u8 8),Z1470,Z1470⟩,⟨(R Z2353 u38 38),Z5737,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3385,(R Z6846 u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7029 u119 119),(R u65 Z31 65)⟩,⟨Z800,(R Z4432 u100 100),(R (R Z7618 u21 21) u85 85),Z800⟩,⟨(R u64 Z1626 64),Z5108,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2606,(R Z6112 u80 80),Z2606,Z2606⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3862,(R Z7164 u118 118),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z4604,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5366,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2953 57),(R (R (R Z6438 u21 21) u85 85) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,Z4100,(R Z7301 u80 80),Z511⟩,⟨Z1352,(R Z4759 u8 8),Z1352,Z1352⟩,⟨Z2222,(R Z5549 u100 100),Z2222,Z2222⟩,⟨Z3211,Z6759,Z3211,Z3211⟩⟩,⟨⟨Z682,Z4264,(R (R Z7450 u80 80) u118 118),Z682⟩,⟨Z1507,(R Z4887 u8 8),Z1507,Z1507⟩,⟨Z2383,(R Z5788 u100 100),Z2383,Z2383⟩,⟨Z3443,Z6906,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7057,(R u65 Z64 65)⟩,⟨Z898,Z4480,(R (R Z7658 u88 88) u119 119),Z898⟩,⟨Z1726,Z5158,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6187 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z334,(R Z3978 u8 8),(R Z7191 u80 80),Z334⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u101 Z1997 101),Z5416,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6534,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z566,Z4138,(R Z7334 u88 88),Z566⟩,⟨(R u91 Z1385 91),(R Z4793 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5636,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u64 Z3276 64),(R Z6787 u80 80),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z706,Z4308,(R (R Z7495 u21 21) u85 85),Z706⟩,⟨Z1531,Z4952,Z1531,Z1531⟩,⟨Z2418,Z5852,Z2418,Z2418⟩,⟨Z3509,(R Z6929 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7082 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z928,Z4526,(R Z7756 u118 118),Z928⟩,⟨Z1789,Z5190,Z1789,Z1789⟩,⟨Z2819,(R Z6286 u119 119),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4010 u8 8) u100 100),(R (R Z7217 u21 21) u85 85),(R u1 Z415 1)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z4682,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2126,Z5457,Z2126,Z2126⟩,⟨(R u57 Z3112 57),(R (R Z6704 u118 118) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z605,Z4178,(R Z7389 u118 118),Z605⟩,⟨(R u27 Z1402 27),(R Z4819 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),(R Z5708 u100 100),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3337,(R (R Z6813 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z731,Z4346,(R Z7528 u118 118),Z731⟩,⟨Z1547,Z5039,Z1547,Z1547⟩,⟨(R (R Z2457 u40 40) u44 44),Z6011,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3570,Z6953,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z6992,(R u65 Z19 65)⟩,⟨Z778,Z4404,(R (R Z7583 u21 21) u85 85),Z778⟩,⟨(R u91 Z1590 91),Z5087,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2561,Z6066,Z2561,Z2561⟩⟩,⟨⟨(R Z191 u100 100),Z3825,Z7118,(R Z191 u100 100)⟩,⟨Z985,(R Z4580 u100 100),Z985,Z985⟩,⟨(R u101 Z1893 101),Z5297,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2941 121),Z6364,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z488,Z4062,(R Z7262 u118 118),Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4737 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2168,Z5493,Z2168,Z2168⟩,⟨(R u64 Z3173 64),Z6743,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z670,Z4232,(R (R Z7425 u80 80) u88 88),Z670⟩,⟨(R Z1494 u85 85),(R (R Z4865 u8 8) u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2367,Z5750,Z2367,Z2367⟩,⟨Z3408,(R Z6871 u118 118),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7039,(R u1 Z36 1)⟩,⟨Z830,Z4442,(R (R (R Z7625 u21 21) u85 85) u119 119),Z830⟩,⟨(R (R Z1655 u80 80) u128 128),Z5114,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2619 u52 52),Z6130,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z294,Z3868,Z7174,Z294⟩,⟨(R u116 Z1035 116),Z4616,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1940 101),(R Z5376 u100 100),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2973 121),(R Z6454 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4116,Z7314,(R u27 Z531 27)⟩,⟨Z1358,(R Z4766 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2255 108),Z5559,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3231,(R (R Z6766 u21 21) u85 85),Z3231,Z3231⟩⟩,⟨⟨Z686,Z4278,(R (R Z7458 u80 80) u118 118),Z686⟩,⟨Z1511,(R Z4892 u8 8),Z1511,Z1511⟩,⟨Z2392,Z5801,Z2392,Z2392⟩,⟨Z3460,Z6912,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R Z7065 u118 118),(R u65 Z68 65)⟩,⟨Z906,Z4502,(R (R Z7679 u88 88) u118 118),Z906⟩,⟨(R Z1759 u100 100),Z5164,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 Z2706 37),Z6199,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z348,(R Z3986 u8 8),(R Z7197 u80 80),Z348⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),Z4656,(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,⟨(R u104 Z2052 104),Z5428,(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6562 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z577,Z4146,(R (R Z7341 u88 88) u119 119),Z577⟩,⟨(R u91 Z1390 91),(R Z4799 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z5651,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R (R Z6793 u21 21) u85 85),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z716,Z4316,(R Z7501 u88 88),Z716⟩,⟨Z1535,Z4964,Z1535,Z1535⟩,⟨Z2427,Z5872,Z2427,Z2427⟩,⟨Z3515,(R (R Z6934 u80 80) u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R Z7092 u118 118),(R u65 Z126 65)⟩,⟨Z932,Z4534,(R (R Z7766 u118 118) u119 119),Z932⟩,⟨(R Z1814 u100 100),Z5211,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2827 u56 56),(R Z6309 u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4018 u8 8),(R (R (R Z7225 u21 21) u85 85) u119 119),(R u65 Z434 65)⟩,⟨Z1202,Z4690,Z1202,Z1202⟩,⟨Z2137,(R Z5466 u100 100),Z2137,Z2137⟩,⟨(R u121 Z3132 121),(R (R Z6718 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4186,(R (R Z7399 u80 80) u88 88),(R Z612 u80 80)⟩,⟨(R u91 Z1422 91),(R Z4826 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,(R Z5712 u100 100),Z2325,Z2325⟩,⟨Z3352,(R Z6820 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z739,Z4362,(R Z7537 u119 119),Z739⟩,⟨Z1551,Z5055,Z1551,Z1551⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6036,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3577,(R (R (R Z6959 u21 21) u85 85) u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z6999 u119 119),(R u65 Z23 65)⟩,⟨Z784,Z4416,(R (R Z7591 u21 21) u85 85),Z784⟩,⟨(R u91 Z1597 91),Z5093,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2571 116),Z6082,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3839,(R Z7134 u118 118),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1006,(R Z4586 u100 100),Z1006,Z1006⟩,⟨(R u101 Z1897 101),Z5310,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2945 121),(R Z6394 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z499,Z4070,(R Z7281 u119 119),Z499⟩,⟨Z1328,(R Z4750 u8 8),Z1328,Z1328⟩,⟨(R Z2193 u44 44),Z5501,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3194,(R Z6749 u80 80),Z3194,Z3194⟩⟩,⟨⟨Z674,Z4248,(R (R (R Z7432 u80 80) u88 88) u119 119),Z674⟩,⟨(R Z1499 u85 85),(R Z4870 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2375,(R Z5767 u100 100),Z2375,Z2375⟩,⟨Z3417,(R (R Z6881 u118 118) u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7043,(R u1 Z40 1)⟩,⟨(R u65 Z859 65),Z4460,(R Z7643 u88 88),(R u65 Z859 65)⟩,⟨Z1659,Z5139,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z6158 u118 118),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨Z298,Z3882,Z7178,Z298⟩,⟨Z1107,Z4624,Z1107,Z1107⟩,⟨(R u37 Z1971 37),Z5397,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),(R Z6475 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4124,(R (R Z7321 u21 21) u85 85),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z4776 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z5571,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3260 u128 128),(R Z6776 u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z690,Z4286,(R (R Z7477 u80 80) u119 119),Z690⟩,⟨Z1518,(R Z4903 u8 8),Z1518,Z1518⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨Z3471,Z6918,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3749,(R (R Z7070 u80 80) u88 88),Z87⟩,⟨Z911,Z4510,Z7691,Z911⟩,⟨Z1763,Z5172,Z1763,Z1763⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),(R Z6236 u80 80),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z380,(R Z3994 u8 8),(R Z7203 u88 88),Z380⟩,⟨Z1154,Z4667,Z1154,Z1154⟩,⟨(R u57 Z2067 57),Z5432,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6590 u118 118),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z587 u44 44),Z4154,Z7356,(R Z587 u44 44)⟩,⟨Z1394,(R Z4806 u8 8),Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z5662,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u80 80),Z4326,(R Z7507 u88 88),(R Z720 u80 80)⟩,⟨Z1539,Z4984,Z1539,Z1539⟩,⟨Z2432,(R Z5969 u80 80),Z2432,Z2432⟩,⟨Z3547,(R Z6940 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3791,(R (R Z7097 u21 21) u85 85),Z139⟩,⟨Z936,Z4546,(R Z7788 u118 118),Z936⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5219,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2916 57),(R Z6327 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z459,(R Z4032 u8 8),(R Z7233 u88 88),Z459⟩,⟨(R (R Z1224 u8 8) u56 56),Z4702,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),Z5473,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3142 121),Z6725,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z634,Z4199,(R Z7406 u80 80),Z634⟩,⟨(R u91 Z1426 91),(R Z4837 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2335,Z5718,Z2335,Z2335⟩,⟨Z3372,(R (R Z6827 u88 88) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z763,Z4372,(R Z7558 u118 118),Z763⟩,⟨(R u27 Z1558 27),Z5062,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2511,Z6046,Z2511,Z2511⟩,⟨Z3591,(R (R Z6965 u21 21) u85 85),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3604,(R Z6973 u88 88),(R u1 Z9 1)⟩,⟨Z770,Z4386,(R (R (R Z7569 u21 21) u85 85) u88 88),Z770⟩,⟨(R u27 Z1570 27),Z5073,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,(R (R Z6052 u21 21) u85 85),Z2537,Z2537⟩⟩,⟨⟨(R Z164 u8 8),Z3814,(R (R (R Z7105 u21 21) u85 85) u119 119),(R Z164 u8 8)⟩,⟨(R u27 Z954 27),(R Z4560 u100 100),(R (R Z7840 u118 118) u119 119),(R u27 Z954 27)⟩,⟨(R u37 Z1881 37),(R Z5258 u100 100),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2931 121),(R (R Z6341 u80 80) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z478,(R Z4046 u8 8),Z7242,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4724,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2154 108),Z5481,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3155,Z6732,Z3155,Z3155⟩⟩,⟨⟨Z648,Z4212,(R (R (R Z7413 u21 21) u80 80) u85 85),Z648⟩,⟨Z1446,(R Z4847 u8 8),Z1446,Z1446⟩,⟨Z2348,Z5732,Z2348,Z2348⟩,⟨Z3380,Z6842,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R Z7024 u118 118),(R u65 Z28 65)⟩,⟨Z796,Z4426,(R (R Z7600 u21 21) u85 85),Z796⟩,⟨(R u64 Z1621 64),Z5101,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2587,(R Z6095 u119 119),Z2587,Z2587⟩⟩,⟨⟨Z247,Z3859,(R Z7143 u119 119),Z247⟩,⟨(R Z1015 u52 52),Z4596,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1903 101),Z5325,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2950 57),(R (R Z6415 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,Z4088,(R (R (R Z7294 u21 21) u80 80) u85 85),Z508⟩,⟨Z1345,(R Z4756 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2201 108),(R Z5532 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6754,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z679,Z4258,(R Z7444 u80 80),Z679⟩,⟨Z1504,(R Z4882 u8 8),Z1504,Z1504⟩,⟨Z2380,(R Z5782 u100 100),Z2380,Z2380⟩,⟨Z3436,Z6903,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R Z7051 u119 119),(R u1 Z45 1)⟩,⟨Z892,Z4470,(R Z7654 u88 88),Z892⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5150 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6179,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R Z324 u8 8),Z3930,(R Z7188 u80 80),(R Z324 u8 8)⟩,⟨Z1112,Z4642,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5406,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2982 121),Z6495,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4132,(R (R (R Z7329 u21 21) u85 85) u118 118),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R Z4783 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z5601,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u64 Z3270 64),(R Z6782 u80 80),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z703,Z4304,(R (R Z7490 u21 21) u85 85),Z703⟩,⟨Z1528,Z4926,Z1528,Z1528⟩,⟨Z2412,Z5845,Z2412,Z2412⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7077 u80 80),(R u1 Z101 1)⟩,⟨Z922,Z4520,(R Z7738 u118 118),Z922⟩,⟨Z1786,Z5181,Z1786,Z1786⟩,⟨(R (R Z2777 u38 38) u56 56),Z6258,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z406,(R Z4004 u8 8),(R Z7213 u119 119),Z406⟩,⟨(R Z1169 u21 21),Z4672,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2112,Z5452,Z2112,Z2112⟩,⟨(R u57 Z3106 57),(R Z6682 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z593,Z4164,Z7383,Z593⟩,⟨(R u27 Z1399 27),(R Z4815 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z5696,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3331,(R (R Z6808 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z726,Z4338,(R Z7520 u119 119),Z726⟩,⟨Z1544,Z5011,Z1544,Z1544⟩,⟨Z2439,(R Z5983 u88 88),Z2439,Z2439⟩,⟨Z3566,(R Z6947 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R (R Z6980 u88 88) u119 119),(R u1 Z15 1)⟩,⟨(R Z774 u80 80),Z4396,(R (R (R (R Z7576 u21 21) u85 85) u88 88) u119 119),(R Z774 u80 80)⟩,⟨(R u91 Z1584 91),Z5081,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,Z6058,Z2551,Z2551⟩⟩,⟨⟨Z184,Z3820,(R Z7113 u88 88),Z184⟩,⟨(R u91 Z977 91),(R Z4568 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5283,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2935 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z484,Z4054,Z7252,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),Z5489,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u64 Z3169 64),Z6737,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z666,Z4224,(R (R (R (R Z7420 u21 21) u80 80) u85 85) u118 118),Z666⟩,⟨(R Z1472 u21 21),(R Z4857 u8 8),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2354 u38 38),Z5741,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3386,Z6851,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R (R Z7034 u118 118) u119 119),(R u65 Z32 65)⟩,⟨(R Z801 u8 8),Z4434,(R (R (R Z7620 u21 21) u85 85) u118 118),(R Z801 u8 8)⟩,⟨Z1627,Z5109,Z1627,Z1627⟩,⟨Z2613,Z6114,Z2613,Z2613⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R Z7165 u119 119),(R Z272 u38 38)⟩,⟨Z1029,Z4610,Z1029,Z1029⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5370,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2954 57),(R (R (R Z6440 u21 21) u85 85) u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,Z4110,(R Z7302 u80 80),Z512⟩,⟨Z1355,(R Z4761 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2250 108),(R Z5550 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u64 Z3219 64),(R Z6761 u118 118),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z683,Z4270,(R (R Z7451 u80 80) u119 119),Z683⟩,⟨Z1508,(R Z4888 u8 8),Z1508,Z1508⟩,⟨Z2385,Z5794,Z2385,Z2385⟩,⟨Z3446,Z6907,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7058,(R u65 Z65 65)⟩,⟨Z901,Z4486,(R Z7673 u88 88),Z901⟩,⟨(R Z1734 u38 38),Z5159,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6194,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z335,(R Z3980 u8 8),(R Z7192 u80 80),Z335⟩,⟨Z1138,Z4650,Z1138,Z1138⟩,⟨(R u101 Z1999 101),Z5417,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6535,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z567,Z4140,(R Z7337 u88 88),Z567⟩,⟨(R u91 Z1387 91),(R Z4796 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z5637,Z2276,Z2276⟩,⟨(R u64 Z3277 64),(R Z6788 u80 80),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z707,Z4310,(R (R Z7496 u21 21) u85 85),Z707⟩,⟨Z1532,Z4955,Z1532,Z1532⟩,⟨Z2420,Z5860,Z2420,Z2420⟩,⟨Z3510,(R Z6930 u119 119),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7083 u88 88),(R u65 Z117 65)⟩,⟨Z929,Z4528,(R Z7757 u119 119),Z929⟩,⟨Z1791,Z5191,Z1791,Z1791⟩,⟨Z2821,(R Z6294 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4012 u8 8) u100 100),(R (R Z7221 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z4684,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2134,Z5461,Z2134,Z2134⟩,⟨(R u57 Z3117 57),Z6714,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4180,(R Z7390 u119 119),(R u108 Z606 108)⟩,⟨(R u27 Z1403 27),(R Z4820 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R Z5709 u100 100),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3339,(R (R (R Z6815 u21 21) u85 85) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z732,Z4348,(R Z7529 u119 119),Z732⟩,⟨Z1548,Z5040,Z1548,Z1548⟩,⟨(R u108 Z2462 108),(R Z6022 u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3572,Z6954,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z6995,(R u65 Z20 65)⟩,⟨Z780,Z4410,(R (R (R Z7585 u21 21) u85 85) u118 118),Z780⟩,⟨(R u91 Z1591 91),Z5088,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2563 u52 52),Z6078,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3830,Z7119,(R Z192 u100 100)⟩,⟨Z989,(R Z4582 u100 100),Z989,Z989⟩,⟨(R u101 Z1894 101),Z5300,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2942 121),Z6366,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z496,Z4064,(R Z7263 u119 119),Z496⟩,⟨Z1307,(R Z4740 u8 8),Z1307,Z1307⟩,⟨Z2170,Z5496,Z2170,Z2170⟩,⟨(R u64 Z3174 64),(R Z6745 u118 118),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z671,Z4242,(R (R Z7428 u80 80) u88 88),Z671⟩,⟨(R Z1495 u85 85),(R (R Z4866 u8 8) u100 100),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2368,Z5751,Z2368,Z2368⟩,⟨Z3412,(R Z6872 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7040 u21 21) u85 85),(R u1 Z37 1)⟩,⟨(R u1 Z833 1),Z4444,(R (R (R (R Z7630 u21 21) u85 85) u118 118) u119 119),(R u1 Z833 1)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5116,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2623 116),Z6145,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z295,Z3875,(R (R Z7175 u21 21) u85 85),Z295⟩,⟨(R Z1036 u88 88),Z4618,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1958,(R Z5381 u100 100),Z1958,Z1958⟩,⟨(R u121 Z2974 121),(R Z6471 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z534,Z4118,(R Z7317 u118 118),Z534⟩,⟨(R u27 Z1364 27),(R Z4767 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),Z5566,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3237,(R Z6767 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z687,Z4280,(R (R Z7459 u80 80) u119 119),Z687⟩,⟨Z1512,(R Z4893 u8 8),Z1512,Z1512⟩,⟨Z2394,Z5805,Z2394,Z2394⟩,⟨Z3465,(R Z6914 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R Z7066 u119 119),(R u65 Z69 65)⟩,⟨Z908,Z4504,(R (R Z7680 u88 88) u119 119),Z908⟩,⟨(R Z1760 u100 100),Z5165,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2708 37),Z6212,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z349,(R Z3988 u8 8),(R (R Z7199 u80 80) u118 118),Z349⟩,⟨(R (R Z1146 u85 85) u118 118),Z4662,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u120 (R u104 Z2053 104) 120),Z5429,(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6577,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z579,Z4148,Z7343,Z579⟩,⟨(R u91 Z1391 91),(R Z4802 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z5652,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 (R Z3288 u56 56) 64),Z6795,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨Z717,Z4318,(R Z7502 u88 88),Z717⟩,⟨Z1536,Z4965,Z1536,Z1536⟩,⟨Z2429,Z5958,Z2429,Z2429⟩,⟨Z3539,(R Z6935 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R Z7093 u119 119),(R u65 Z127 65)⟩,⟨Z933,Z4536,Z7782,Z933⟩,⟨(R Z1815 u100 100),Z5213,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2829 u56 56),(R Z6311 u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4022 u8 8),(R Z7228 u88 88),(R u65 Z437 65)⟩,⟨Z1203,Z4692,Z1203,Z1203⟩,⟨(R Z2138 u44 44),(R Z5470 u100 100),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3136 121),(R Z6719 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,Z4188,(R Z7401 u80 80),Z618⟩,⟨(R u91 Z1423 91),(R Z4827 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R Z5714 u100 100),Z2329,Z2329⟩,⟨Z3353,(R Z6823 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z747,Z4364,Z7552,Z747⟩,⟨Z1552,Z5056,Z1552,Z1552⟩,⟨(R u57 Z2490 57),Z6038,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3578,(R (R Z6960 u21 21) u85 85),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7003,(R u65 Z24 65)⟩,⟨Z787,Z4418,(R (R Z7592 u21 21) u85 85),Z787⟩,⟨(R u91 Z1598 91),Z5095,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,(R Z6089 u118 118),Z2577,Z2577⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3840,(R Z7135 u119 119),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1011 u52 52),(R Z4588 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1898 101),Z5311,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2946,(R (R (R Z6402 u21 21) u85 85) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4072,(R Z7284 u118 118),Z501⟩,⟨Z1329,(R Z4751 u8 8),Z1329,Z1329⟩,⟨(R Z2194 u44 44),Z5506,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3203,Z6750,Z3203,Z3203⟩⟩,⟨⟨Z675,Z4250,(R Z7434 u80 80),Z675⟩,⟨Z1500,(R Z4874 u8 8),Z1500,Z1500⟩,⟨Z2376,(R Z5771 u100 100),Z2376,Z2376⟩,⟨Z3425,(R (R Z6888 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,Z7044,(R u1 Z41 1)⟩,⟨(R u65 Z866 65),Z4462,(R Z7646 u88 88),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5141,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2677 116),(R Z6163 u119 119),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z300,Z3887,Z7182,Z300⟩,⟨Z1108,Z4626,Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z5400,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2978 121),(R (R Z6482 u88 88) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4126,(R (R Z7322 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z4777 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),Z5575,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3262 u119 119) u128 128),(R Z6777 u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z691,Z4288,(R (R Z7480 u80 80) u118 118),Z691⟩,⟨Z1519,Z4904,Z1519,Z1519⟩,⟨Z2404,Z5822,Z2404,Z2404⟩,⟨Z3472,(R (R Z6919 u21 21) u85 85),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3750,(R Z7071 u80 80),Z88⟩,⟨Z914,Z4512,Z7699,Z914⟩,⟨Z1765,Z5175,Z1765,Z1765⟩,⟨Z2758,(R (R Z6242 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u104 Z383 104),(R Z3996 u8 8),Z7205,(R u104 Z383 104)⟩,⟨Z1155,Z4668,Z1155,Z1155⟩,⟨(R u57 Z2076 57),Z5441,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6596 u119 119),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z588 u44 44),Z4156,(R Z7360 u119 119),(R Z588 u44 44)⟩,⟨(R u27 Z1395 27),(R Z4807 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R Z5671 u100 100),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3319,(R Z6803 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),Z4328,(R (R Z7509 u88 88) u118 118),(R Z721 u80 80)⟩,⟨Z1540,Z4988,Z1540,Z1540⟩,⟨Z2433,(R Z5970 u80 80),Z2433,Z2433⟩,⟨Z3550,(R Z6941 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3792,(R (R Z7098 u21 21) u85 85),Z141⟩,⟨(R u27 Z938 27),Z4548,(R Z7789 u119 119),(R u27 Z938 27)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5220,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2917 57),(R Z6328 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z460,(R Z4038 u8 8),(R (R Z7235 u88 88) u118 118),Z460⟩,⟨(R (R Z1225 u8 8) u56 56),Z4704,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2143 u44 44),Z5474,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z3143 121),Z6726,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z640,Z4200,(R (R Z7408 u80 80) u118 118),Z640⟩,⟨(R u91 Z1427 91),(R Z4838 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z5723,Z2339,Z2339⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩,⟨⟨Z764,Z4378,(R Z7559 u119 119),Z764⟩,⟨(R u27 Z1559 27),Z5065,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6048,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3593,(R (R Z6966 u21 21) u85 85),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35568 ok35568)
