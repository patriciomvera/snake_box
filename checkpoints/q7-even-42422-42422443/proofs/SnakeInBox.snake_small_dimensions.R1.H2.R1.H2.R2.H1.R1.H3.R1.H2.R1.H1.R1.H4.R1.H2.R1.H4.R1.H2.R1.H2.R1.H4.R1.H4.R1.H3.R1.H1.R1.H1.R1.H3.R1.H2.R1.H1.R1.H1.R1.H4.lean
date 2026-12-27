import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776900026302492) (lf 57349) (lf 57349)) (node (lf 57728186064937) (lf 8190984947447971807240) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 1153009474127659040) (lf 1744981) (lf 1744981)) (lf 8121131093)) (node (node (lf 113261375897744) (lf 8265006128515753967656) (lf 113261375897744) (lf 113261375897744)) (node (lf 1369129474381414440) (lf 8191345235418162102280) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 105785658228184424664186958) (lf 990900775847329862) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1139548161054703836)) (node (node (lf 88520954929289) (lf 1112470480947937288) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325083) (lf 1152998479011381260) (lf 12819325083) (lf 12819325083)) (node (lf 61029942616135) (lf 9445732885811436437596) (lf 61029942616135) (lf 61029942616135)) (lf 3227925)) (node (node (lf 1302559) (lf 1112510066051481648) (lf 1302559) (lf 1302559)) (node (lf 14228750536) (lf 720660608143589402) (lf 14228750536) (lf 14228750536)) (lf 139104127639781) (lf 3342673))) (node (node (node (lf 2617319431) (lf 1117015862554853472) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 5903651732698609958920) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951382) (lf 8781713116566119088160) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040503)) (node (node (lf 10134659219) (lf 1080990365949673516) (lf 10134659219) (lf 10134659219)) (node (lf 417827) (lf 8117234002149041668108) (lf 417827) (lf 417827)) (node (lf 1843297) (lf 9445723866517553774662) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334)) (node (node (lf 87421711769747) (lf 806225706555179020) (lf 87421711769747) (lf 87421711769747)) (node (lf 95509714830349899516968988) (lf 7305604288900155785236) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9076870068535266164902) (lf 3277089)) (node (node (lf 1318945) (lf 1112518863621029958) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 8117459189826991996954) (lf 15638012103) (lf 15638012103)) (lf 132507192090799) (lf 3539303))) (node (node (node (lf 92919001325703) (lf 1080969473886257176) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450157) (lf 8781370829800298774536) (lf 1450157) (lf 1450157)) (node (lf 16846151899) (lf 129754184122416) (lf 16846151899) (lf 16846151899)) (lf 8523849851)) (node (node (lf 99516071190675) (lf 1080990367291850816) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 720652911562194956) (lf 2023609) (lf 2023609)) (node (lf 140752589668572) (lf 1044956066809086032) (lf 140752589668572) (lf 140752589668572)) (lf 14167680482238421467200)) (node (node (lf 15944730714125) (lf 1044933529236733964) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 8781442893991406600212) (lf 17114325167) (lf 17114325167)) (lf 132506789404841) (lf 3375413)) (node (node (lf 88521357598865) (lf 127555362160720) (lf 88521357598865) (lf 88521357598865)) (node (lf 1810637) (lf 129752707727386) (lf 1810637) (lf 1810637)) (lf 132507192107241) (lf 3252619))) (node (node (node (lf 1206988891270258698) (lf 1135017067730141212) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040468655) (lf 8707754990291166740488) (lf 16040468655) (lf 16040468655)) (node (lf 123709890928845) (lf 1062958370958917692) (lf 123709890928845) (lf 123709890928845)) (lf 68727732019261)) (node (node (lf 2080563219) (lf 1080987070233313366) (lf 2080563219) (lf 2080563219)) (node (lf 8120639513) (lf 990868890009960460) (lf 8120639513) (lf 8120639513)) (node (lf 13134604257418583777378) (lf 129757136912476) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3514795)) (node (node (lf 88521223397525) (lf 87966299349024) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695649) (lf 999880487445594132) (lf 141300197695649) (lf 141300197695649)) (lf 16846266603) (lf 3473729)) (node (node (lf 15369412777) (lf 14899634270) (lf 15369412777) (lf 15369412777)) (node (lf 16040845519) (lf 1044923081459990560) (lf 16040845519) (lf 16040845519)) (lf 2056437) (lf 3441023)))) (node (node (node (node (lf 90119) (lf 131951999713310) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 5682263782215928414216) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295916693) (lf 129753110380576) (lf 14295916693) (lf 14295916693)) (lf 7852564565)) (node (node (lf 11879456909) (lf 8264925065921484406828) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783057) (lf 8707863076682223829000) (lf 106114751783057) (lf 106114751783057)) (node (lf 123710025195679) (lf 1071965570347958342) (lf 123710025195679) (lf 123710025195679)) (lf 70927023595583)) (node (node (lf 101715631349897) (lf 135798813327368) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026797) (lf 129751768203276) (lf 35738222026797) (lf 35738222026797)) (node (lf 108203214755541699262988326) (lf 8707908159957497610334) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408153)) (node (node (lf 10805829787) (lf 2023484) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 792718202181648410) (lf 1630279) (lf 1630279)) (lf 9298240007368016167084) (lf 3277149))) (node (node (node (lf 11208302727) (lf 138554572406908) (lf 11208302727) (lf 11208302727)) (node (lf 15772115119) (lf 693629114774667272) (lf 15772115119) (lf 15772115119)) (node (lf 6376104027) (lf 108863462883376) (lf 6376104027) (lf 6376104027)) (lf 2089207)) (node (node (lf 14161207443) (lf 8265006135112823734324) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 5903651734897633214476) (lf 1466515) (lf 1466515)) (node (lf 70925010329681) (lf 8707908146763358076998) (lf 70925010329681) (lf 70925010329681)) (lf 9408965512754617893054)) (node (node (lf 120409073901723) (lf 76969840893964) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 6493974571253223391252) (lf 4228341807) (lf 4228341807)) (lf 66527500754985) (lf 3522851)) (node (node (lf 35736342749209) (lf 1153030364848906310) (lf 35736342749209) (lf 35736342749209)) (node (lf 745551) (lf 8781541976481743814682) (lf 745551) (lf 745551)) (lf 140203907735727) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 1080990364607496216) (lf 110512261177481) (lf 110512261177481)) (node (lf 1941677) (lf 8560081958509419560968) (lf 1941677) (lf 1941677)) (node (lf 9224371956933029675162) (lf 8560280138883256778800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523833403)) (node (node (lf 117110136283283) (lf 1144046259633373248) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564839) (lf 8560009903114404757516) (lf 1564839) (lf 1564839)) (node (lf 140752589652128) (lf 1044957166320730192) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751857)) (node (node (lf 51129237069837) (lf 135799618633748) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222010417) (lf 1044916484390223892) (lf 35738222010417) (lf 35738222010417)) (lf 136904835899561) (lf 3359031)) (node (node (lf 106113677893785) (lf 129750358917200) (lf 106113677893785) (lf 106113677893785)) (node (lf 14832738445) (lf 8707908122574102265882) (lf 14832738445) (lf 14832738445)) (lf 141303419363505) (lf 3449251))) (node (node (node (lf 94568470151309) (lf 9298167905236374257692) (lf 94568470151309) (lf 94568470151309)) (node (lf 1958063) (lf 990866690986868744) (lf 1958063) (lf 1958063)) (node (lf 139103053717661) (lf 14764703804) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093)) (node (node (lf 10671546515) (lf 1135039062526099552) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 108861046964236) (lf 16711622837) (lf 16711622837)) (node (lf 15638241507) (lf 129757271130206) (lf 15638241507) (lf 15638241507)) (lf 3211529)) (node (node (lf 121506572230805) (lf 10737836064) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 1153002877057892372) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1958123) (lf 3227975)) (node (node (lf 15302230184) (lf 15973376110) (lf 15302230184) (lf 15302230184)) (node (lf 184724396580942) (lf 108862389141536) (lf 184724396580942) (lf 184724396580942)) (lf 2023651) (lf 123154966773771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953878761530) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 7305577260705321746440) (lf 11879653513) (lf 11879653513)) (node (lf 16443416725) (lf 8560280130087163756576) (lf 16443416725) (lf 16443416725)) (lf 16712114389)) (node (node (lf 88520417976457) (lf 9298023798844391161900) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030833297) (lf 8781713103371979554824) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245099679) (lf 127556637229126) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711701987074490430)) (node (node (lf 828750302635278472) (lf 135798813491208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977645) (lf 8560280119092047478796) (lf 35738221977645) (lf 35738221977645)) (lf 131407277777095) (lf 3162395)) (node (node (lf 14966595743) (lf 135802974240838) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 8707655920994969059354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9298240007367613317292) (lf 3375457))) (node (node (node (lf 1630343) (lf 6346382606463792283672) (lf 1630343) (lf 1630343)) (node (lf 15704998060) (lf 8781343808202534502408) (lf 15704998060) (lf 15704998060)) (node (lf 6376087635) (lf 11811815472) (lf 6376087635) (lf 6376087635)) (lf 13872528070710259515448)) (node (node (lf 15944596496403) (lf 1080987068354265146) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622741) (lf 693631313797922828) (lf 12416622741) (lf 12416622741)) (node (lf 53332555735073) (lf 9445804931310846591046) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841345)) (node (node (lf 981886983952629915) (lf 98415686582284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575611) (lf 87970862596116) (lf 12953575611) (lf 12953575611)) (lf 1621361843598311464) (lf 3457327)) (node (node (lf 10625612834976808796184) (lf 120952453726259) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12175328519692063621130) (lf 999883785980477466) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203773452463) (lf 3342701))) (node (node (node (lf 900812294115631238) (lf 7084324429206577840156) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906218125) (lf 990866690986704904) (lf 15906218125) (lf 15906218125)) (node (lf 12839492374438441861204) (lf 8781650074967428808752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980598971)) (node (node (lf 810733705035423890) (lf 131955758268502) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361316282518) (lf 96766418878476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6913024035) (lf 1062977062656868432) (lf 6913024035) (lf 6913024035)) (lf 9482770506747171700960)) (node (node (lf 51129505521685) (lf 1112516661242298388) (lf 51129505521685) (lf 51129505521685)) (node (lf 70922862469153) (lf 8117459186528457113620) (lf 70922862469153) (lf 70922862469153)) (lf 9150666052579048063144) (lf 3522875)) (node (node (lf 123705863905425) (lf 130849870561360) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376005711) (lf 8117360113933724549152) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837160) (lf 3219847))) (node (node (node (lf 112161730035853) (lf 9372062967922403770396) (lf 112161730035853) (lf 112161730035853)) (node (lf 26941189365801) (lf 1071931485487497224) (lf 26941189365801) (lf 26941189365801)) (node (lf 9298167940976811278492) (lf 15972810812) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221)) (node (node (lf 14429642887) (lf 9372081019704308629600) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 8781541968785162420236) (lf 12416524441) (lf 12416524441)) (node (lf 15906709733) (lf 130857453863016) (lf 15906709733) (lf 15906709733)) (lf 3178765)) (node (node (lf 121506840682637) (lf 1112510064977739808) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 129752305074196) (lf 581699) (lf 581699)) (lf 68726792478821) (lf 3195211)) (node (node (lf 6912548903) (lf 5682227753418909384712) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 8781541979780278698016) (lf 5839167571) (lf 5839167571)) (lf 2056403) (lf 131951596429336)))) (node (node (node (node (lf 1409359877) (lf 16107765904) (lf 1409359877) (lf 1409359877)) (node (lf 15637749897) (lf 8191020976244990836744) (lf 15637749897) (lf 15637749897)) (node (lf 52232641372183) (lf 8781650066171335786528) (lf 52232641372183) (lf 52232641372183)) (lf 16980549813)) (node (node (lf 1204243) (lf 1080981569856520236) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 666609714691473420) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9371954918371161194654) (lf 8191345269503022563398) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358887647)) (node (node (lf 85232590831888008332066826) (lf 1112516660436992008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95507501207548606221221916) (lf 8781695091172493295628) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 131407143297191) (lf 3440927)) (node (node (lf 122608365592731) (lf 1112510067527876678) (lf 122608365592731) (lf 122608365592731)) (node (lf 963883583378350214) (lf 1044919782925107226) (lf 963883583378350214) (lf 963883583378350214)) (lf 13503584176538449985582) (lf 3457381))) (node (node (node (lf 1188963496369373188) (lf 1080950782188306456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 720650712538939400) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832853203) (lf 1071953475720052784) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284712)) (node (node (lf 83418980840616371656237074) (lf 1080987068756918336) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515699) (lf 8707556834106585333772) (lf 1515699) (lf 1515699)) (node (lf 141302345490653) (lf 15838576720) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590881)) (node (node (lf 18143888236565) (lf 12013633548) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 7305703368091958116372) (lf 12819325103) (lf 12819325103)) (lf 128108608659657) (lf 3244337)) (node (node (lf 10625756967207516209176) (lf 122052099571763) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1794255) (lf 1153006175592775706) (lf 1794255) (lf 1794255)) (lf 8855513644349823500462) (lf 3482023))) (node (node (node (lf 221195) (lf 8486367050803601473564) (lf 221195) (lf 221195)) (node (lf 1450159) (lf 891787498379329544) (lf 1450159) (lf 1450159)) (node (lf 12839492374438441811996) (lf 13288128572) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846250171)) (node (node (lf 954862087519248530) (lf 136355549610104) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639541) (lf 8707655913298387664908) (lf 8120639541) (lf 8120639541)) (node (lf 128658297356515) (lf 1153051255569743952) (lf 128658297356515) (lf 128658297356515)) (lf 9482761497348356702400)) (node (node (lf 33537050976269) (lf 98416626106394) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744817) (lf 8781541973183208931348) (lf 141300197744817) (lf 141300197744817)) (lf 7449976939) (lf 3309885)) (node (node (lf 8265006124671624741008) (lf 140746079264848) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449862223) (lf 8781442900588476366880) (lf 7449862223) (lf 7449862223)) (lf 1153054011597586608) (lf 3539325))) (node (node (node (lf 13892968593) (lf 1080987066475216926) (lf 13892968593) (lf 13892968593)) (node (lf 11215908654132681343016) (lf 127552476479496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825498701911) (lf 1062970465587003452) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527069)) (node (node (lf 10330428900450345598996) (lf 9372081032898448162936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 999876089399083020) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 140753461313646) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 990879889489084564) (lf 135801497845808) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369609417) (lf 8707908119275567382548) (lf 15369609417) (lf 15369609417)) (lf 1639378441399517284) (lf 3211601)) (node (node (lf 1384489) (lf 7305541231908302716936) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 999887084515360800) (lf 14698602707) (lf 14698602707)) (lf 9224480056518695862450) (lf 702645114417414168))))) (node (node (node (node (node (lf 90117) (lf 1008892088102420508) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 8559919828922833928200) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531287650685304852) (lf 120957017227296) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8121131061)) (node (node (lf 113261375897734) (lf 1080969474959999016) (lf 113261375897734) (lf 113261375897734)) (node (lf 97318524526737) (lf 8560280116893024223240) (lf 97318524526737) (lf 97318524526737)) (node (lf 105784551419033653416149022) (lf 999907975236288582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609204256988)) (node (node (lf 88520954912905) (lf 1112477078017802248) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845856923) (lf 120955675049996) (lf 16845856923) (lf 16845856923)) (node (lf 57731273252903) (lf 8707908158857985982556) (lf 57731273252903) (lf 57731273252903)) (lf 3277077)) (node (node (lf 52229017165851) (lf 1112519961656279088) (lf 52229017165851) (lf 52229017165851)) (node (lf 15302492360) (lf 87971265249306) (lf 15302492360) (lf 15302492360)) (lf 139104127590605) (lf 3391829))) (node (node (node (lf 4764803079) (lf 131956831551590) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 6493947543058389352456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108003719927611542) (lf 9445795903220870905888) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951)) (node (node (lf 10403094675) (lf 1117024660526923820) (lf 10403094675) (lf 10403094675)) (node (lf 417811) (lf 8559955859918876213260) (lf 417811) (lf 417811)) (node (lf 53332690051153) (lf 8560289158177139441734) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106302)) (node (node (lf 102814874558611) (lf 1112477078286237708) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592303) (lf 693635711844433940) (lf 4362592303) (lf 4362592303)) (lf 1908841) (lf 3293473)) (node (node (lf 18144022470681) (lf 1071965574978715718) (lf 18144022470681) (lf 18144022470681)) (node (lf 13490512009) (lf 8191246166121964421146) (lf 13490512009) (lf 13490512009)) (lf 140203907735783) (lf 3211625))) (node (node (node (lf 110512261111943) (lf 131954818351128) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686285) (lf 96766150443016) (lf 11879686285) (lf 11879686285)) (node (lf 14967070875) (lf 130853695766576) (lf 14967070875) (lf 14967070875)) (lf 8389615723)) (node (node (lf 117108257235091) (lf 9298194946625347829824) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 87970325725196) (lf 1564851) (lf 1564851)) (node (lf 123709958095008) (lf 1062970465587003472) (lf 123709958095008) (lf 123709958095008)) (lf 14167680482238421270592)) (node (node (lf 33537051025429) (lf 1112516660705427468) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 891794094777925652) (lf 17114325151) (lf 17114325151)) (lf 136904835915945) (lf 3391797)) (node (node (lf 123705863954585) (lf 135805256138832) (lf 123705863954585) (lf 123705863954585)) (node (lf 1941709) (lf 8560280126788628873242) (lf 1941709) (lf 1941709)) (lf 141303419363565) (lf 3375481))) (node (node (node (lf 9887652997285959254020) (lf 1144024266984898588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433767) (lf 8781541966586139164680) (lf 1433767) (lf 1433767)) (node (lf 139103322218709) (lf 1071965570347876412) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 5838725143) (lf 1080989269927690336) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1044912086343712780) (lf 12953526453) (lf 12953526453)) (node (lf 1603345245998456930) (lf 130856648556636) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3547567)) (node (node (lf 88521223397517) (lf 98417028759584) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197630113) (lf 1044916484390387732) (lf 141300197630113) (lf 141300197630113)) (lf 1941739) (lf 3547567)) (node (node (lf 15369412781) (lf 16577708126) (lf 15369412781) (lf 15369412781)) (node (lf 1827023) (lf 1062937480237908000) (lf 1827023) (lf 1827023)) (lf 2007267) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 1008898685172187176) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 5903624711100845686792) (lf 128104984289447) (lf 128104984289447)) (node (lf 16443482325) (lf 130852622024736) (lf 16443482325) (lf 16443482325)) (lf 7852433461)) (node (node (lf 10805715081) (lf 1080962878158569516) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849681) (lf 8781650052977196253192) (lf 132503030849681) (lf 132503030849681)) (node (lf 140202833862871) (lf 1153030364848586822) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966)) (node (node (lf 720660063086346376) (lf 891811141637423112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 130851279847436) (lf 68723839311931) (lf 68723839311931)) (lf 108203214782563847118569510) (lf 3424537)) (node (node (lf 122606352326811) (lf 135804450734140) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687948871) (lf 96767358402586) (lf 56630687948871) (lf 56630687948871)) (lf 8855504637150434525356) (lf 3342685))) (node (node (node (lf 13355786375) (lf 139654084034686) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 84671522357256) (lf 12483674284) (lf 12483674284)) (node (lf 6241869907) (lf 8117459201921619902512) (lf 6241869907) (lf 6241869907)) (lf 2023655)) (node (node (lf 14161240211) (lf 1080987067951611956) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 6493947545257412608012) (lf 1482805) (lf 1482805)) (node (lf 53332689952801) (lf 8781695123058330501190) (lf 53332689952801) (lf 53332689952801)) (lf 2105473)) (node (node (lf 120409073868947) (lf 135799081762828) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 720657308266528788) (lf 4228341791) (lf 4228341791)) (lf 66527500738601) (lf 3457325)) (node (node (lf 53330676293663) (lf 1153057307581481030) (lf 53330676293663) (lf 53330676293663)) (node (lf 876623) (lf 9445624763136495632410) (lf 876623) (lf 876623)) (lf 140203773485287) (lf 3244397))) (node (node (node (lf 110512261243017) (lf 1117024659184746520) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218125) (lf 8707655911099364409352) (lf 15906218125) (lf 15906218125)) (node (lf 1810525) (lf 8707854091473201627184) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 117108525703317) (lf 9298276011418640646208) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564823) (lf 8781370831999322030092) (lf 1564823) (lf 1564823)) (node (lf 6913040483) (lf 1062971565098647632) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 51131384569883) (lf 1112497969544347668) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221944865) (lf 1071938082557100052) (lf 35738221944865) (lf 35738221944865)) (lf 136905372803273) (lf 3424567)) (node (node (lf 106113677893777) (lf 135805524607056) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480269) (lf 8781713113267584204826) (lf 15906480269) (lf 15906480269)) (lf 141303419347177) (lf 3506553))) (node (node (node (lf 112160656195725) (lf 1117024659453181980) (lf 112160656195725) (lf 112160656195725)) (node (lf 16040452263) (lf 999873890375827464) (lf 16040452263) (lf 16040452263)) (node (lf 9298167940976811344076) (lf 14898937916) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 14429642899) (lf 1144046261780856928) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 8117459182130410602508) (lf 12953526441) (lf 12953526441)) (node (lf 15906676963) (lf 130856782774366) (lf 15906676963) (lf 15906676963)) (lf 3227913)) (node (node (lf 121506572230797) (lf 12013797408) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231053472) (lf 120956211920916) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1925347) (lf 3293511)) (node (node (lf 15302295720) (lf 1112518865097424988) (lf 15302295720) (lf 15302295720)) (node (lf 22549241934) (lf 8117459193125526880288) (lf 22549241934) (lf 22549241934)) (lf 2023635) (lf 123154966773827)))) (node (node (node (node (lf 1204359) (lf 131954281414720) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 666607517010395144) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269653364884) (lf 8707854082677108604960) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114357)) (node (node (lf 97316510998665) (lf 1035937877001551916) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 5682263784414951669772) (lf 106114751733905) (lf 106114751733905)) (node (lf 140202699612319) (lf 129755660517446) (lf 140202699612319) (lf 140202699612319)) (lf 115457101795695841518534718)) (node (node (lf 828750302635262088) (lf 12013600776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723839311925) (lf 8781641047976964751372) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777063) (lf 3195163)) (node (node (lf 10671579287) (lf 13289021510) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 891797393312808986) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 3440993))) (node (node (node (lf 13356032135) (lf 6420169582758764707864) (lf 13356032135) (lf 13356032135)) (node (lf 15704998062) (lf 6493974564656153624584) (lf 15704998062) (lf 15704998062)) (node (lf 8255168603) (lf 990888681219424304) (lf 8255168603) (lf 8255168603)) (lf 13872496543863466164280)) (node (node (lf 46732801155093) (lf 9298167921729048674362) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443187381) (lf 84671790792716) (lf 16443187381) (lf 16443187381)) (node (lf 70925010313249) (lf 14764703824) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609)) (node (node (lf 981886983818403986) (lf 76973800554508) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575599) (lf 8117288049742616723476) (lf 12953575599) (lf 12953575599)) (lf 1621361843598295080) (lf 3522863)) (node (node (lf 10625756950164884652056) (lf 120958292295760) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695949) (lf 1044919782925271066) (lf 1695949) (lf 1695949)) (lf 140203773255855) (lf 3211631))) (node (node (node (lf 900812294652502150) (lf 1080959578549895196) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 999873890375663624) (lf 1433647) (lf 1433647)) (node (lf 12839366271999406669852) (lf 8707908134668730171440) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816747)) (node (node (lf 954848893111279762) (lf 131956429357152) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362543157) (lf 8117360102938608271372) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 1071984262045827152) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 33537319477261) (lf 1062947928283119636) (lf 33537319477261) (lf 33537319477261)) (node (lf 96716463925156082222497824) (lf 8191246162823429537812) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8855486620552901755048) (lf 3178813)) (node (node (lf 123708011454609) (lf 135805658841168) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449747535) (lf 8191147090228696973344) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587504) (lf 3375485))) (node (node (node (lf 10671497351) (lf 9372080982320913285148) (lf 10671497351) (lf 10671497351)) (node (lf 35737416622125) (lf 1152996279988125704) (lf 35737416622125) (lf 35737416622125)) (node (lf 9298154428528259072156) (lf 17180917820) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719085)) (node (node (lf 1253401) (lf 1135043461646352504) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9445624755439914237964) (lf 16711622825) (lf 16711622825)) (node (lf 15906709733) (lf 140753058660456) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 121506572181645) (lf 1062947929088426016) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 130851816718356) (lf 680003) (lf 680003)) (lf 59930565189677) (lf 3244363)) (node (node (lf 11745435815) (lf 5903588682303826657288) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 9445624766435030515744) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 131954280783936)))) (node (node (node (node (lf 1409392645) (lf 131955757809750) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 8559955857719852957704) (lf 101716705222793) (lf 101716705222793)) (node (lf 122609976631495) (lf 9445732852826087604256) (lf 122609976631495) (lf 122609976631495)) (lf 16443547861)) (node (node (lf 1812111379) (lf 1080987067414741036) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 7305577262904345001996) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9371954918371161129118) (lf 8560280150977884684358) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887615)) (node (node (lf 85232590957989897477251082) (lf 1062947927477813256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919687724) (lf 8781713105571002810380) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 9076870068535266394310) (lf 3178785)) (node (node (lf 14966579351) (lf 1062958370958917683) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 1062934181703024666) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13503584176538181550126) (lf 3408231))) (node (node (node (lf 1188972292462395396) (lf 1080956279746527256) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 87970057289736) (lf 59926672416781) (lf 59926672416781)) (node (lf 16846135515) (lf 120958090969136) (lf 16846135515) (lf 16846135515)) (lf 9445854497302812360888)) (node (node (lf 83418980840616371454885892) (lf 9150593972437638709312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 6493974566855176880140) (lf 1564857) (lf 1564857)) (node (lf 123710025212065) (lf 15972810832) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590849)) (node (node (lf 18143888236557) (lf 16577036300) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 96766955749396) (lf 12819325087) (lf 12819325087)) (lf 128108608659625) (lf 3260721)) (node (node (lf 88521357631633) (lf 122057803939920) (lf 88521357631633) (lf 88521357631633)) (node (lf 1925327) (lf 120956614574106) (lf 1925327) (lf 1925327)) (lf 9372026984762365821102) (lf 3359091))) (node (node (node (lf 1155085) (lf 1080969474154692636) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 108860778528776) (lf 16040468655) (lf 16040468655)) (node (lf 123709890978005) (lf 990900775847247932) (lf 123709890978005) (lf 123709890978005)) (lf 16846119099)) (node (node (lf 954862087519273109) (lf 138554572865660) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362543145) (lf 8781442889593360089100) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 1153052355081388112) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 51129237020685) (lf 135800021450778) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197744801) (lf 9445624759837960749076) (lf 141300197744801) (lf 141300197744801)) (lf 8255283307) (lf 3326269)) (node (node (lf 1306097771362959395) (lf 140754065293392) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 14966972615) (lf 891800691847692320) (lf 14966972615) (lf 14966972615)) (lf 974965) (lf 3359103))) (node (node (node (lf 95668115996806) (lf 8264916056523206393896) (lf 95668115996806) (lf 95668115996806)) (node (lf 1369121227842879528) (lf 129751499767816) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332690001951) (lf 1071977664975962172) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609606975724)) (node (node (lf 10330428896601853558792) (lf 806221308240166920) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638710399003) (lf 1044912086343876620) (lf 34638710399003) (lf 34638710399003)) (node (lf 1941733) (lf 8560289170271767347292) (lf 1941733) (lf 1941733)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 11811577904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369674953) (lf 8781713109969049321492) (lf 15369674953) (lf 15369674953)) (lf 1639370194860933164) (lf 3244369)) (node (node (lf 26940786663433) (lf 630578719991365640) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 1044923081460154400) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 109961364504600))))) (node (node (node (node (node (lf 155653) (lf 131951865495580) (lf 155653) (lf 155653)) (node (lf 11342766217) (lf 8707493781512778776584) (lf 11342766217) (lf 11342766217)) (node (lf 14832804051) (lf 122056528871456) (lf 14832804051) (lf 14832804051)) (lf 8389566565)) (node (node (lf 9731940489) (lf 131954818482216) (lf 9731940489) (lf 9731940489)) (node (lf 97318524493969) (lf 8707854069482969071624) (lf 97318524493969) (lf 97318524493969)) (node (lf 105785658228184424664121374) (lf 1044943972181082182) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2089087)) (node (node (lf 101715631349909) (lf 806241099449761800) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 122055186694156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808365639) (lf 8781695135152958406748) (lf 61029808365639) (lf 61029808365639)) (lf 3326229)) (node (node (lf 10551816850933027127318) (lf 135802974158908) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 15302557896) (lf 8117288053041151606810) (lf 15302557896) (lf 15302557896)) (lf 139104127590573) (lf 3195229))) (node (node (node (lf 1122439) (lf 1135033559599251558) (lf 1122439) (lf 1122439)) (node (lf 12550791341) (lf 693629113432489992) (lf 12550791341) (lf 12550791341)) (node (lf 1108007568553853078) (lf 11811651632) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974935)) (node (node (lf 14161191059) (lf 8265006131814288850990) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 8707529812508821061644) (lf 1482931) (lf 1482931)) (node (lf 70925010329693) (lf 8707863110767084290118) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099733975230)) (node (node (lf 120409073885339) (lf 806241099718197260) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592287) (lf 84672327663636) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 3326241)) (node (node (lf 35736342749213) (lf 1112519963132674118) (lf 35736342749213) (lf 35736342749213)) (node (lf 15638012041) (lf 8560181047596826542106) (lf 15638012041) (lf 15638012041)) (lf 132507192058031) (lf 3309929))) (node (node (node (lf 92919001391241) (lf 1080987066072563736) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 8117360100739585015816) (lf 15906250925) (lf 15906250925)) (node (lf 14698569883) (lf 140749300564016) (lf 14698569883) (lf 14698569883)) (lf 8389615675)) (node (node (lf 99516339626131) (lf 1117024661869101120) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 8117288045344570212364) (lf 1466535) (lf 1466535)) (node (lf 1153045214564941984) (lf 1071977664975962192) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002353)) (node (node (lf 51129237069845) (lf 1071955127001006092) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 9932603412) (lf 1581121) (lf 1581121)) (lf 128108608430249) (lf 3424565)) (node (node (lf 106113677910161) (lf 129749620490291) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679501) (lf 8707854079378573721626) (lf 1679501) (lf 1679501)) (lf 141303419363561) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 1080981568782778396) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 9445624753240890982408) (lf 16040452263) (lf 16040452263)) (node (lf 123709890928797) (lf 1153030364848504892) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492541)) (node (node (lf 10671562903) (lf 1080990369439334496) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1071933684510588940) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132963) (lf 140752253354076) (lf 130307766132963) (lf 130307766132963)) (lf 3383707)) (node (node (lf 121506840682651) (lf 87968916832288) (lf 121506840682651) (lf 121506840682651)) (node (lf 869299194036617376) (lf 1062930883168305172) (lf 869299194036617376) (lf 869299194036617376)) (lf 16040943843) (lf 3162439)) (node (node (lf 12081004712) (lf 15839158380) (lf 12081004712) (lf 12081004712)) (node (lf 1958095) (lf 1071944679626866720) (lf 1958095) (lf 1958095)) (lf 2007251) (lf 3211649)))) (node (node (node (node (lf 548871) (lf 131952939237420) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 6493920521460625080328) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832803989) (lf 140748226822176) (lf 14832803989) (lf 14832803989)) (lf 16980582645)) (node (node (lf 11879456905) (lf 8265006130714777223212) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833321) (lf 8707908112678497615880) (lf 132503030833321) (lf 132503030833321)) (node (lf 123710025162911) (lf 120959567364166) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 828750302635278484) (lf 1112497968739041288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 140746884644876) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777123) (lf 3490073)) (node (node (lf 10805829783) (lf 135805658841148) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504854511682) (lf 8117360110635189665818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9298240007368015970476) (lf 3162463))) (node (node (node (lf 1237127) (lf 1144052853481914492) (lf 1237127) (lf 1237127)) (node (lf 15704899756) (lf 8117261021547782684680) (lf 15704899756) (lf 15704899756)) (node (lf 8255152219) (lf 8707755012281399296048) (lf 8255152219) (lf 8255152219)) (lf 2023639)) (node (node (lf 7748434236364146507923) (lf 9298167918430513791028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950966136882) (lf 693631312455745548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 70925010329633) (lf 8781713137456840015942) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841401)) (node (node (lf 837756402579759250) (lf 891811141905858572) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 7305631310497920057364) (lf 8523341883) (lf 8523341883)) (lf 1621361843598311524) (lf 3408175)) (node (node (lf 35736342732825) (lf 1466448) (lf 35736342732825) (lf 35736342732825)) (node (lf 647179) (lf 10335420442) (lf 647179) (lf 647179)) (lf 131407411994799) (lf 3260781))) (node (node (node (lf 756688309946753158) (lf 1135039057694261272) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879686285) (lf 891787497708158984) (lf 11879686285) (lf 11879686285)) (node (lf 68725987057755) (lf 8781641067768174051376) (lf 68725987057755) (lf 68725987057755)) (lf 16980599019)) (node (node (lf 117110136316053) (lf 9372062987713613070400) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023615) (lf 7305703363693911605260) (lf 2023615) (lf 2023615)) (node (lf 7181475939) (lf 1071978764487606352) (lf 7181475939) (lf 7181475939)) (lf 141304224686305)) (node (node (lf 18143888187405) (lf 12013699092) (lf 18143888187405) (lf 18143888187405)) (node (lf 70922862567473) (lf 891794095449096212) (lf 70922862567473) (lf 70922862567473)) (lf 136905372803241) (lf 3473719)) (node (node (lf 123705863938193) (lf 130849266335795) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 792721500716531744) (lf 1695823) (lf 1695823)) (lf 132507057856689) (lf 3539321))) (node (node (node (lf 112161729937549) (lf 1135039057962696732) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040583343) (lf 1044909887320621064) (lf 16040583343) (lf 16040583343)) (node (lf 8265136760400524181660) (lf 15570108476) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658288700)) (node (node (lf 10671546503) (lf 9298276029010826690656) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 8191246158425383026700) (lf 12953526425) (lf 12953526425)) (node (lf 1876195) (lf 140752387571806) (lf 1876195) (lf 1876195)) (lf 3260681)) (node (node (lf 88521223348365) (lf 10738393120) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 122055723565076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2056427) (lf 3342663)) (node (node (lf 15302295724) (lf 1071977669606621276) (lf 15302295724) (lf 15302295724)) (node (lf 184724396580942) (lf 8191246169420499304480) (lf 184724396580942) (lf 184724396580942)) (lf 2023603) (lf 16107307019)))) (node (node (node (node (lf 1196166) (lf 1135012668878323776) (lf 1196166) (lf 1196166)) (node (lf 12416524425) (lf 81372987424776) (lf 12416524425) (lf 12416524425)) (node (lf 1761367) (lf 8781641058972081029152) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 97317584773257) (lf 131954818514988) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030800529) (lf 5903624713299868942348) (lf 132503030800529) (lf 132503030800529)) (node (lf 9371954918371161194702) (lf 130855172161606) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967)) (node (node (lf 1269787) (lf 16577003528) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 8781650055176219508748) (lf 68723839311917) (lf 68723839311917)) (lf 128108608413863) (lf 3277083)) (node (node (lf 12819095707) (lf 16577511494) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044231) (lf 10335256602) (lf 127008023044231) (lf 127008023044231)) (lf 13503584176538450182222) (lf 3375461))) (node (node (node (lf 1122313) (lf 8264843990133075312664) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 720650711196762120) (lf 1417261) (lf 1417261)) (node (lf 6376087579) (lf 1044931877553176624) (lf 6376087579) (lf 6376087579)) (lf 136905641238713)) (node (node (lf 83417800140907063963435012) (lf 1144024269400817728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 8117261023746805940236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 70925010214945) (lf 14898937936) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 981886983952621714) (lf 135799081926668) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575583) (lf 8707583860102396117012) (lf 12953575583) (lf 12953575583)) (lf 132506789404901) (lf 3178801)) (node (node (lf 10625756967207516225564) (lf 120954265763920) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794253) (lf 1062934181703188506) (lf 1794253) (lf 1794253)) (lf 9372026984762366017742) (lf 3285391))) (node (node (node (lf 900812294652559497) (lf 900825489059872796) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1360121175547961382) (lf 1044909887320457224) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12839492374438441861148) (lf 8781695110963702595632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816731)) (node (node (lf 7822230220957885309074) (lf 131956697792612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639465) (lf 8191147079233580695564) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 1153049056546455632) (lf 15772459235) (lf 15772459235)) (lf 9482770506746634698944)) (node (node (lf 51129505521677) (lf 1112518860265586708) (lf 51129505521677) (lf 51129505521677)) (node (lf 96718788228421268288241712) (lf 8560181044298291658772) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9150666052578913616040) (lf 3195197)) (node (node (lf 8265006124671624773784) (lf 140746078945331) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6375989319) (lf 8560081971703559094304) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837104) (lf 3391869))) (node (node (node (lf 11745239175) (lf 1080969474288910366) (lf 11745239175) (lf 11745239175)) (node (lf 35737416622121) (lf 120955406614536) (lf 35737416622121) (lf 35737416622121)) (node (lf 9298167940976408625308) (lf 999920069864292412) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719069)) (node (node (lf 18143619768329) (lf 1144050660901109880) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 9395896332) (lf 16711622809) (lf 16711622809)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 720662262378037388) (lf 891811144321777712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 811075) (lf 8707854076080038838292) (lf 811075) (lf 811075)) (lf 68726792478765) (lf 3260747)) (node (node (lf 15503532199) (lf 6493884492663606050824) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 10738073632) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 131956428505099)))) (node (node (node (node (lf 1105927) (lf 1026943870007279712) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 8707529810309797806088) (lf 128105521225897) (lf 128105521225897)) (node (lf 122609976533143) (lf 8707908125872637149216) (lf 122609976533143) (lf 122609976533143)) (lf 16443416757)) (node (node (lf 1812127763) (lf 9150593961442522431532) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 666609716033650700) (lf 434227) (lf 434227)) (node (lf 9371954918370892693662) (lf 8707854103567829532742) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358756543)) (node (node (lf 85232590957988797898440714) (lf 1071955126732570632) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899919622172) (lf 5903651739295679725588) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9076870068535266394278) (lf 3211553)) (node (node (lf 14966841503) (lf 1062958375723958342) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575462789254) (lf 1071941381091983386) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132507192090855) (lf 3424615))) (node (node (node (lf 1188972293469052934) (lf 1080958478769815576) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477723149) (lf 8117288043145546956808) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853147) (lf 122057602613296) (lf 14832853147) (lf 14832853147)) (lf 1121531563521933496)) (node (node (lf 83418980840616371656237060) (lf 9298167925027583557696) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515687) (lf 720652910220017676) (lf 1515687) (lf 1515687)) (node (lf 141302345490593) (lf 17180917840) (lf 141302345490593) (lf 141302345490593)) (lf 70926889394241)) (node (node (lf 33537319477275) (lf 1112510063635562508) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325179) (lf 8117360107336654782484) (lf 17114325179) (lf 17114325179)) (lf 136905372803303) (lf 3309873)) (node (node (lf 106113677910173) (lf 122053777408080) (lf 106113677910173) (lf 106113677910173)) (node (lf 1925339) (lf 122056126218266) (lf 1925339) (lf 1925339)) (lf 9372026984762097385646) (lf 3473779))) (node (node (node (lf 1206980094170578948) (lf 9298023790048298139676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702695) (lf 8117459179931387346952) (lf 11879702695) (lf 11879702695)) (node (lf 139103053766869) (lf 999907975236206652) (lf 139103053766869) (lf 139103053766869)) (lf 2072701)) (node (node (lf 2080579607) (lf 1080990368634028116) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 891789696731414540) (lf 4362543129) (lf 4362543129)) (node (lf 59930430972003) (lf 122060555403356) (lf 59930430972003) (lf 59930430972003)) (lf 3195139)) (node (node (lf 51131384569877) (lf 1112485875721568288) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288670369) (lf 9932767252) (lf 106115288670369) (lf 106115288670369)) (lf 16040960235) (lf 3350935)) (node (node (lf 12148121769) (lf 14765416540) (lf 12148121769) (lf 12148121769)) (node (lf 16040714439) (lf 10737909792) (lf 16040714439) (lf 16040714439)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 113260302041222) (lf 1080958479843557416) (lf 113260302041222) (lf 113260302041222)) (node (lf 1369129474381430828) (lf 130851011411976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 69825364451415) (lf 1071984262045827132) (lf 69825364451415) (lf 69825364451415)) (lf 1153060609606975708)) (node (node (lf 10330428900450345598984) (lf 1112466082901360648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624059232283) (lf 1062926485121794060) (lf 67624059232283) (lf 67624059232283)) (node (lf 2007269) (lf 8707863122861712195676) (lf 2007269) (lf 2007269)) (lf 3358995)) (node (node (lf 990878240020267148) (lf 12013928496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674957) (lf 720660606801412122) (lf 15369674957) (lf 15369674957)) (lf 1639378441399517228) (lf 3260753)) (node (node (lf 57727112241161) (lf 76974940848136) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 1062937480238071840) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 1008889889079164952))))) (node (node (node (node (node (lf 548869) (lf 1134992877669023772) (lf 548869) (lf 548869)) (node (lf 15637749927) (lf 8781280757807751200776) (lf 15637749927) (lf 15637749927)) (node (lf 121510330785941) (lf 127554087092256) (lf 121510330785941) (lf 121510330785941)) (lf 8389566517)) (node (node (lf 10805715085) (lf 1080987067146305576) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 8781641045777941495816) (lf 132503030849705) (lf 132503030849705)) (node (lf 105785658228184424395685918) (lf 1062958370958999622) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023726687)) (node (node (lf 101715094446217) (lf 1112485874110955528) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026805) (lf 127552744914956) (lf 35738222026805) (lf 35738222026805)) (node (lf 108203214782563847118798886) (lf 8781713149551467921500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375385)) (node (node (lf 10551960982613844549654) (lf 1466428) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 15302557900) (lf 8707583863400931000346) (lf 15302557900) (lf 15302557900)) (lf 9298240007368016167116) (lf 3244381))) (node (node (node (lf 10134560903) (lf 136355549151352) (lf 10134560903) (lf 10134560903)) (node (lf 15772016813) (lf 7305604282303086018568) (lf 15772016813) (lf 15772016813)) (node (lf 1794139) (lf 891809488611885104) (lf 1794139) (lf 1794139)) (lf 2040055)) (node (node (lf 10403111059) (lf 8264979113515059462196) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 8781316788803793485836) (lf 1532083) (lf 1532083)) (node (lf 53332690051105) (lf 8781650087062056714310) (lf 53332690051105) (lf 53332690051105)) (lf 9445881518900173848766)) (node (node (lf 102815008776339) (lf 1112485874379390988) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523358271) (lf 8117261028144852451348) (lf 8523358271) (lf 8523358271)) (lf 57731273498665) (lf 3391779)) (node (node (lf 53328528793629) (lf 1153030368271532102) (lf 53328528793629) (lf 53328528793629)) (node (lf 127556839325832) (lf 8707755000186771390490) (lf 127556839325832) (lf 127556839325832)) (lf 140203907735759) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 1080989265095852056) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417357) (lf 8191147077034557440008) (lf 1417357) (lf 1417357)) (node (lf 16846119067) (lf 8191345257408394657840) (lf 16846119067) (lf 16846119067)) (lf 8523833435)) (node (node (lf 117108525670547) (lf 1135039060378615872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466519) (lf 8191075021639542636556) (lf 1466519) (lf 1466519)) (node (lf 140752589668512) (lf 1153042459476590672) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002305)) (node (node (lf 33537051025421) (lf 1112473780288176148) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356260913) (lf 990873288056471572) (lf 35738356260913) (lf 35738356260913)) (lf 132506789388457) (lf 3522869)) (node (node (lf 123705863954577) (lf 129754385449040) (lf 123705863954577) (lf 123705863954577)) (node (lf 15906611405) (lf 8781641055673546145818) (lf 15906611405) (lf 15906611405)) (lf 132507192074417) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 1080987066340999196) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564847) (lf 9127460872) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 655420) (lf 139103322218653) (lf 139103322218653)) (lf 70926889361469)) (node (node (lf 14429659287) (lf 1117024664016584800) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 891789697402585100) (lf 12416622745) (lf 12416622745)) (node (lf 15638241507) (lf 127558247841886) (lf 15638241507) (lf 15638241507)) (lf 3178761)) (node (node (lf 86322065875085) (lf 135800424103968) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119024) (lf 1071938082557263892) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16846282987) (lf 3211591)) (node (node (lf 125356406571176) (lf 16577822828) (lf 125356406571176) (lf 125356406571176)) (node (lf 184724396580942) (lf 891800692518862880) (lf 184724396580942) (lf 184724396580942)) (lf 2056439) (lf 3309953)))) (node (node (node (node (lf 548883) (lf 131953476108340) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 666607515668217864) (lf 12416589993) (lf 12416589993)) (node (lf 134705007206549) (lf 8191345248612301635616) (lf 134705007206549) (lf 134705007206549)) (lf 16712114405)) (node (node (lf 11879587985) (lf 1080969475228434476) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 8781695088973470040072) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862815) (lf 122059079008326) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186097745982)) (node (node (lf 828746454143238280) (lf 98415418146824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860077) (lf 8191345237617185357836) (lf 68723570860077) (lf 68723570860077)) (lf 128108608643271) (lf 3522841)) (node (node (lf 12819112095) (lf 108863664291910) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512300269574) (lf 8560081968405024210970) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298226494919463764140) (lf 3318163))) (node (node (node (lf 1368199) (lf 6198808653873847435288) (lf 1368199) (lf 1368199)) (node (lf 128655344124076) (lf 8707556831907562078216) (lf 128655344124076) (lf 128655344124076)) (node (lf 6241869851) (lf 8781541988576371720240) (lf 6241869851) (lf 6241869851)) (lf 2039929)) (node (node (lf 1220629) (lf 8265006138411358617658) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 7305604284502109274124) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 70925010313297) (lf 9445795924111591833670) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 981871590655615122) (lf 1112497969007476748) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 720657309608706068) (lf 8523341871) (lf 8523341871)) (lf 1621353597059760168) (lf 3440943)) (node (node (lf 53330676293657) (lf 2023504) (lf 53330676293657) (lf 53330676293657)) (node (lf 876635) (lf 990876586591518746) (lf 876635) (lf 876635)) (lf 140203773485231) (lf 3309933))) (node (node (node (lf 900803498022609030) (lf 1080956280014962716) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906250925) (lf 9127297032) (lf 15906250925) (lf 15906250925)) (node (lf 68725718605853) (lf 8707863098672456384560) (lf 68725718605853) (lf 68725718605853)) (lf 16980599003)) (node (node (lf 117110136348821) (lf 9372081002112122585152) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 792710505600253964) (lf 1368215) (lf 1368215)) (node (lf 7181492323) (lf 1153043558988234832) (lf 7181492323) (lf 7181492323)) (lf 141304224555201)) (node (node (lf 33537319477269) (lf 16577101844) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862567457) (lf 108861583835156) (lf 70922862567457) (lf 70922862567457)) (lf 132506789159081) (lf 3391803)) (node (node (lf 106113677861009) (lf 130853897093200) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436465223) (lf 96767761055776) (lf 5436465223) (lf 5436465223)) (lf 141303419314353) (lf 3187075))) (node (node (node (lf 918828892453732493) (lf 1144046257217454108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450033) (lf 1062924286098538504) (lf 1450033) (lf 1450033)) (node (lf 9298167940976811344028) (lf 15838576700) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768237)) (node (node (lf 14429708439) (lf 9372063005305799114848) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 8707754992490189996044) (lf 16711688377) (lf 16711688377)) (node (lf 134706081112293) (lf 129757942218856) (lf 134706081112293) (lf 134706081112293)) (lf 3326217)) (node (node (lf 121506840682645) (lf 16577200160) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027619828400288) (lf 127553281785876) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1941613) (lf 3162443)) (node (node (lf 3154452519) (lf 1071984262045827123) (lf 3154452519) (lf 3154452519)) (node (lf 22549364817) (lf 8707755003485306273824) (lf 22549364817) (lf 22549364817)) (lf 2056419) (lf 131951596077067)))) (node (node (node (node (lf 872488965) (lf 123158725263456) (lf 872488965) (lf 872488965)) (node (lf 15637881001) (lf 8117233999950018412552) (lf 15637881001) (lf 15637881001)) (node (lf 52232641470535) (lf 9445723845626832846880) (lf 52232641470535) (lf 52232641470535)) (lf 16980549845)) (node (node (lf 792721505079361672) (lf 1080980470344876076) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7084346957107568115856) (lf 6493920523659648335884) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8265145767599913156766) (lf 140750776959046) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358985951)) (node (node (lf 85231410240267290920763402) (lf 1044933528968298504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311901) (lf 8707908114877520871436) (lf 68723839311901) (lf 68723839311901)) (lf 131407143526599) (lf 3359007)) (node (node (lf 14966579355) (lf 990900781685899334) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865450695) (lf 990876586591354906) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 13503516619794991923246) (lf 3391845))) (node (node (node (lf 9740061028098481635332) (lf 1080949682676662296) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 7305631303900850290696) (lf 33538393350157) (lf 33538393350157)) (node (lf 14967087323) (lf 1062946276331094064) (lf 14967087323) (lf 14967087323)) (lf 141303956185273)) (node (node (lf 83418980732527781374738436) (lf 9298122889031309770816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 8559982881516640485388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12987084341976450596896) (lf 15570108496) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023611969)) (node (node (lf 1286173) (lf 9395658764) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 8781370836397368541204) (lf 17114341567) (lf 17114341567)) (lf 136904835916005) (lf 3211569)) (node (node (lf 10625756967207516225560) (lf 135804450734160) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925325) (lf 1071941381092147226) (lf 1925325) (lf 1925325)) (lf 9372026984762366017710) (lf 3309935))) (node (node (node (lf 106507) (lf 7896071240443822080028) (lf 106507) (lf 106507)) (node (lf 1360147564766552102) (lf 1071931485487333384) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12839492372788973043740) (lf 8781713125362212110384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816699)) (node (node (lf 954862087250813074) (lf 131956832010342) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 8560081960708442816524) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 1071986461069115472) (lf 15772475619) (lf 15772475619)) (lf 9482770504547611443392)) (node (node (lf 51131384602653) (lf 135800021286938) (lf 51131384602653) (lf 51131384602653)) (node (lf 96718788228421268288241696) (lf 8707754996888236507156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925227) (lf 3277117)) (node (node (lf 8265006124671624773776) (lf 140749501890640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449731143) (lf 8707655924293503942688) (lf 7449731143) (lf 7449731143)) (lf 1153054011731804336) (lf 3416479))) (node (node (node (lf 11745353873) (lf 131954818400286) (lf 11745353873) (lf 11745353873)) (node (lf 35737416605737) (lf 122054918258696) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826911) (lf 1044956066809086012) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 18143619751945) (lf 1144052859924365436) (lf 18143619751945) (lf 18143619751945)) (node (lf 9150449853405299277976) (lf 990868890010124300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1908965) (lf 140753327095916) (lf 1908965) (lf 1908965)) (lf 3260685)) (node (node (lf 8117288054694580748428) (lf 1112497971423395888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295867593) (lf 8781641052375011262484) (lf 14295867593) (lf 14295867593)) (lf 68726792429613) (lf 3178833)) (node (node (lf 15503581351) (lf 630578718649188360) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 990879885126402080) (lf 14295916691) (lf 14295916691)) (lf 1728691) (lf 131956428505155)))) (node (node (node (node (lf 1543577607) (lf 131956428898400) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289417) (lf 8781316786604770230280) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108007568553951430) (lf 8781695102167609573408) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991351)) (node (node (lf 82814444134824463330082835) (lf 9298167914032467279916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 483379) (lf 81373255860236) (lf 483379) (lf 483379)) (node (lf 9371950412022486253726) (lf 8781641079862801956934) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943)) (node (node (lf 85232590957989897410068490) (lf 1112519958971924488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95509714816837451367415836) (lf 693635710502256660) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9076843046387410583718) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 1062958371697426502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442438) (lf 891797393983979546) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203907735787) (lf 3457383))) (node (node (node (lf 1188972293469052932) (lf 1080966175351324696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1351139265865973805) (lf 8707583853505326350344) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 14967070931) (lf 127555160834096) (lf 14967070931) (lf 14967070931)) (lf 1153058410315186360)) (node (node (lf 86321931657363) (lf 9371954901322555981888) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515671) (lf 7305631306099873546252) (lf 1515671) (lf 1515671)) (node (lf 141302345474209) (lf 999920069864292432) (lf 141302345474209) (lf 141302345474209)) (lf 70926620958785)) (node (node (lf 51129505521691) (lf 1044912086343639052) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819226783) (lf 8560081965106489327636) (lf 12819226783) (lf 12819226783)) (lf 132506789404873) (lf 3326257)) (node (node (lf 123705863954589) (lf 135804584968272) (lf 123705863954589) (lf 123705863954589)) (node (lf 128657491869900) (lf 127553684439066) (lf 128657491869900) (lf 128657491869900)) (lf 9372022478413690945710) (lf 3539315))) (node (node (node (lf 1206988890263601156) (lf 1008916278163537948) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 8191246156226359771144) (lf 12819243183) (lf 12819243183)) (node (lf 121510733455517) (lf 1044943972181000252) (lf 121510733455517) (lf 121510733455517)) (lf 68727732019293)) (node (node (lf 5838675991) (lf 1135039061720793172) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 9395732492) (lf 3825541145) (lf 3825541145)) (node (lf 64328745951333) (lf 127558113624156) (lf 64328745951333) (lf 64328745951333)) (lf 3318163)) (node (node (lf 51131384569869) (lf 135800423940128) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197695665) (lf 990873288056635412) (lf 141300197695665) (lf 141300197695665)) (lf 15906726115) (lf 3375425)) (node (node (lf 15369347241) (lf 16577691740) (lf 15369347241) (lf 15369347241)) (node (lf 1695943) (lf 990879885126238240) (lf 1695943) (lf 1695943)) (lf 2023669) (lf 3408255))) (node (node (node (lf 113261375783046) (lf 8264925063722461151272) (lf 113261375783046) (lf 113261375783046)) (node (lf 1369129474381430824) (lf 140746616209416) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 69825364451359) (lf 13288210502) (lf 69825364451359) (lf 69825364451359)) (lf 1153060609606910172)) (node (node (lf 88520954929301) (lf 806225706286743560) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751533025091634) (lf 1071933684510752780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1892455) (lf 8781650099156684619868) (lf 1892455) (lf 1892455)) (lf 3195157)) (node (node (lf 990879889489035404) (lf 11812134960) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125358554317000) (lf 7305631313796454940698) (lf 125358554317000) (lf 125358554317000)) (lf 1639378441399468076) (lf 3293521)) (node (node (lf 31339370061833) (lf 8117197971152999383048) (lf 31339370061833) (lf 31339370061833)) (node (lf 981902380739747986) (lf 1071944679627030560) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121131109) (lf 131951597060120))))))
set_option maxRecDepth 524288 in
private def p25831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12522fac2c50bea14722e4c21500a5045608a87330782172425a8ce48b9327841e083c50e6617241e183d3076600c4601819100fa020c047808b04a629d45818ce119c630ec288823b1a62337a3f1c1911b511cce2e4811507860f4c25784b108960f146068b0d1b3200c41d9819100fa020c047808b04a629fc67c8cf7188a144411d8d3119e5172608a83cf0b9212bc64b4719855607aa330c017007504564f081150cc11c565f78db1157d19861e783d30b9212c4330468f8322065c5bf4661992a0ed41d984a10d32126c0c88be88b930f041e78c8c872704ec6ca809b1ae9061e3da8714822b27841da83b30942045424a8699092e36ec1e0818713c20ed41d984a1022a125434c83d30962338a08acdbb13c20f0c1e983ad075212841db83b507660f0408a84b119c231a4671823d02a61a64030849b0de206040cb87cf1b7a2eea08ac3c113c2106c20e862d1b760f0c1e983ad075612841da83b3022a061c24d86970d3a0e4c6d98cf50cd231c21c9c3c1076631ec4f68d07182a00c403e8083047a023c0458253189a2a1c00b8d3100be341437c83a10f1e0e6c3d7873d03ee143c2bd827b05a217e426d81f9056607aa0c3c3c307a6061c2e48191182904561e084a1076a0ecc34c849b030e17241c9814702290e4e0c881971709061e0c88bdc822b0ea41d683b3076a128434c849b030235dc08a83c107a20f4c1d585c9072608f42be80610cc21be4378878f0f9e1cf4388811b05f6061a2e4c3ad075636c40c88c08830f1a641e0805b0d560edc1d98393047a15f4185818703222f4413485c90b750e4e0c88c12830f0edc1d9827d0502094c0f785bf04ae0e4c39987630fc61a3c45a8863037a05ea070c11b023a038438c81869b7b1c4408d82f904d208ca6ddc3c113c20f141e98b0309420ed41d984b115862c2c0c88db98d32126a6dbc02b07460e6a6d9c3b5076636dc34c8db3093535de3d387af0f9e1e3c38886f91aed36ce1db8191032e30245c181491b5e08d411d8db3179d36de1d98c0b19ea00c40c8807d0116023c53e8c43002e08ec6dacd7900bd27861e189e09b6319a46d84db384c208b26d8c23d02be36be2be8d1500c10d861ad836105a136ae15480149af334542be49e187820f444f08bbd99ba12c460249e187a20f1458283b31b5e36ac018851119ce2ef403f807d04a609841358c3d13c627846748d93047634c453b83a30212013a5dec3d10782023c61e808b14ee0ecc6d78dab006214446738203075a0ea46d881810312005c66e8ce9177a08ec6bc814900be1f4437886e90f9e00ec388800b023136c66d780311b560ecc6d44daf879e36b61e88c8e9b570f441e98cea9a63005c1018d308a2314441d0839a9b5309a404141af81e606bc02981f90501369e32e857c9b4b1b642d486d29b4709a403f4da18f1e1cf26cfc189025d36760c884969b371e043c583e90752114a6cccce5197a128c6764d97878210341c04d9580ae006c0a6805c85e3014402782f10219364e0c6818f05a1342e0f88d0a9b2312c41f74d8f8036018c68a857a9b1b1e3c3d745a7878a01c224ec2f10221126624e83b90931167e2d3859f077d362e07584209abf18a419e8d5e8d4b18a43524d898ca219ea6c3cabb02922f426c2c3e91b071bec3ae87808dd71f043754d818fa21ea26bfc155171935f63ee87da86db0b2c1b64d7b813604626bcc42f02921bcc3898d7780ba001408c4d75823235ce68b86f09ae30fcc2114d5b8f1a1f3c3bb4a21829228820fac1f50a3d35163138d5a8f8717c433e4719856e351438c474782ba2ad2371c6e30e8d1d26314864b0d411b8637080fa8c670adc31987490fba1f0a3e5c6150cf91b8637087ca9adf192c33d4b1f854a0b8c15a47c582762c7a3a1c7430f8935b60a28aa89ad71bcc6b4c7d10e39359e58f8149168d2f0e5e18b1102763042385c7c90e151e7e3dc879e9acb189c30982e90c751eee3eb87088dcb1b943dd85dc9ac71d0c3844d6189a6147a3a1c7d70e85357e32b86a49abb1b943a482b69ab7183431d4b1d82aa2c72386c14902762cca370c6e10e19191632282ff853e0bfa6acc56304591a0e21e812e8cff1a0c2f0867e9a6f18b407383f30841183e313860f1a710bce31382f286df189c69b41138bc217c4209410b82260afc085436b86de0aec1b542f385e6184431e48f3918a23cc35888f49aaf05bc6aac40d08d9354e0c58d51814604ba3d2c17100d50d7e0b6806a86b30d7c1ac82d08dbf1b7c3d24d4f84a20f2c0364d4d85d6088c6a5c2c906cd35261e4817300d518fe177863e9a8f1cbc6a2c7c90e9535063138d409a870f140364d4185e618fa69fc24d00d91cc63dc87309a7b039c0884d3b83ea148269cc2f30c7934de17a863c9a6b07dc269851c9a67183c31c4d3180be34be13d8d2d8de61f4439b4d1380fa01fc028804f01de0cfc1788d129a571bdc694c7b50f11349e2ae83be9a4b040c0684d23887e17e2690c443077d017e02b805e9a3f008c01d4d1d84b201fa10fc21f00a11d963e787648e830ab415b87410fba1d2268dc21900a1224e28088929a3304041684d178f9e1c4268ac7af0f1e1be205fc0bf0029344e31581f505a1344619e86570609343e1f280829a1b0f141c141c985da0724086421d83ea1472105c21d04160b42685c4cb0a0d) (q (ReplayFast.packedGroup 6 0x15f43d387a90f9e1f443888737023609f417c825305fb15a4123822e85f70d2c1e883d3075a0ea4657899f133612d40da871d0e461f443c787130eaa1cf43f3811b02320c8413e82810d860bec17e809b013a07bc0ff86930f56176a397c3d31bca05b40c08197104a36a41a58dbf144e04f43974a27879a0eac5d38a270afa009404287a900fe1f441298dfb8e6e09f2397c3cd07561cbc2be8a61004a02146d14df78f9e1cd2397c34b07a60eb41d487a70f521eb43e787d10f6a1c4438e87370eae046c08c81b104fa0a0419082fb013602740f782d504ae03ec385c70b0e5d36fe0b6818107a637946df8de182a604f45574dbf875a0eac6df8aaf1b5e2e9a6dfc3ab1b7e0eb41d48dcf9b8e1e9a6d4c16d030220941e683ad075236a451b868f004a09a403f8085157e16960a38d7681eb209434c80f51b9e0d2c1e98de5079a0eac6f0857d193a2c842d287371be31f443c24de18ad238126e7c16d030220941d683a91b521a3c5f587a70296371e3e787111b83046c39dc2691b9503d60b6819713460f4c6f28181104a1a641e683ad07560ea407a857d1b522e9c1a5813d16421cdc39d87d10f6a1c4c3aa872102320c840d8809901360aac0798b571b7b05cc0684b2184fa0a04129820319521d2e2e287458ad216ea07ac3c90d320f3421b84b9092a18b40cd819703021e9c3d487ad0f9e1f443da871d0e6e1d5c609834b04fa0a040f781ff01ea04dc09e814f08da26a459040f583620c7419080f701ea0a7c19485db0f921cbc12b45db8e961d1415b85db055d304e388862d086e066c0c083ad07521a3c1348dcb023e046c04d8137165a11b44d4c4070845268e01a83d31bca20941d68c130fa21cdc4d18bef15de0d2c0a9827d00c2094c37c878f0eb237324d1c3ab0afa374c3d68abf155e1ed41a5813d121b1d5c416c2691b9920961e98c948fc3136c1c345a58752380a0b6c3d31bca373c1e883cd075605b462e8c6518c2318c4c28dbd0afa379c3d68c5b0f6a1e243f08bdb1ba212f4526849b0932374c21f85a515b91f861e88c5d075212c422a8137027e05445c98dc3168505b61e98de51b9e0f441e683ad075637046e8816d14c2297c531890d14ca37ac25e869914ba126c24c8db1087e27e42d2c08700fa00b4211416d9b820f4c6f283d1079a16940b68ca5194e374c57680870f3b09a404045a587a60f446f28dcf1bee09bc1e683ab196232bc4d4867f1be215f404387a9010220a43e882530bb216942d487370a462094416827d04f607c428583270d221e743d5c7c90fc105b61e983d11bca373c6e08df7079a12f46e3808700fa0204017802d04a609a41d683ab0752269465689a306c215f40ec81d70f4e1ea43d580f3026e05b40b187cf0fa21f045ac8ba90e221cdc380809b003202d413e83070239371e1e983cd1b8e37843e886990dd2126c24c83b5077a110c3168dfb15de005c6fec269010616ec00e85c50076080c6544dfb879a0eac1d4857d1ba61eb45758aaf0f6a052c3c48457080209a404185bb0b7e00bc2e28d61070d37de1e68dbb1bc237c46f38ca51ba62bb26f8ccaf1ba62bca6f0ccad1ba62bc26e0c3d31bca373c1e883cd07560ea46f8805b1bbe37046f08a611bd615f46fd8a5c9b8336b45f483d31bca373c1d583a91bee37042be87ad0f6a1e246fe8e03194137f61d583d31bca37042be8dfd079a380434c849b077a38126e0cc9d09623702702c34b079a0ea43d487ad0fa21ed439b878904fa0a0412982030b76171464d8e0389623772700c3d31bca0eac2508dc10afa37fe3d487d11bb537066e08c9c9bfb0f4c1d583a9195a327c2be8dfb8962055c3d68d2908a937de5f483d31bca373c6f883cd079210dc6fb8cb11bf315a41df4df7879a10dc45a834b075637a434c869d195a268c2be87a90f5a1f443da87370eae09f4140825303f2020c017802d05a237d415582b10642053c5ac4df5848e07926f9c437093537c613783cd17da0d2c6e387d10e6e09f41298def8102020c6f6c025012d371e1d587a90afa371a6f5ca5f14c629946f3c4370d32379a5f6c3d107a60f341d683ab17e62fb45f887150d322fac6f4c4371bcf12e424d4de5846a37946f18c629bcb08d411c8cad1bc709a42b4822c9bc32afc51b8ddf804a021403e4ddd82ae11526edc77907dd373e6e783ab192615f43d487d10e6e0f346ed80870102094c13e834d18b137561e28dd49bb70eac649857d0f521f443bc8be91bb312d41f74dd589ee0e0a6e7c3ab192615f43d7878f0df21ea43e88737079a0eb46ea8dcf1ba227e452689e100c236c40a3801b026e29745138a111baf028c3414dd1804a022c03e4dcf9ba200946e780829bab324c5748dd3802e27826e8c26f012e02046e7c25304fa0d341a88bda9b9b0c746e5c2f91b9315a41194dc795de0f341d686f318260184012815300fa022c5f74dc582a601826e0cc6107a232946e08137029605745d38b571b87028c221812e9b830ea422a87890f6a1df41f74dbf8afa324a448c4671122019440a4dbd98ca1a646314d99875632946cc8c5c9b770f246d9c0870f4936a61d58bef17b6366611c857c99f3126c45c8cf78b3e1752609c6f30f520eac2be8a6115de303600b805e93db36843bf49e1875636d245ac62d0c52127a431c4a1022a11c2399c62d0c52) (ReplayFast.packedGroup 6 0x3d62d280f5079a0f4c1e8840f0e461c54431865d010e0644040807d005e00b44cb8669134226746568725195d265e0c889971332327c650872586c209b425e86990da6076417a82d08e4732643348ca48e2b03d4207886307a637942d283cd0e4a060438a8bef193a32b4657834b0962055c34c82690d1e269c3918a610f1e1cf459049a7804a021403f472581ea103c43183d31bca16941e68ddf0e2a2fbc64e8cad195e29841a586990e4a32a42e283cd0e8b09a43a2472584060a044f68d908e2b19a4646440f8b4a36ec2078dac8e071e04376c75d0e49103e1e98de50b4a03d432e86ed0302065c0cd840f0cca32b41348de0881f10dc1e483cd0e2a27e45f989a713562eac1a5813d0e062d6c0b98473081e101c532c7ab077d1c0e63087110f9e1cd438d8281036207e407980f70e0629924fcc43709721a6423584950f7718b46b847ab8ace15942fc4715886e0f246588bf1175212e41a5813d08e205cc5ac8c610e221f3c39a871b050206c40fc80f301ee298c381c025010a0132376c0f50cba16941e98de50dda199465684370e051bb621b86ed0e070f241e68df88ddb0f341e983d11bbe37ac21b83c919622fc425c834b08e211ac09b817302d610045ac8ba901ee026c00c80b70e021c0c3e087b50e721bb413e82530106007401c45a581ea0f341d683ab133616943d587bb07a60f4438a8b7f10c6380c55f81910d3229646e883bd13f2005c02f86f30fa21ba45758db11bf92bae1e68269010616ec00e85c51c12326a55fc3ad0756381252cc1911b71218e332866719391eee643866919011c5607a85a50f56266c13783cd075a0ea41e98b7f0e2a0d2c0a9816d0df21bc4379878f0f9e1f4439e87110e3a09f41298dad1bde06040cb868f09622d4c5d047ab95de19a45754715875a0eac38a8bea8d1f0d2c0da45a5933603d434783c110c61eec6d68c8715ce199464584bf0cba0f341d58abf087a2e7c0a385a50df21bc4379878f0f9e1f443d787110dd215ec13484db0f5606046308b4d02de103423a47ab897e263c4c88dd10106296400e802f005a005c1c3836108be1eac0ea4abf8cba0eb41d4847108d604dc0b7816508022afa431c99b0cba0eb41d48437097611c4235813702de0594200886315ce2afe5a68abf173d218e1e9899b075a0ea4431866515de2d5c5d38abf80c2006c04d86f10dea1f3c3e087110e022afa431c3cd0322374421b8477075a0ea44318deb00c2005c37886f50f9e1f04388870117da379c5ad8af317552fb61d683a916b22ea4579c09b157f047418680ba93470d8416886370db1218e5798db915e10c661db81eb055636fc18c468f8d1e320a37dc2e306c91a3e63f8c93078203d433286fb13460f4c21b899b01ea19741e6868f157e0d2c0b686f90de61e3c3e8873d0e3a09f412980810302065c0da84a110c611ac20681748df703d433283d3086e0f044cd865d04de0f341d58097004a1a3c1a58abf02da1be437d878f0eba1ebc39e87810af609f426d8253070e020c206819702ea218c1f74abf886e24bc5798af10972379c34c847108d6065c0cd8495135205d2347c3d3086e0f345f68abf17e62fc434785a509721a6437884950f9e304a707c1eb1c1b0ac41684ca784fa06d412981810105320e6d68c7e8f771eec64483d919051eee1e983d1194d1e0e3dd87829adf10dc6f38d6f0935382e2208567077d3826101803a9c0f110c0984db9897a36e2702cca51b623262701c3ad07562bcc6578db1194127e61d683ab13f229846d88a5c9c0318343404d578782355a6ffc0f3006d378665685691b8f091c1164dc58fa21ed42b487370eae09f418e82531b7f0be41194da982ce028c0684c6582c6319403547558e6e1f443aa42ed85da0d926ccc2eb06cd35ee1d683a90f4e1ebc3e7878f0e221be408c800500c531961da812e98c30eb41d48d7a98bb040c0274bdb84a60d1413e4ba380c2371c3784b7f875a0eac6568af11b62327a07ac0f518fd2a6e54d857c96a7372c08d4b2d8802115a54dc7a90f5a1f443da87370eae09f418e825305f2091c1154a27832e375a4d1c9a3032e37845bf8147157d268e09b89a3157e37840a784431aa22a6a4d1c13702a6057c0a3815917d62dfc6eb8b2c933f1ed43ab499b847208dc57748258eba1bea3d5c0f3007116961d6814700c105b61d68dc481eb05b40c083d107a60eb41d480f5032206246538c5d1b322e8c3d387cf0e221eac2d28aec8f570eb41d480870e76046c0a58143193235245a9472f84d2372207ac16d03020f4c6f283d1075603d462e8c6117b6065c0cd857d17261e9c3d487ad0f9e1f443da87110e3a1e243d58a4d104a2b74042872f026e04fc03583c918b520961d683a9027635da3d5c3ab0afa1eb43da87890f521f443bc871d0f4e1f3c388898507a6318c1e88c5d079a374c56e872f027e04e462d8b430e423764632472f930a0f4c63183d118ba0f341d683a90232026c5a1872f18b61c8463284b506a206d2390c6990e411cbe1d484b108a91c8621b83c902e612e423689a9092903d607a8dac8d27091c03842fb8b8a1a542dd40f582da06041e98de50756065c412872f134603d45f482fb027a2e9c5d5857d096a37fa17dc34b07560bec5d38bab0afa12d43d681b50bb71ed439042fb86960eb41d583a905f6))) (q (ReplayFast.packedGroup 6 0x1c4438e87570f121be459680d4863726d44d88af710ea2eba0b6c0f5079e0f5c04e816d04de0f341348dee834f054c0ab8af682db0eb41d58cc51b622bfa099c3ad07562ff45fb8db11581027604e816d098e03d41e78cb901ea02740b6855109420f3c099813d034e065c5d641a7829e04f409b8239069610dc07a83d7079e0f341d588b5053e0e2c332857d0f521eb43e887b50e6e1f943ab86c30d0a127c0d386c50d0602ac0538422834f069c155873b06350e2e5b48dd717710a7e5db8dd716cd04ce07a809d026605b4137836b0aa20d2c21b83c907ae0f3c1e6829f0b421234233885b10ae0efc1c5859d10b1119e1e483cf079a119c65e8665118e22dc1df838b0b3a230a2d0c34b086e09bc1b583c9116a16a442d83bf19ee16842b3849f010600b421185e507e619ec23945a984720d2c65e8665112115461e78bf4834f09f41298083002600b44d480d882db03d404e83d5079e12e465a41338942069c25c83cf04de0f34338834b0aa22bf411b8153026605b22a8c3cf07ae12840d384b90ce20d2c13783cd075608e42a88181032e2754332857d0f521ebc3e8878f0e3a1be40b6868f0b4b04f4558455186d637bc2a8813702a604f40a78ab11bae2a722a8c269053f336c2ea866510b6119c46341a787aa0f3c13783cd15f2332c5fc823b02a60d2c5f581338df21bcc3c787d10e7a1c7413e81b504a606046f7409d81ea169414f83c907aa0f3c1d5809d199e332c5fc8665069a08e42be87ad0f6a1d5c0d38137027a053c5d38bb116c210f4051846d0266185c6c441a787aa0f5c1e7882d1999027614f826f06d60f5c1e7809d19ae2ff41a581a7065308d46f141a7879e0f5c66b843707920f341d683a9034e06040cb8bb5027a0ca432e873b063a046c68b875286530f3c1eb8cd71396271c1e483cd132d069e24d81a70b5e0efa04ec437053e0f24137836b079e0f341d58239013a0d2c194857d0f521eb43e887b50e6e1d5c2d481970aa204dc6aa86c48aa30f3c2a845ab87ae0f3c5db8c6116cd15461a583c904de0f342a885d50d8e05cc42e846d077e185c2b3867a8aa3154440945a984de2bac0d3c49b010233e467b81a68aa32fb4447432987920f5c1e783cd0cba19944ed8cdb13ae265a04ec239086e0a7c137836b07ae0f3c1e683ab18022ffc332834d0afa1e9c3d487ad0f9e1f443da87110e6e1f943ab83290302065c5c083cf12ca0f24140827d013a04dc0a1846d081a2cba194c4370792377c24d8a390d0a1b04317843709360a040fc820317f60efc2cf85ab118e154430a8d6e853f0a7c1ea83cf07562be46678ccb047619946bc8bea853f0f5c1e7826f079a10dc338834b053e0b564e289c915fa08dc0b686f90f1e1cf413e82531bde06040cb887517690a7e1a583d7079e0eac11c85a90302065c4ea86650afa1e9c3d487ad0f5e1f3c3e887b50f1e1c4439b87570df205b4140827d12662ac409e809d83de0f5c1d683a9063a0c8414f82d50652046404e886293ab2c044ec89d510ea2ee22d4c239069609bc1eb83cf079a0eac6f7849b04a616a4332857d0f521f446fd45a999b6275c2d48abe8ce30eac5fe8c01158208e4332857d0f5e1e3c37c8671026e051c0ac8b81144e2cba338c3ad00c1169607a83d707aa0f3c1e685a5138a271c66589c919ae2ff46f38181033a065c5da887515fa0f244fc867112cf0c143974875827a0d2c1d683a9046e05b437c86f10de61e3c3e787d10e7a1c4438e827d0502046408d81b103de0ca404e82df10c70adc6a382568b4b03d45d08b5b0b4a2dfa390c7230bf116961d582390afa1eb43da87570f521f4439b871d0f4e1f3c38883d7079e0f3421b886312ce169434c8de7092a065c0cd862d0e421b1e362834b04fa094c6e646c5827a053c59145a586960f341d683a904fa094c4d38a710d8a06040cb8bb7027a169408c832103622d9c04c82ab01e636f2362cde901021b1436388b9034f21d444781a717db019442d496787ae0f3c1e6896717fe379c0c0819703362e043908b2f028631825adc3ab04722e842be87af0f1e1be407a8b5b17d70f541e78af902da2fe25adc0f504720eac5d0857d0f5e1e3c37c8beb0f521f4439b83cf079a2d6c6f38671030206740cb8bed069605b413e893104a60c146e440d5875a0ea40b68ab1027a318408c832103622a7404c82ab01e603525f6cac11702051c6bd4beb87ae0f3c5ff816d15fd2d6e07a83d7079e0f045ad4bab89b615ea5d3c137027a11c421e8bb090c70f2411c83d7079e0f3421b89f908e211ac5ff813702e605ac1a58b67176e10dc1eb83cf079a2e9c53885a5030210144314ba7879a377c4d3818104a6318413e8df70e212e8607a83c10cba0f5c1e78b5b16ff0f541e78cb496b70f344fc8cba8da31a643684b5788a62d4e6f887789643065c6e14af38f521f443bc46d18daa1b441778365033a09b424d83bd0b752bae129827c93f3379c0cd89f8957f09a42b482331bde16ec0cb8d1081eb03d462c46ff8782265a01fc7d10dfd00f601f8001007929861658364932f265c23549ab881610143d549a186861a924ccc6f70bb606e24cbc40b080a2992431c8b5092e108c07588b5092e108c07880148e4b1f0438047238ad60efa38ac56d0ad617e207ac0f518fd169607b8c610362103e38887cf0e35) (q (ReplayFast.packedGroup 6 0x69c099819103122ec46dd814b197d069e04e80e101ea0f5c1ea83cf075a0eac1d48133030206440c48ccd19962ec46dd8329197e19a46e7857c82670274070808701ea0f5c1e783cd010209a465d40e1813a03d41ea83cf034e03840c0819103122ec41948af9028e0eb41d48ba281c303d404e81a707aa0f3c1e68dd101c204dc14f813313f6051c0ac8a291bae284a14fc29f197e057c57c429f826e0a7c57b814b02ba2ac46e18a9c853f04dc0a3815902be0c6a099c133026e0a7c57c814702b22ec46eb8b60853f0b541e684bb086e379c24d82b3053d0b5609b8afd028e05645da8dd716c90ace19483cd075619942be8dd30f620acc3ae873e856724c409b832904fa094c0418013025e3444397429f826e2c040a38159071504ce1e68dd1069a04cc4fd8a6b14e6057c6f38a6882670c5c1a68329079a0a7c09982b31ba6057c66142b395ee2c040a58a5908862ac214fcaf91ba6332a099c3cd1bce2c046e98cd881c30f3404e8dd101ea0f3c0d3832907aa0eb41d580e113f629ac53781331b6229a2099c3cd1ba20eb41d58de714e619946d740e181c203d41e7809d034e0ca41ea8133053e32fc57c8ccb0cd2374a14fc0f5013a038409983cf034e0ca41e683ad053e271c4e58cc315fa018437c878f0e7a1d6413e8253010600bc0168dcd0cce33641b082d4853f03d404e80e10266069c19483ab05660f3c19483cd0cca19a416a89b3198e0d6c52c84430882259a099c3cf034e0ca41ea83cd075a04cc57c89bb137e332c6e980610cba199437c8ccf0f1e12fc39e827d0502094c1018083199200bc01685c506c21b5434d89a282670f3c0d38329079a0eb425d84371bce22d409989c715fa018437c878f0e7a1d6413e8253053e3732099c329075604cc159c57d0f5237143d64133879e0f3432e866513ae1bfa070c3cd013a374407a83cf034e0ca41d683ab056603844fd8a691b6229ba070c0f5013a069c1e78329079a374415983d5075a0eac09980f5013a069c1e78329079a3744159834706920d341a281a107aa0eb41d482d5063227144e48afd19b2005c52c806108861bc43798bb50f9e1f4439d87110dd203840fd8d1e8633027407a83cf079a0eac1d4857d0f521eb43e887b50f461e246e98af708ae100458084bd0d3229641da844106321a0430a838686331b5436985c50c5e2bec10187e10a650b561e783ad0cba0c643348afd19b2005c25e869900c21b5437985c50fa20b546684319879e0eb457b8cc7002e12f434c80610daa1bcc2e287d119820b56374816c85670d341ea83cf079a0acc5358de714e50ace1a38349069a0d141ea83cf075a0acc57c8ccb199e374c00b84bf00c2197418586f10de61bd43e787d10f821c44374870105aa2ec40b2843d08de1a0c0ea84010132028c07980b716c10b561e783d5137a26e401181a1075a0ea4070811d03f6026c01b82d516c10ace1a683cf079a12ec21b8de7116a336458089d71ba60a7e32e86fe834f0f5c1ea83cf075a0eac66b8aff199a06446d88cc5034e04dc0a38159053d069e1d583cf07ae335c11c8aff079a0f5466681911ba229c400b805f0df21e3c3d7857b09b61bd43e087010de61f4437486f10f9e1c443ac873d1ba6199466d83ad1b6233146f486970d3a10dc25d84970cba274c4e781a704fa0a0412981f9010600bc01681eb06320b44159846b0e460bf61f985f8834f0f541eb83cf199a12ec01189cd13a206841d683a9068a0d2418583470626069c070811d03f6026c01b8b6705ab03cc0b781d4834f2edc0b2868303aa0a7c04c80f30169027607a809d01a905b61018d1e81ab0f3c633409d81ea0f5c1ea83cf0756027406a8cbf199a332c5fc866902ae08e41a582d481ab03d406a83cf1971046e34c874a81ab035404e80f502da069c1e78197023604f40ab8bae8237069c0cb8181069608e41e783ab08ce046c2be87ad0f6a1d5c18e82f904d20bf208dc34b047209bc1e683ad075219743328669198e2ebc39d811b0e221f3c39a871b096e33042e286d1094206d225bc3cd04fa0a041298203134e29a2233c34b04720f5c1e783ad07560ea46628bb70cd215f43d387a90f5a1f3c3e887b50e221c743ab87890b560464190845701320aac20080d701e606c20d3c3cf034e04dc09e814f02ae0c6e5d78dc316bd069e1a5823907ae0f3c1d581a7069608e41d58cc50cd22a6a0d3c1a705ab15f43d687b51219069e33483cf196505b611c809d01ea0f5c1e783ad07560ea45fb8bff0cd215f43d387a90f5a1f3c3e887b50e221ba43ab878902da06040cb8b81029637020b6c0f5079e0f5c5ff809d17ee069c0b6882c834f04dc0a5815d1702370c597416d81ea0f3c1eb8bff069a300434c83470692259404e8bf701aa0f541e683a908ae115420084a109360ef4221844102da12dc3c987910f921f743e387db0d2221cc43786c90d0221c42fd863082db0f3c5c0834706920f346ef8a3900460f5c5ff896112ca0f541d683a902f205b418f80e1023a0aac0fd8099000a37fc06b416d85f209a411780650101035604e80f507aa0f3c1d683ab01aa04ce65f8af91b62332a06ac0f5079e0274099834b07ae09bc1e682d501ea0f3c04e8133034e0d2c1eb83ab075208e40b68181032e05ec18d86690afa1e9c3d487ad0f5e1f3c3e887b50f1e) (ReplayFast.packedGroup 6 0x6441f18dd09a8f022c1f285f51b26374269dc08b1a73009469ac3e51b45228628088a09a6713fc1cf438d87ae14041c64d218ac234762af85f89a230f1c68847af89f6093c3d74d1984ce020a689c3c3077d34462c5858f0cee175a685c2450b1532761e18c9c99f3143c26c4cf7814a0ffa66dc24903d133660c48082999b0f0c27584f906f61cf42398581077d0a6e04789a904c217d40c7818d1b26082c1ae829a999709a43074a5983122962657ccaf02d932b6656805c99631b0402e4caf8d823032656c6f50dd600e22e6c563048a1732654c3e51bbd2e061248b80994b0f1c33b858699430f0c1d18c9d89f60e0a64cc2e50569320e1c38c1385ca187415a4bff89f60e1a3cfc6d90dae192c354478d80fe06ec041474d89a61472270c4e10f1a1d3215bc79f056d2fce03e802d05a12fc61f9842097df15742e0858a97db09643074b81878613ec1c38563174207b40f482e517012fae0848d18976f209402e4bb18eca0e425d3c33905652e8e092823097430f0c27c858f0c2e0e1a5c0c0cf05692dfe30b867c8dcf1d9437345cd87861734278858a96fb163c234838696d31a6424a4b678136051408c4b658cb60c12076c0e901da00525b0c6630afd2d6e1f08d20965b0acc3804aff8cc615f2575cd3707312afe1e2806a9553090c6a14a9b8292018252cc1611aa1289e1ef803104a6020a4fcc4090bf1276e28b84d893b315f41d7845493af05843f349d589da13f42fc479788861e5a4e9c6990da90406080820893a300ac1d18050939b345c21789cd0231273e68b842f023a273600786fc939314041c849c78b2e1edc3b549c5802e01724dfc3c1081a0e1a4dec3a11b2d26ee21a87b8937308ec606410581fe041416849b587ba0e62274c4e91363143426c49a9811e09841f2808092670f7c0188da291870f7c01880828fcf028c0694511887210ec27685f8843700c428842098412086c16847dd87be00c403e47d787820e0a3eac02b00291f4612c80828f9f0f846b747c1804a344a18cc5e706310e4e02c83928f7f01646bb47bd80ae363a3dcc01b11851e261e787888f330f3c1f54567848224ca1d6c3e507590bee2b382fa8f2f0f846dc478f87ca29623b1c6231a151c360a0870c8a13188c284450b8c46142a283c6230a0d18c630f86308d1b1884346468b8c421a2a08fc059023d045e02c8116823b016408e438d86e20e321c8c37107211d7629288d88233016408c42ad853a0ab2157c29d055d0e3e1b8838e80bb015c02e406180ae0182031c05700c51d161f287448b570f8c2d5451187ba14420edc76303b51d463b187508e1f1d8c387475b8eba1d6a382c75d0e091c9e3e8872680231f44008478d8f721e62395c7b90e551b763eb86dc8eeb1f5c3ea47738fae1e5a3a7c7d70e9d027e3ee809e8e2f1f7438b47718f1e1f9a3acc78f0eb11da63e087688dfb1f3c37e46db8f9e1b6a3b7c7cf0f1917763df85dc8e9b1ef42ee43b18eea0ec2394c77307611c9e3b883b08dfb1dbc1d842b78e9a0ada0edc72903b51b7639381da813f1bf404f40118dba004236dc6db002107d631581f493470fec6c549978c5635824b3c6271a6518fe313863e92cb189c69c49618c5634d23a5c62b1a751a8631486a08d5318a435446a38c521a8a31ec6270c7918ee313863a8c73189c31c46a78c521a9a056c2a901590ad615282b48a3f18ac28f451b8c56146a10ec62b04391476315851c8a4318ac290441f8c5a107a210c62d0841109631684248beb0f943a545ed8bda17d2307c2491ab115262a4860e9267023c12c818901020eec116490d811e00c41ef8d1c9187015c0a0809b1aea018a45bc24104592246168810510eb0ac40684873842607a2438c3c1081613f41c3486387ba0efa39ec43b0e79216618185f88f6f1e3c3db4857887610e4416c4e709ea17e240ac3c10fcb0e9c1c147e184820964115822d077615b418280808fb71a1c2cc47c987c610dc25d8d9c8f8f156412985968f6b194411847a9804e1ea23d7c21103d11e2602b87888f2702443c947a980520b423d2c5590b311e8e280852c8f13005c3c446ef8eba1bba3c4c78907d51e4e1e087a48f23059434147898ef21a6c02e47858c2a19ea3abc66908a91d4e0118660842f085c168474b805e09ac03f473f87ea112239ec4390bf11cee68887448443088416845a58e76054c2d2473b9582051c5c047358daa380436b47138fa21c4a38dc2471bc51c46388814b02ae2e02388cbf7027a2eba380c56b04651bce0dc86d19ad21e122d5c443032e16aa364c6c7157a2ab409f8ae08d8f1b1c09d8155172d1b1e5ef814916f91b16101803c8d831ba434dc7d10de51a5e1a8866310291a4626d838282db005c0b6468186a231ca338c5bb046617ee1538d108b5704bc2d4c01300f9168632a86a48b3b19a42be4551802e080c02f85339a5a0a0225bc227077d119e696827c8847099c16843cd804a01321d6c69b04da16ea182c2a706760c121adc35b02a604f40ab8ab4871709a4687435b86b6057c0a58aa886b72b140a38b848693199c67043478cd2205218dc33f0676372218cc5ef0ace147c2df42d589661152159c2a706090a7e316842281eb0d2c13e40d58ada17e204ec0f5013a03520d3c2471a8504ce1a6831c81c3091c118409d813a03d41ea83cf01c2)))) (q (q (ReplayFast.packedGroup 6 0x5045984eed964a05345c14eeb8dd600da632c18902c631940358013076601f2774c27d1a5a018a773c2811a5a0182361c34d0cce1b0a772c15500c13b8e13485909dc3128424d4edf84f60b6c13e407182d601c276ec23702be018276dc04f0a9e01326aec01f1ab93b6601880149daf1eac7324ecf869a3b3a768c0231da21e6276ac5690b7d166e018877f0b361edc1d7859496a72d4c22a4e359c6a0f9a107c5f5041d271e1eb89c71d593b4e269851a9da338c401d4d1f8f3238c43a946e78046347c37389c89a5f34bc0304ecf8cce0c723dcc42f0f713b360ab868e9d97052408c4d2b9a560182764c3e300f93b1e6c28e7a8b370f7c3bf87770f6e1dbc242848103021054041839f04a613fc2cd41bf839a06fc3ee4ec58106071c03f4ec389460f441f64ec187d604541f74ebf8cd215646bc4ebd83e2142626585089d770f4c1f64089811201b412c8dfe9d730d2c1404eb7885e04fc08c4eb582ae129c21487569d67054c0314eb195e615ea757c3a507053ab601183909d5719742bc4ea98476017a1b0c4eb09f21cf423541d980fa0764016802f06c12ede07784208f1711545db878a9d4f021c752c1910fb93a0674080609d470e841c14e6985ae39a2750c2d90c613a7e1e283809d3b006c02e8e9b9b061e6274cc159029a2f8a6ccc2931b31390672080389abb00846ae4e8f9b0a0172319c52b03f618ca746c03107be0e623a1c743055d38b671683ea9cdf0a3c1b54e1787820e1a4d8c24700d91cc61e0837e82e30f240b8806e8a3f18043184513853e385c21040c38186005208ec09b00363a3c08e41d58e621d82020c04103a909966e485fb0b7d0756087843908760ed41c389d504d23a32020c45d008210ec21e8e6f0e5d043e153872e81ff05bc20680d88083075431382f50a3e010407f863d0b8a043c1de8269075a372415382d0821f0ef41dc851304ca16e2020c51f03aa0bd431e85c50c4e0ef41dc80410a6e09a42dc4041856a0ef44d8873d05520b1c020810e8a3f10ec21e83bd076a0ee433a86110a3e11ba020c015008207aa74bc1870ef93a5634d877907d539be2fd8e6f0da507561dc83b5077a10f421d81d50a3f05bc28f4e93849208c272ec0eb00291cee210839e8a3f09a43c68e5d006200940178dc9054e17ec159873b0b7e0aec2e289970a3e088c0f585e305693a4628b839e9d1f061c37b80629d1b0ef41dc862b0c5216fa745c66d0eea1f7a3ecc04903d51b8e37187d89d1318ac31485b49c4736847114e1181b6034c1528e109caf221446a852b11b1075621d843d04d2395c0ea8e6f0e5d3a1e2ac83d30df93a1635584c8890f060420a84869d0708ec2be4e819a56114a23ac42907a21c9a237c46f076a11d273fc13b047601826bccd7900c51f061d187c096cf10bc5b34e7d87ca37423adc75b0f1539ee00d815b00b90e3e011838e8b230f944d345898b120edc2c8464f8c9a193c1df4e7984da063c0404e7787820efa73ac54905e60e12739c6d70daa18344b24e718ad222da737c331056539b601883df00fd39ae32882b30672183a734c0b301f1356e1e883e71ab61202733c64b0d49399621b83e1077d398e27b88729cc30fac1d5857a9cbf0f4c1f5472986e21ca272ec2590ad20f944d483bf0312395a72dc0231cb3394c4e44e5796ca372272ac6df0ed51f862b387e09ca738b43cc4e51895e0f9a3d3c65d08d5171e37e87a70af90a6e2e3829a9c9f059421e846c9c9b0ef42364e4b82e601c26bbc0191aed392620889f89c8f390c722cd831c65390e00b815500b9390671883e896d30f845b443b1876234a42284d5382c2354a68ec5910b16193468e4e3f89e226fa5f7c4f117dd38f61f1819100f938ee2b0855f081638e620285f89c6f1e6471ac6fd0eed38ce25883e88e5327242ac87289c631bbc3c04cb18046005c6584e2f89f62052716c7690ef538ae6c1805c9c532d4c22c4e2787c6125a712ccf70f55388e3bf83ea9c43005c70fc7991c3b360c02f435d885e1c9a14bc1911351083e04789a904c2364c1ae820f052d386e00d805e9c33134c00a839d07360f6c4d145c9820e172270bc3db073538560f180da9c27085410280151c2302841684e0587423752701c3a71a19380632882b2818b005406281ec8337066c03e4dff876e08b26e7c4411b9d37f6220843f1bc11ca63b487289ae30e946b84dfb874e365a6fbc3dd14c91f061ef802b07361f041cc4def879205ac0354deb9bd602da30bc47108da185c32685f89bd7002c01c4657813636b219ec657067a1a8a6f4c3e3032e377a6f3c3f30825111622384451bc137961e28d3e9bc313ac27c85f89ba7008c00c89c90dce35da6e7c56d077d34fe0448d3e9b9b13dc0f54093812634fa6e2c3a31b2d370e2ac857a844308341104dc187b21bf26dfc2e7056909ae135826d05a136f60c082f9022d108e13184229b730fec14f487b84ea21ea6d7c0a5002935ee06c81931af51d4605283ff88360ffa2eec7510bb936b60c18da3886a0462658c14d196235da6cec02d005e0b426c7c9d5070d27261eb89c89b1734841df440f881e06ca3f3c1690fcd362627d89be81cb0e8c20680d301b203946bdc2e7022135de07b803896b715a45ad4d758796092c0384d71878613c41c14d6f846a07a26b4c0a30029358632883049aab) (q (ReplayFast.packedGroup 6 0x3d5631086230b291c060b48f5481ab08cc38080d49f97050402e4fc9847a30927e3c3d31c393f1604e838e9e2b129c78a4d1b804a022c68d4fc3846e08ec6374fc19f7a38726a3c025011604246a34fbf82d22c827dec23718dd36f64618dbd04553ee604b89329f0302847c0446f82de11ba0b2cfb916c504c60b2843d0261047621a811c9f772d8c66489bb17653cee1ea8f3a9f7332145fd8cb114d91b9e10186e69f6f0d440dc4fb583ee14827d9c13b1b593ec60cb83049e4f0f4c7934faf8ada08b22a0c5410ba52f8e0a3813b17c53eb61ec8f3a9f570f8c0c880829e5310540c08f289f530ac406d4fa795e60f9a7d2cc49185614046264fa3847219a42bf4221810e09a4798405584422fac02a4fa18a0214ba42cc5590b3a2b7a2b2c56510b1099613482649f3f064413488c29f371ddc3b2838f1f362c127cec669029611527cdc4150f911f8e1f187e28f2306243c84f3787ee0052084c1091e6d3e662a78f729f2f0d3460046f3894e3ad40ab86f29f2b03dc5ae4f939aee2d727c8c55907ae1bf2393c55907ae1c9a7c7cf7500753e3638a8dc68b8f08e433485c69f170cdc353475b8eb60c827c4c3d318853e1e3bc8d909daf19d476b4f85896230ea7c1c519073d3e06051819e9eff3644670448587ca09a43a28485010534f64d180d901a60b9c69e4da79c963dc411a8da69d7308e475c4f359e6a230a7b4c0591ed13df61e98a7c9ef708e43348f798ab215f27bbc2391d723dd60fc8f73848e07a24ecc2390cd2055c4ec42fb85f617e27b8c3c902e611ca7b7c48d098d3cf602c8f3c9e0f08e47834f6d83f207a27b5c3e50c5218ac43ac2691da9041e08388749ed310bc7434f679b1a15fa053c0a700293d9615281ea988f12c4623487f87d627b413d4277804a0e2a102c215040a0b42139c27704e621fa07ac23901e92ec63bb80011761108e00a80a10845049e03f83bb07c60054119807b01d303a4093468f83061a3a3d2c6850f493d8e2558bbc9ec309f4513c181144d1a3e09e868e9b7f09b4461419382d2375c05180d9032606546df4c7587be31d27afc6990e89167611c859c9ebb268c00a4f59885e3d627adc5c50e89171e2ac85c69eb304fc2294071879201c27abc26d033a343a770c059085e38cc10bce870eed081e10382168f6738cc4e687768b3315643bc87b31d763b842cc40678886065c1f1826901060204009812f00ce37e2770c6851dc13d5621e84728907060c21a84829ea705ac3494f518502360439b4f3b80b23cea6c9c4431b253d3e30b83be936302144d8433b918608ac093c33b024e067a758ceb11c192e160ab84a71d6a1b443474b1d804a36aa386c70d163a05340ad8b84963b1c3458e8b269e9b0a940f64f4b81ee00f23e2c153029a1f127a4c17f1b2605ea0cdc02d033531d6315862d00620e7a098c18902612f1e63a814702be2f1a63acb9d029231ea363c13702a605343638c7516422d1a7a3cf4702be056c5954f4797be05645994f4597ca057c60a4a09828e05645044cff87a60f4467f4f4382060f3270ece1d07d5342e2b18d0a9837128c2578c1a9e8318ac1cf4f3f878e161c1de846a9e7b0f4479dc4350df902d607b8d77001602d279cc02313911dd62b18259045d1cb625584b51a0112160c0868509091a0e3ba872c8b5305940c485a90d053cde10a804c9e6b094c13f4ba784622e9c1164e6b9cd6163a799c3d31c653cc61f1819101013cbe1f180829b27028c09a4bf39b262fca75fc62d01de0b423edc3d90fb5040604a81009c3308f475f45e98bd238625d1c3bd174503960728d96939f01644e749cd80b22732765c1491d953ace1e78e32823b050408e4db187a639423f0c0571b610a7600c829c8547005c7594041897e0102150c08f0fc1027e151809e83b70a840ed46dd85421b72632c08718c93af62938ebc9d230f747484f2d8482398a73cc3e51cf11e5e0c587968ec7149c3b14e4b8792392a749c5631d2535ce1e283868acb15ac26c40e781ce1eea274c56509d1268e31689a2822f35cc08b4471887a05942384f2b86a209f2794c42909053c9e2ac85969e4b1de47614f238206275a29dc4d30a760872790c4bb08d93c7e27b8384853b0a8c14e80f70169375e0b48dd69e3b0e8c1c14209879e3ab2080c209009e040402842098052009c5f5820900a93c6e7198d831dc9087e1d2821e9e33158c6884f178a02208a630c13918c13a5e7068e970cad3bf61ed83be82e3021c12581708d831b0401e40c181820052706c3d11df936fe6df8e0c9e2b10a422a47d38dca1f4c3364f138792091c72546578272195a788c2510b1d3c3e0b38b209e1b3ac43cc4f0b8c2218e2784c40508b62992783c4db1b853c1600b816d0d823aa2781c37108520f5437e4f01819e079a6a9c4431aa52ffe1e18bfe9dff0e8c1c04b6582522d9277ec4ab07d139c61f9841e9b8310a46e045bd86320aca2dbc5bd077616da6dfc033002916ce2d785b3077d1b2612d8e7086b70d6c36440cd8c3a03346df451f85c2147a77dcd1500c115362a68d409d43180c7504ef98c1a18e21a0c3410d4d3bde320868c9d9710bc7658d7300c13bd63cc8d8300c118f6309863c9de70cd41b442e985d20ad231ec2e90c793bc67788b830292300a778c13b02aa2eea777cb9502762f72776ceed0276) (ReplayFast.packedGroup 6 0x3bc21083f908d61974633823d1af1082e01883df1eba3f3a01bc08d14ce00dc5ae4135826a06ca01bc03715e906ae2e7819d04160cf209ac1811fdd00de0fe803718fd02de200817508d900de6ca86f70bb6053407b859307be00c43fd83d90c460ea401883df07420e6c28785151f9e31d46ca86f71a52176c37a87250dd61bc468b814d094232d420d80370d560b5465983c1086e0efc05b80830936097c32986a2816f06040cb8c61175900de046810b01ee00dc65e85cf02fe20da04dc841035620e201bc4a1086e1cc400c80f7017a02dc15580990016026c01b813503f20bdc3e847fb80620f7c1d0839b09fe05346ca86f50e4a1bac37c87b7003203dc2ac808d1bd6100408587fb0b2e210c1298535052237fa398c4a108020f043988e7708d613d432689ad0bf129be66384a7199d0cf6168863709ee155217bc181032e06740d889591d7e0d1431b82f6826b2ee40cb8135067a126a536c4f70fad28e62538cb288ff12ac07b83d30ab23c9c2ca832f08fe1a1c6ae81b3036e1d7c0a783548ed30f4c74a8d948c4706cc0c087d083fb3794046816514760594796876903fa188c72d8a3917c129ae0a48788947308f45f68c1c83fb319c0b28389011a09bc0fe902d17f907f600b8e1903fa2fda3b4c1651e5a2b2479c87690ef61e64560493f8146375c0b48d7b0fcd1c9e7bc8d8d0efe1e62311c01707ae3872304c0171f8d05966f2816488573da43bb4165885605941c4808d0c463cb4304872714da24fc72f87790eee1a6c3b289c900023fdc02e493fa05a2a32393c3891cbe1de43bb869b0eca37ec393823d14a2055402e800113922952393d0091dca2a0a304c08d1406140451c89ff09623aec3bc877f0eee1edc3b289c9071a002420a860907ae0dc42ac87271ed2165423a842720451b963bc869b0dca08d473146e59fee0182311c08d0856299a304cbed140914163a58ed303d110ae6f2816507ae29ac2158e471cb63cb451c8cde88570e240468a6f14d605947968a391cbe1de43bb8df11b021d941048f390c46141458b893f1622359c571855902ae19a422a857908b210ac21686090dc929be1e185cd09f61f92536c3891bf529ae57a8c671e5a054c00b805d0de21d9479c8cb694730e240468dfa94370ee423949c787861f923b6cd97137e1dae27b83a68e5311d479246838046191e3cc8e311aed05966f28a1b15ea286c0468f2d02ca28e40468a13029a0e243238a691c5e205453784db0ab226843de466d93aa10141d383808c8f02345368bed14de015c0468d950ab20dc437886471b820f8c53546478ab214041eb83710df21bc43db87651f2237042cb89c9085e29ac129801d145214b60cb808282cb008c7968a1b011a09bc0b281fd1fda2d8c79c876d0dde3e4a0fec44b00ae0f5c1c48bfb0a023ce43b3876b1b021edc36f8e2f17fa156439489c70b2a0cbc323881509b63f74296852f0af617f435681fd047a19b4341825482cb3cb450d8165165e2d8c5af8f391fe2390a0b2cf2d143605947f18fed9ba632da7f1c01717ee389e70c8c6682cb3cb450d8389011a389c6e981649c4f2fb45fe4aa38886065c7134a1b811a286c7f18f2d13fa3fb472d8aa29fdb008c80c4fe3943602344f98f2d1cb62b223d3c3c110e2385c26d84ed0af21e5639e87a68dcb1b943ca84e2943702347f190291e5a40bc3cc87790d36365450d8a1d201208f47f6502f871240b61d38c9ca057197422c50299962396c7968b6e9fc7023451d80171cb62fb47968c1d1f8e08f45f04eab89b63aaa6d8c64f0bf12bce6d88af31fc537fe6ff837ea04f020c142807ca04b158c689502394021a144f883e3032e127a810c08d13f9407e7198a74a03b13c41bf501b811a299a80ccd771c62397a80bccb116b940560cb8d92a02710bc09f82d48e53008c1eb8728a02319a422c408d854200940468259024d403e6f28b0a81972afc02780cb1d3d1dd61228774a01b12d41f6500b88fa1652804c3d31c3a000472c500795e6370a0cdc3e30335359e56484b116212b1e25884a3158d2e5e1e983d1162904f656f813d15851f0e0a08b968e7717943e145f78bee17b439d4b279ace051c0af8b26a00b05340aa8153168d3fe60aa86c68e5b12c43964c79896632fa5f1c15516bd2f167fc90051415101e20380a501a528865108155027628b246cc8d911ae14a44424a09941228940a08a0e97372e6c0a3815f17892e6e5cd814918f12e1e5f18b9b02a62e1a74cce9916e140167fc815914691ed63da8ba69e4310dc0b78f20a007057c63750018cce116251ec0a302c20342337c66f0bf128865108a3c9fff397c6384ffd854a07927fdc3e3032e01f27fcc14d02a6283a7fbc15302aa2942707cf65005a383a7fac25b1b913fce0a98c669fe31d943784fef84b2230a7f6cd95141d39ce7ca8bf492cb057c0a38bae8f3f1e7c73989650bc21aa27f5c6651ef13fa63db877f1cbd3f9e25483e69fcb28546a98a2a9fc7198c7bc4f679ece1be27f0cd8d1ef13f7e015839c9233198c63449179232245c1684fdd8ab215e27edc42908a1085e10b8e5e9fb313fc7934fd7875e11427eac66510513f4e2148a529fa3156433281591af11b5e31386290dad38660af8e18934308f4633486390c616ec732843b13413f3e01883989f9b055416ac66305a9))) (q (q (ReplayFast.packedGroup 6 0x84e1018ed08423091c6d582a71a8601d411541ef84a206920eac3af08ad068e12681a2836f005c70e41ab848208aa0d4c7771d75069615284fb03d9068e1098ffc827b090409e4165854a373209ec2111ff903664b5897d034a0aa476c80d8826b0f0c1d0901c81b303640d1813c81b304d44c98dab003a035c0b281a31289035e1e782a50552005c72381a901ae03640798137195906a620689dc826b264c09a80230352191c49041a9996225320d2cde512f9068e1538ff4827b023448e8165121504d604689128223006c74740d185521f5205bc11101a1026e1e38d1d0cf2162200fc1fd003e097404d8ae90ab2023405b813514ba1f845264135811a1db205bc3d3011a391c3b68c8c816b34546e1409b816a026c12e80b7026a069475d87791be22c0c56f842f0cd204f422a413584aa2aca05bc031003e097405b809b1b560f7c63a83d30ab215bc2c9840d137e0f0421b875109b639dc1f584d50ef20a0c6c085d10af2370c32e823508d604d41cf8f6f1fdd04d64b0853b0e9a0a6415e82c906d102d604d825d003e023405a8135067a1de43bb869b04aa288402e8061000e08f40d18f6914a1068e0468a24826b02d423b83d31c8e06ac1f540b587a61564046840d137e0f047df843709b60fac3bc869b1b021c4c6e18579046a08f432e8473026e271402e8a25000a0d5204dc01f04ba026c582828b016a068c0ea803107be0e7c27f8b03026a2aca0d1c28b03aa3aec3bb876f07a610542418ab2816b26fc0188dab07be31d414e409b811a015c05a809b0ef21ddc34d81a30516288402e8061000e08f47438fd314a1068e04d87791b021ddc2ac840d137e24fc26d8dc3047a294c512813b052902d601883df011a005c0d48f6309863aec3bc877f0d361edc4e2805f046a02d41cf84ff1e4e005412980a1067502d609b808d1a7a102469b842101de06dc05a81a310f106a61e9840d127e0fac3048779047a1a6c4e2813b172902de12e801f0742365c0f780b704aa0d6209ac13f07a615641888ee1026a06040d487dd118606dc14487f286b300c40d283df073613fc1e985591d761dfc3db8f2704a6230c0c08ab316060c4609f87b2816f007c12e81ef0742365c05b803107be0e841cd84ff1f9e365c75d877f0f6e3c9c12988c301de130c2108409070a14d446941ef80620f7c1d0839b0a2a3f3c6cb8dab18ea02341888255083a07bc372833c83df11dc1e98e4703de06ae3bc869b035507be1e98e471d7640342508ce51de2173c1ac89c503de31a437c865d047a3f82188c3a11b2e023423f86e5062111fe01883df07420e6c27f8fcf1b2e02347b18ebb0ef21dfc34d87b7138a3c9c09b82531a7a230c2048bb686ab09646de400980120034743433d87a6407a188c08d0135097612e901a85ef136c2008384853b21c4276873d1cee15b46d789d4852b345c7d6800f1b59097612e8af48523055c808425d803e005c12e8c67002e3864659428b806235a2141c437097211ac33a8db084bb09743d888251fe6017212ec9bf09b615644d0857a84ab065c7f741ef8db21b5431b869d05a106de0db87dc806f08f47f5401f803e00dc0fe8ae90ed22d3a00fc037011a007c4fe808d0ed2285204dce0d14ed007e01b801f01362a7a0dbc28b118506ae36389c48137005c1e98e1d047a2d12010c3a114d9007e01b808d01ee1da4010810b0136069400f8151027202d40cb8ab4834b12c4581409b8ed20234085809b01ee0f4c2ac8593034a0f7c21b83c1077e006407b8c7509422c1c49c825d07d6065c3bc877b1566360401f86eb027237ac20087a6813700c407b83df18ea0e847e7839b083a145404d81a5803e04e405a81971565026e25a8939161a173c0d583590135008601b8769011a042c0ea801f02a22c0c01b80f7011a042c3b481d5003e02d41e08020816b1f74461828b051220e40d288408043075475d87770ef61bac6bb8009001a3a1c21380f7007a07e400f81370f021bb43bc8d8100620f7c0c081b7068a00841cf80ef08420fcc236847304b2131c32e86cd1ef208d414c402183aa3aec3bd86eb01ee00f43c086ed030206dc16d87771aee00240068e87003e053c3bf87b709fe2c142ac83d31eaa09bc494847e803f0f4c2ac8ebb0efe1edc7aa87810dda1dec3758779007e006407b829d036606e40c083250fba230c14582831aee37ac01e80b5107a008400f82db0c160c443a041d589562c1209acebb0efe1e0437687b70366289c79340b7896212ac587403796ba406c01b81fd003202dc57381351c4e320209ac98f132202341e0881504b222dc2b6866c816f2bd405b80f7029a365437b85db026a3fbc046810b006e15bc2c9826f0302065c0d881770ff201dc4198323106e174414a82910d5620bc41882db03de08f41aa81d504a904d66ca86f70bb6053407b813505ab28e465a40b7816e2bd212ec03107be1f74461902704ba0a2c144883b04be212404d85270a522114423884b0972259a05bc0f7029a365437b85db016e04d212fc4d70a3902de01b825f086e03dc0a68d950dea1c9437583c1003212847f78197016e37aa12fc59301ee05346ca86f70bb61bd439286eb0df2363401883df18ea00646f5840104be0e7c2f681350ab212843d3425f811a042c09a84a104be1f74461828b0512026a12fc3c10ab2) (ReplayFast.packedGroup 6 0x25f2146c1cb118d0a1e12c836882cb0b0c1438165046a0a94146854703d90a360b282351ff90a1e1438165046a0b1415c828c8587059411a8ffd04320a1c0b28235058a0ae47fe8b1d04450a361118ffc850f059411a82a7050d05960b280d884830f8c25d81911be5068e746853f073d05960b2824103460edc15082c28483059412083b702ca0224146808f0587007c319428d82ca022404683b7058a0b0c15c82c711be0a3448b860912810a3608788df016e17dc0b28089011a0edc2f688fb051a24b22f6c10f0bda059404683b7124a224c304890a924b059404683a68bef0b1c01883df1d4a17da46fc9c111be0cf44c748df82ca023448783b7051b156479c87671b022eac14642879ffa0a1c115428d9eca0a347a6444d889a289a373c0170dcd02d605a8c0c876f043c4f44165935a05940fc810f01b215bc2e985410a8e153c10c835912260a9c6ea88df07060edc119825304f61cdc6d0869b0efe30343cc892c91bf237c492479b9d7a1dce26584e38f361dcc2714165821e03642b781650ba525d615282a91a49241651386f091bf25d4710890490d713e46c5474797a62c9c5e8470d90ce1d1c43545fd8c0217f446f41398e1a2a4c55a8aa102722b12691c6551a4535b62f5841295272a4c6b68a949527054409f8a929bd70cd4199807a97c710f421c80ac97872f8c5974ac997862efc09f8149159101ee012807a9bcf0f0c1c34b27894e128c5e648d5887a11aa3aec75d11a9286e1d98a1a946f182c6014a2d945a27fc0a38a50931730940af814b1555257e1d983b50935192633686488f8700cc1ee8f828e8f1ae443641458e8e0514593815b0f8505163a38144927b07f451b45a58b4a319a46bc3b307351d763ae88d68e8f24f43a38a9302962a823a3c1430e8d24f60ac8b26925700bc093492392be248c49e81571255257e4af898b02a625c24afc15502be257a6edc01b1c3137462ac87e08efb156448e8c70830f061c3be8ec286ab021c1aa4dcd810a1f026ded0071cbd36e623e859a8b0b10dc1e48173137e10342c2846d1ee212e432787848c2f1c8c30b49999c8605544cc406d810a01b26d8c3a51e3d0a0e12382828b97194c35044e58b96139245bc2471a1a3ebc4ea456b916e09047d783b70ad627546c785f90c3a07b2693c3e51a4d36be2588e291c6519ce05a80608cdf0edc72644ef876e15ac30b422f8ac608ba272c4e51a4219cc277858889cb162c2c684ef09ca19ba6d6c65b174d364e2088d72915b22b418388bc872b268c00a839501e210926c5cdfd1b1535ee0b386929af315a42e84d67831237426aecde1070506a674381a89a2b058c3494d0fa00e3aea676c0231289333e3d585d0995b09b468745b18b62258248cc5370e9923ce15282e505a1191629c874c86570cac32243498692246463743498cca0d22425c30301a9211e42588f3108e2322630c3c500d702140354c1b806239b47d580968f630f043d84bfd874600ac0294b4782aa05345a3440f8306103a425c685109520ee35a883a97e7006c7e54bb986e23cea305c1a11ec50cb62588c1a855f182c15742ff865a0bfa3a8c43f0ea11f0658e87c092c7022c7a140eb81d636e2319c0b712c5187e30f863288c31184784459b87b2166a575c0191bd5185e1de861694a7194c1df49d78312023c3ee421f812a087a0e1c43d081a375c6ab81c313ad28e62fa8e7917e5103e32b84ab027203dc2074a2786e23e420ccc1990602364a4f6c69b1bb5279613481970c21277639e8df8842b158c6ac80250ada13ec5ff8ba1002a085468883f70846104a4e9c3a30056086427b80531e3a0e141d98aea935702140d349a1874a37524cec0851a9d25ce34d8f8692d713dc7b9495384a6371a48ec3e5123925161e78e40927f156474149298be6178c209492192ce3c2c1c3491d8ad209a41df808116ca37221ebc5010ab20f5c2cb491b908e23ca425c8f31096211e35a884690971ab446348478d7623da41dc6ad0d6622f241cc73d1ced097e21e816908d907de2d681f704bd039605180e4906702146f7483189b635ca2c2cd730b4e1614239482f87c216fc2dc86990bb11fee04781fc8fe73d2470347d188863bf23d9ce3b1ced1ec62068f208e8308940404731897a274a372ce9f0dab26ac2e846cd896238cc3bc8df11b022762321c23b1dca1be437b8d8d1a522bfc1d78fcc89c3124c2dd44cd899a15c432184e08d8f05244e246a3802e018a308c0251e5d0b5e3088de6855f0b5c05982ae8d3b12a4324414595c22a640a28aac8cdb19b467284a3197919b625284a9196519266768cb5095e3372311c2b30e5d17461e08e648b9f01fc19f807c85ff192417f456d89f607a226bc1e905ca08143d480a68907052402e447f828e08dc031445589663eda1fdc3fb01d602b21e3ce5304110da615381aa86b300c41ef839a86ab0f141af4161854e0aa40c4816102590a56043835e842315741e38e6481af0f0c06b40d9852a279206bc4f11d4502de6d58295016e2c7448d897304220074018899d1962035c4a940b7963a0364108823b05720b1c15282a906aa1de434d80611c36303409b80b711fd0d563cc8993067b00c46d54211842224e214ec3e5053a343a19dc9ed1e550a766f6808085330f0c2788586852b0a9c749428380da0edc070425d8032)) (q (ReplayFast.packedGroup 6 0x102c202870884b7096c2de43f189e62c1a19ac3f1066a054c0ab814f15411b2e36583b68f070d0c656476787ca09a43b3449d9b0237c425786631fae2bfa022c0450939100e2348b7e86670ccc14481cf05d90fc67a38335152a05745624335866a2d1c3908ae0866b3d1c55e40a7804e029a040c3350666020207dc3f101f61e0c2014193832630923bece9500c11d9e6ce80828ea70f0c27d858a8e4305440ab8a988e13373c39047078786357237fc4b320011ba61a581531dcd1b762578fa716c116f66e485fb0b7914464df8d5710e21442360c43b0c9e11ca323c8e711d21aec45c46198b461b4a2e8c9671e16385a2d7cd851d5105060a08159172916a639e846c8b07101439e8f4e872f18b4315839686ff0f0421c843b105a0dfc20583bd19f21cf22c0c8ef11e21aec45f457990e213dc2748e170a5f1cf420287ab1ced133e2c08583077d1066123886b1ee50b8e17182eb03d50fa611a8e1c8763151c0284363875e15e21afc2631ab10b9612583cb0ac6163c6ba860f1d263dcc1338e0103da059c17282618c320ad2126c2c90576088a121c491176d090621483d90761075e25184291c69069621384508327319c006808d149d062e4f68ee4813f128c763401180363872006c01115be00346378089970235d2006c09f17ba0224634818b18da36443bd86eb00222b7c6f28c25040600f400680f7168900360088adf034a00340c9871b18e1064e04f8bdd011231a46c8877700222b7c1e28192834b062c636801115be37946128203013e2f740448c691b221dec3758777078a1c6c638803b000e064e3498f6902ce2e520c5c08918d2027c5ee84b100222b7c1e284f71ae63a8c62c83cf00460fa43bd86eb1aee2d143498247030f033c0f6409f80222b7c043801115be350c04f82431849027e04f8c6d011231a40088adf157e058c5ca83c506be2d1400c821318b23a943ee8c6b0302061c5b3409f811231a40088adf157e058c5ca842f00b20f1404f8c2509ee353c7518c6f18b202743be83711c6d027e0088aa915bd02264c3898900222b7c0c581a517ba064c636801115be0f1404f87790ef636043758089046a075c2bd877d00ca1a4a0ebc4db137e2d1412680f70d8a3092044c0891c9630945a282031e95027e04f83df034a2f740088adf078a26244c38e5f1c1a37641f78c7118d631cc250843716d21bfc20d8ed6834b00446dd8ade8327008404fc01115be26244c3809f03170834637409f98b2027c636818b18e2004456f8dbb17ba26244c385591cbe1a0c3bc8b451b0210344df88571b4d062e0088adf1b762f741f2801115be0f144c489870d062d144df84e709ea277204fc01115be00d46dd8bdd18b2008c29183a71b2e191c5a24011806a005c008809f18da062c62c83a70f12084c72d8d97184a31c45a283e5196205045ee8b95011e16a20c5c18b0d361de472f8c7100220fac1e88d7918d5062e008801700ba062c0c98b451b2a2fcc5ee89d71729064e4c48987081a064c1508eee8317004400b8c2507be00c40eb80f303162d1420687e7034a017c7548235106231ba0d2c011184a027c63683df0062062c5a289bf09b6080c4c489870df21a6c36f87790a5e0fac72f83ef09fe0f4463884a1073e31ac2e8843708361eac30a86fe8317027c6368c250406004400b818b17ba069434d877907d6397c1e88c7118d617447d585af048106966128989130e017c02e8ea917e608d409b8c6f172a327466681a483af027c6368c250406005c01e86e90dd61a6c3bd805f1cbe08d46f18c708317365407b86c0813f027c62c801709ee046670f8d1f046a3db204fc0210023016c01a801107a20f4c1e78c6b18e2316404f80d384d2306a04fc011079e31641e98c7107a231ac1d48c6900b60a5c1308bdd1186390c0aa84b10302065c37886f7104a2e540bd8d170bb6366c08c83930366100404c8b4501e6034a008cc6900222e5474a86c68023391c5ee801118d6133c25084af18e6005c04f8363184a062c3cb8ffe8317005c3bc869b00ba120c09b8b950316075a1b1ce1d046a08ec63783c30ac61f4441841d786c6023c0eb409f9c8e2f740088c6b03220f8c26784a1013e106424b44cf802231ac7238bdd002e3b1c1f48b450ef2354c34d84831729106662c8017082a03ac1c787670d3601742418137025e2e5204fcc59002231ac2218a6b17290046723801700ae128c7618ec70ef21ddc3bd8b450d361d943758483172a028c76c8c5906e2008c4a2838f0ea63c0c75682df082e10640f884cf01f21c1c384809f0dba00422c6c7b50b191f0604587c09217158c1e583be91bf044c6b9489388360e7a442c23717b906962b1822d1d260ce40d28c9d078615b40f6858b05ca153c0f984d7044521ae64c81ec899b181426648318ac60f0c74984fb1cd51e2e164819f1185146644a81df110900ce019851907350f9e5ab83e68c270f943094633874a29b2309c46508be11a437f4461881611822fbc3c31bce1d4443545ed8cd21e2a289c40901a50ede177863a855b181c18982ac855f0abc6b18e6885d3110424a42c780ca05fa162c61305d103c60788e5c81f7037c07d42c387e6144a15cc5cb0e921632106cd75079213ec5ff8e3b08d23c4202ac401106100a61068029004e0152106c04f00a208345f54287850e) (ReplayFast.packedGroup 6 0x24e1e28092819707f463d40938196061c4ef8aa3012624f64d88a828127277c69f83cf012624f452486cd14a9024e69f83cf1e1e25bc366809314912a8e69f80350f321a0c3bc8df11b022a8c2588e0309b60d8c5a4896f9e1e2aa21b1c66906c625ba554c3cf06e231f47708b98954700d46828c490ab21f9463b84db04723c324efc4f713420e1c20089df09623acc3bc8df105222a4a4efcd3f18761e643bf8da11eee31a249ec06b1bd205e2065c0cb19de13966a78c9d010a0e9a172d02d19dd032e1e28187019612d425884a1016e13dc1c38ce113be33941288d7509ca10241f9893c81972a8c27b80cb05ca29ea551c3c500460f3c0c384f7070e10041728ce11c661de43bd8df10dd63d646bb8bc11af62dc2548c43713f30f946fc46ff8dfe27f24eecd7116311c0e25583ed0e061a3a484c90914c231aa2a9cd971c7e0e9a1a7c553188a0d3c61249a7879210dc1f183be8dc307f45854093879e0dc40498b8f010a00947708d3518a90bc626187e88367021401289a71bbe094c0c0827b0dc206ca065c3a5010a009406588170986066c178496f8cd237724aeceb51849248e4168922927b2a8c0bc49239ae6364c4fc475b83fa2a4237fcd71160d1a060ab86fe8bbb158c55a455386961a02226c1570eb63c521aec0f719d90cae2ee832a80b301641ae42fb874a3abc1c2855307661024208850d05f5061e5f4893d030d033606681ea888f13b44ee4187979e061c5d58885088e387c00d844d166221c444283e5016e26fc26d84ed0f321de46c0857b0aae39dc7b5873c889b300c44283cf0efa057c5ee4447910a111c70f801b166226fc27d8c08888f221470f800100362cc460483cf016e0f0c693855d17fe13ec1fa84110f321df43bb8765072213fc26c8c0302922e0c223896f0bf1061e5e78bab030e302c4ae8c06830f248c5d58187147600941d284f7043229b41c2805318161564226801b15521f8459580c3874a086402984f701860e12554c0c3166511364428c030ab2015c1e785af089a3aa24aece5900022d1a226cdb5089a1bc2491cbab1552061c51d80b71246257410a8bd692472f4c1e780b7110a302427d8249042a158c3be8d1112452f4e6b88c08976f29843d346a589261a9210acd71049208525d8c32d182d24f6364818712792eae5548ac2974f10a41f3442b8856397a5b4c40b09ea35ca5abcdc70aae15ea59ac5e7174d08c66d6823095532aa40d34b2787c6269a25bc3c900da0f8c21b84b7134d2aa604281871475160e3078e9305ca01e403a890b002a196c1fe8de088c321c41e083e507060e04276861308c2160a2c6c5630b1925c61d38e9e830f061c5f4897115522cd459386c9004639645658e21047a2f92593c6c9164d2cd60c386c917d2008c01a897116ae396459a4b57a05a307259ad02d18412c9e0fe8c1e955337940c349719e5a061e5e78be912e2061c5614971802e2d1a0c3c18717d22aa44b88023006a1e6472c87791b0230244b58be11e0e380a4b8cbe9030e1e643bd86eb12e2080c109803d003203cc57f871b166d2bfe725840d02e638544df497192e21c6c60f4971830e25ae43884f7137e1062393c4fb0b11061e5f48aa9030e2f3c60487990ef21a6c4dc8ac2830f2fa4554818717a22f5c4b5801916523094334897106e2397c3938777046a3da42d38167170525ae4b589718e362f624b5c0231cb22f5476884f71ee9061e5f48aa912d6000c00c871b00460f3c1b887990ef21ddc6c08b2712e2061c2ac8f691ef6075c5c18b2b1e1e31aa0c3c3c5166e2f9411c86690afe136c0c349718f32008c593877f1b4202dc4b88c15166639646088aff17be13dc0fc82391ae6364c13d840904a63e32593c3c518422cd472c8c1d09ee061e1238693030e35ca4b5c71b04263b443cc81f90ef2360457f8b5712d63dec006496b9da207e44b58b2696af25ac60e4aff92d63042554cbcf17d22aa457f801715852bfe1e78aff15852d1e4428e1e956b092c6b984010796169c2c7813720552aa655a8aa8964f2f641098c1e8eaf057c3ab4aff910a387255ac4f305c9254e2ab8952955300d4816493d811a24f45204aa1811601ea54ac61d163d2a4e0068a4e8abf157c68942fd8c360bf21c9c42f072502f6261881e817302f400280b894d7101423646a58b42294c3524a6187820f8c2de4941879e25024ebc01b0282018a4c4c989027635fa4c4cd871705186630c86d8930f00c473683df04a63f641cf497d87463a32156c313055925163cc8bb11c3d25067168390925b054c11e806092570f4c34d85988dc70afc530466b94f6181e60480f716e1088e024829304450ab630382ad0dc619aa388c71118cd249616082cd06c9246e61a8c270a0230e216cc60305b1245e15f82cf04451d0e14f80ef09350b6616c87431d4123c60d08ff8841b07bc10648ef8c52348a131c263125522fe1a2891a8d3b1aac34e47b580361ed2431c4f71d4520c612488308d970f0c5f743f98c1a1b2a121c3f9048500ce1ee8032842b378c10a44d7854a135a30fc3dd10c507fe0ff861e90d700bc707485787a6403200fc1a1003d1ed611e8fd08f2f01fc0e2808285a70af46a542ad85a60ab2370c1f901e60132318c3e31c150f8606f82e10dc218c216ac60b05a90db615f836c82370f8408d45bd886e))))) (q (q (q (ReplayFast.packedGroup 6 0x370c38d8a308b8328ac4d08bbe83af09441c4852d030e162c1e783eb0efe36843bc87131b02132c32b85c10712061c05b868308b2148c1c48e0309b6075c48489708b830e240c385c1134231b407a8253164e339a2e0c389030e1a0c2e0896b14a9162e0348b25079e09441f5877f1b421de46c0852d09960f242ee89b1016e0e240c38069079e162c5078e5b0e362d2a2c5c5231c06136c75c87030472080c50c8dc31202162c50f45dd80d217044b58b488b8301a41c4818710e215bc137834b1d7208e40fc82470e3637d44b585d3163e223a2c6c2031d7111661e489b084a30e24296826f099601a41288035041a163429182031c06136c22c825d04de083438d8b7a8b1b132c4b58cee84a314b413784cb04a208345e042518a5a0e240c3826f099608341288e970b1a12dc674458d8a5a132c137820d14f5162e1d386e484a301a45b8420d879235d45ff84fb04a20834232846916fa189c31489250b121574369896b0bad14b66dd84ca817302e45224507942e396c5bb44e587ca2992271ca8516ea374c68344cb80d20f141b184ca83b7076c3d0850686bb0064258835c899b12c40c341a78122069a265c1790d25114602d838901260d8e04381a685e301a459d40e78796039a034cf1300d1039e125858c80d337941e289b108a20e241b18069148a0f1c38d8fa480d30d8c1e283890fca136c22880e705e21c6c12380691a8610b42ab84cb0f321de46c0857b0472294472d8c7a89972a14683820308b33ce472a8fa088ab12c4061445186c6039c1e289b107120d540c384b10f321de46c08df105e20f141e7837108a2030c38d824700d2350c216855700b2289472d8b9c88a31e643bc83c5079e0dc438d824700d2350c216855700b228bc72d8bca885b091c6e3823100f20efa178c3c505e1105e2b780d904a2353c2c1856316690bc66ba8d4f04a213ec64e8bff0fca012478040e780b60e24178406b80d601b409b823501cd100e7d48e1087e319a47eb859c87cf11041df436380b60e2429182f186aa024a156c3e30a590a463418b4a84130f2469f41d781ea08e41298b56836709c4452409381261c6c0cc8b07034b13dc15640cd89ee086406641998366024c38d8187034a0fc458b81990d922b5a0ccc3cf033106960c381b31d66024c364818701261c6c0d981a5079e025c0eb89f50d9a27da0ebc187012606cc25887770eca08240eb84b1103e13247af84c283af13dc2c985c50992205c40e854b0a9e132c410880b0bfe138c3b141a58ef237c40c381b30962024c38d8b0907ca15742e08bff0532344c200865d034903361d280cc8367024c0cdc71b1605039e3c086ed0efe36841f281b281870d8c02a829081731a0c59e4093879e061c04980b901ce12c420181d7018607f475d87791be2066c75a8ae309ee0ab44fe40c389622c6458a8a0709ee10a41d280c3070a2a9c200815107cd075e25883cf06e200d458581fd0ab2025c0cd82f103ad066e0cd8ad48807024c05c80b70806105c0fe842d162e250c10a8a02885b13dc21682ad140910b66b889fc882f2c6c4ee8a068807061c07384b1012602e41e78371006a3acc3bc87770eca0e3c3128b0b03fa025c5828417080625ba1f8c3f1138d100e58484f7085237c45ff8401098624dc22887e9103a133423a40e781262c0c05cc3cf06e2061c05c84b101ce379422a84030ab23aec3bc8df1085a11d475a84591342293a22cc56f14aa174c04287ec8807061c05c80e708aa37941e7840318aa1b3463e44559d661de46f883cf085a3ad4006442d9bca30f40cdc6cd18d5039e05c83c50336039c27289b11519039e0c383cf134238cc3bc8df101ce29ea201c9a114f9066e6f28187017212c401a80231d661dec3c086eb0dda35dc0cd902d18a634245bc8c6f00d21a3c5e4419b80463acc3bd86eb1aee1de46f883c5096213dc1c384011eb2039c5e0806916e1039e25884f70bb901a612381670146100c03440b9830e02e407383c5033624f2073cce3078a039c3cc87770ab20dc466e8f3d1af62eea201c693002a0ed40398d50817302e42728d028173338c0c380b90337268453a40b983fa02dc2618ce10172039e305802307de1dec3758d7716d502e66ba825109ee0f141c38dd51b26102406781e70a9e162c2c48d1d0ac2100c49286d681270f3c0c38093017210b40738b19003e2b5c0ccc6cd15c5039e0c3842d096202e404983e3079e0dc427b8b0b003e3b8475d877f0f6e066422a89f515560e940128219032e110c1c280530c22039c0cd4455830e13dc36682ad13ed066e24f82530f49030e01280c283330f3c1b88ee1003e02dc01a8683012e066454b86cd153106660cd801f09ee114c4938aab1ff60664103886a88a71b34006442d81262c0a156c3a5004a0864066c385019a014a05cc093016e2c0c45a80b9162e250c58c8a0303fa085205cc187096213dc5248b1b140a07f41d2802504322b641c2805301863aec20080f3154a1de43c081511be200fc37684550372114c22c80b9085a0ab2524c4b107c60f3c6b88bff080238cc3bc8df11eb227c44efc443204922d60c38093116a2c0a4b7d02d162d22d675980230ef61bac6bb87791be22c2425883e317fe10047ac88b502ae114c2139024916b02dc54f8bff07860f8c2048411155a065c22188b50e11) (q (ReplayFast.packedGroup 6 0x8ac1388011184a05645a04011879e009c0888d8909f62ffc1e1822b07ea00445b94271879e009c0888d8909f62ffc1e1822b18860fd43be422b804e0f3c1c482710aba0f946938d471ace117417d81410456051c4a342718aba061c693843d08ba1f1417d4111872604444c1821482230f0c01383cf071204441388186822330942ae8bff08020f0c27d8f8502a6044417d865d0a5a26041eb8b3c8727009c1e7838907260fd422881870efa04dc5e3812f97fe06246b383b914b204bc05584130bbe0852228c77d0893055428343f5846e263410a43938786009c1e78389072609c66a385e704e10e4e0c3855d07862ffc27d83e51a4e0fd41c984110892193c1eb867d0b863a22224c55d05f60554223c15318d10f5e5ff8411004a0f942ae83c309f6193c33e85c3075a005470980c903d50bee17d858e872740142098ba105f708d43be42719a8e0f946938d550bd6359c224422b9292351a049c15f1849009e049822b004e068403486e0812701a40498027071209c4319876d13fa1a0c54f427180d22b440348b07012601a401381a107260bec72f877f0ef236041388e17016e11f449d862484e3156426d857b04722b8c36f87b707ae09c47d043938456024c01381a100d20e241c981fd011a2c6c2e68e2e872701a458486e5193a0e24191c4f3074d0bee228822b80d2009c0d0809305f61b241e0822a85f735e404942dd881a1cf47128e7681730f0405c422b84ca025c48e409380d22c0c1c480270342024c034822b1cb62c2c36483e5004e0e240d08093079e38cc3bb87651d5a13fc29180350ef212c403483230986132434c82dd0aba170c2da422b804e068403482fb072608aa1c7c3a7012e2062115c38f04550e4e0fe860a871f01a437289fc86470e9c04b881685bb0b7456842fb80d24084665822b84560f3c0138e330ef201a416ecd811be212c458489d915bd09960128277002a03a4397419989ae07b2013c0270d9206620ebc8711c2e136471c4027804e0f040cc806907120b7401a893b127202e207cc3e5088d009e01380f903ae066212ec56904c9075e0348b0315a20f943cc83c70efe15a413484ff0ee200342df85b90d0a171458684af0d85009e12e80f9033213dc03483cf160624ec49c89fd04320e940f581e9019a08d401381d7161a17142aa8637058a09ac17d425d81f2148c034845481f30b740348ad100d22c1c1e787990eee1d941c7877b0dd6080c01e80df078e140c12e877f1b4203e40cc42dd80d20e240c381991a7627f212bc4a31fb503e62c9832904f60a0419182dd04ae1c2c07c426587ca0992141c42f1f3906660348199161503c6078842483330e240c382a10726153c1c481870a3629b427b83a50506397c3bb85591c2e1014438806906e206641e3856109fe3eb449d893915661594098451b885601a4568806905062c0c72f87791b023dec549442b874a346a1c9c54f0712061c1c98069160e1fec04686dc872701a458385d307260e2472d842b004a022c78b8fb50a3614843a58015154217cc1678963031202b2215c06911f623f450287990ab211f43bc8a011b0212ec5db4393872601a41b8808d0ff61b7458b8b110856159c55b46dd80d2396472d801d140a38f423e8a00872701a436e83931cb62c5c5888ad70f321de46c08f7b15c51b7604585d300d20e2436e8f17160d0e4e03489ff13ea281472f855907261de22b0c069079e3e6a2a7c4f30dfd0f9e2b083e689e7327427982490ac607a42a787528dff1bfc0348b0700d2396c58546ff83320234372c56f01b201a449d82148dbb022c01281091da6146c3a585e303d6258c15a46d78c5e14c2312ca611609182e0468a0688fb1e643bb87650efe1edc1e785010ab239641c6859508fa00222eec2370ef917060c48e7c8b3b023453e458b811a295a296c1551b5d096e047825a8a0f054c63d425b935239e42fa83e50312096a271c43b077d13463788ee485373dac14d4029804a022c01444cb8f2a15fa0eac66903aa1f82014c5cf0051127630e841288ab1bfc584445180d22c2a1c9cd810b3a27da1aec18307250bc61e78291802e048a141c069161108ae0348ad083af12bc1f687790dba0bdc24e419980d227f2091c23b1c3902e61f2846104120e9a034c06907923d4c0eb40698246114405c84cb033201a41c48c65030e0f1438d86931702138a05ccde50246016c1c482f1012606642b78523030e01a405c871b048e141c2e9850504ba294454382391141048e2658085004a2afc1418123002906664d58199071211442658c65030e08ac1ae83c50d262e0453d422b878a01a438d86931702287472d8b7a833326ac1c4805b05e206643cc87791be2061c6c084550eee1d943bf87b709960a441ae83c50e36091c3498a5713920f5c00e8253002a048c11542918712061c0348a0f1cb61c6c14842f1878a345426542518852128c5a98ec283af132c1e48d3f03ad082643884e909ee14bc1c341d783ae2e2c265820905e209440eb84cb00d21a0c38d8b411cb625ac59f41db89a2076a178c2f10412132a178c25105e23a5c0d080b703ae132c1e48389048e01b44838a4714c235cc3b58e9e85e3075c1784251871214b40c341d789960f241e783890a5a061c12883eb0ef236042c5868303ae17044d8852307122894701823909b6) (ReplayFast.packedGroup 6 0x25940c98af6879f23ac47386b51171027e1e8809e87971cb45d843c791be1cfc6b94393941a28cc32b8a228677328c5d2840f16a90c8620080e781ce3b0a17dcc45095e30ea178cbbd094628da172c1890715095e35584c0843300c47368cd9012d084e6c186c6841f39243a841fd89622b0a0fdc41509010466258811883b7102c2974199867639420b1c15f1d1d039e3bc8df104ad01be1e5824b01ce058c037419382962ac2097c141028e2c8a096c351096606d208cc1551dca1be437b8da10bb60d4465340cb85560c82047c4fb106209247498301033101a622283be80bb0174633405f9f02005202ec34f1f2e2f3201cc01507fa02b2013c0851a85000602e800107121db40138069002e0f3c70e8027025a00e4097808f047a0a84065405d823201740348039004e0bc402f878880bb023c1c4813300d20f3c0138039025e005c70e823d0f1201740348e5b169504be364808f804e01a401c8017079e114470e4039811e0fd401c812d004e01a400083890f1231bc0a981870eda0a8462540b18d82363a047c3f5004e01a400b83cf1f8100e608c8039011e07f4034802705f61e22047c001205d00e608c803901b204b40138069002e00041e783891a3e1e2470e81f9046a15b40588cb1030e310404783a713ce1182047c0d9025a01a4013808f07ad02c606c8389025d00e6058859301b204b40138069002e00041e783890f12387401c82350d9604be5ba8955017102c60138069002e084c000838905c900e60138069002e084c0118057079e0dc468f83eb078e07ec3bb877b0dd600e405881db0db504b61e7802700d204b4097815f0712391c0c382a1032504b61fa812c83fb01a45bd8e5b16f1064e013820f00d104b6013806920061e2208cc4f7004e01a400b811880d3064c034812d1cbe1672096c1930ef21a6c09680690542009c1c4818703fa24b42c541938d9201a2096c0690002064c12784fb193a21cc0008389074d01a674d8001004e01a41e783710712086422384511c360e4c22a81870eda04b40b0ca2b029228b2096c13700ae296421382170312028c0968161060235a4017802d11223dac48f44558eda3fda228c23d04763092223c0af1f9201821c9c00114290866000802707120e4c10c83f518de057c0ac8147150a28740e18a2a87eb0e24000821487d313cc7174219843201821c9c001004e0e240c3821900c22f140a98ff70aa631ba10cc2151f7a292a10ac4fb078613cc3f2420f85e230920c9c6c905421d6a099c2a1030d023e04789eb004e396c7108d07046a083a097c789004d017e0ac819280bb05340a98b48802339144964001811a069402e8133025e0e241e780270022017c612815f028e08f470e8001128208540e18b8a842b2e342e08fa48267009c008805f184a08f477a412f80be0e2410a818680bf069402e812f020604cc09b805f0432337c4df840d01b607844b1421980ba04cc09b812f0206009c008823b0f321de46c08219078226fc20681c309b6036c2bd857f03c6155c32e823108e50866013805d002208ec099812f043214041388d3b178d09c60128d68825f04cc02f805d00220e240c380b7004e04ec0a9813704761e643bc8d81025e21c41e089bf081a136c276857f0cba11cc38089570e7904be223802680bf0174013813302be05240128d691729017602f805d004e04bc59d805f80be0174319842b00d20cd210cc027079e251202fc219004e00441e7805f0457006c091405f8f32009c008823b0ef21ddc34d876500be00045b7894f129a27246a38b72843301740138389030e054c0a68b4480bb0174215805d09ee08643198133004e0f3c1c4818707d21a6c3bc8f8507d9017674d83890456061c099802700ba006c59f8d3b04e22d02115c133042b00443cc802704031de434d892d184904ce0088027079e02ba097c159184904463328132815f08ec3be4011811a0fd410a822b025e00442c980270712174c08889bf081a365c76980af18a63c5c023808b0fce2e1a057c215045626fc1c480110b263b4c26d812f1b2e103408885d3015e009c10080251ad22f240a38c6e8403397c3bb87650efe1b7c01a850107260e347d087a311ba011c100860101f6212210ac21507eb18cc1154215842a04bc00885930ba604bc0138e99002204bc045839319dd0856115812f002218cc10a43e99ade0182115c1a5025e009c088822b2006340a115c22b022204bc00880271cb200746b48b9a822304bc0088027079e09c40888c52845704bc00885930ba6009c1e78389042a08ac0c383d71cb2000470e808b046a141478b43d79a06056c5bc43938b26009c1e783891cb23c5c00083e90a09085601382711d3a2de2097c12f0087327412488310ada010c6b4412f811a04bc10a8027003635c427d80110b260f3c1c942159ae213ec09780110b26036401383cf042a396400083939c3a08d478c42159ae20852097c7af0712009c1c99005030e04dc06c812f10610e4e046801104e2009c74e8d7101b208564a8821484e3009c72c8e5f000238aa115c155029a2dd2008c08d045603640088027071209c41c98c6f028e054c0c381c317810e4e0138b7105f70564637427184560364008802718de057c670422b81b2004462080d90022009c1e781118bba31ba008c3c317fe13ec01381111b12))) (q (q (ReplayFast.packedGroup 6 0xeee0d28123012e2fd41dd876d09860b5440f43bb95ea299c80b8c7e876f3e54533439b82161ffc7398a66864308e463342f38e2a0efa027c0250116013a167c02b074a15242a188d71d5d0aee16a8bf48527121465d4123987a33a415d8363024504ae0958014824732d41498001059e0bcc091832105750c9e1ef80310c5e14c45f88d3286432c141ef8031002a268c1cf833d18ea0c841e08395064e14444df89611d890c9e11d83271516286400d8fc6872b0f7c01885690e8a0c246fc84470b410c861908d01061208ec54083278c1233aa190c23b18d61f840af83ab0ef9048e5768a5f074e08ec101801705b61464091811507050c263a2826907161cbc34a8cd906090c1e29782f58f56276a169c5690ce10b3e65a82bb0526000464780d1874600ac3ea80d1134626d47ef83990c560ecc1dd83830702134c27e853b12c21d341fb85f917fa08cc1678303020602b215dcce9196a0aec14982f3180a0b4c17a82f114ee31ac101858d0e721bac01e80f301ee2bfc5b642f587de1dfc6d08c6b0b1a29da169c23f078a3c7477f83a3005602dc4f182d285e70a4c67342d38faa268c1fb839d136a258445b42bb99d20a4c15d8097071e2c1411d8e6d04a60b4a16dc9ed13710b4e53b8d3119cd0aee65a8001191e07fe1d181ff12f90ae669b8384856f0e8419e8d0d1d3e3a34273811305f90a4e14982998742082a149c23f19690a3e26182f1103d0a261e283df07423a7c68680310736143c74682fd0c9e0fcc28a821b1232130c21086e30db1091638a8e76847f0004647422f81ee1ffa0ffc39506b1073e31e82f303d506b60208df8826b236465b40dd87860d8479f409b835a026c06e86ab0982026e2548ccb0d5606b43a488eb0d0e026c0e780010ade03646658487192a0dfc09a83df0f65073e00084a911d61a1c278865d1996073c06b8d730642327a0e7cccb095223ac34380010cba035c5788c63064e327a04dc09b0d5606b426080dd88c62ffa04dcccb095208bc34386ab013603741b3836b079e2f6206ecccb095208bc34386890c42207c00086ab035a1d2404d808b0d563be411f88e7049e13ac0e281cf1a9a238c43c8845110e14ac06e8c5513de07fc547423f8d563be4473824f038a073c1698d4d10f2211428e888701ba0b84472852903e2142c4f782b6835b06b425486ab199608fc2638ccb095208fc1e186ab04ae091414285cb09f6161a142c84703a6146a11fc6ab11d208bc11f86ad0c7e239a0d6c5630531026e2e6809b09521aac66581ad0d0e09ce263822e835b026c3558ccb050a1d2426384a9103e06b4139824f051e0a4c27d8bff1b122a540f342738cf209863558638835b12a440f856f01b21aac0d6824f051e09820d6c2730e7619743138d650c1a35141fc85f911560bd445c8651108a22c41838be5035a31ea142cccb013612a435584c70d5608bc11f86850a060bbc14283b6848b1aac2e8422f8d5623ac7c58749045d08fe355823e8137091404d42858d56207c147823f8a0e08be15d8646813715bc06c87270136332c25483c30d560ae439381a1098209bc355856f1136207c68587cb0ca222c41178289050a22e4443830905b608fa1dbc3b71a8a13e42c441ad835a0942243cc75134911762e586a10caa0efa1e7c45d17c90d9e1b5834f117107ee1ef80310d0e0f44254877703f6166c3b7825309fe230c243839e868304241a941fb87be00c425483d90d0e1dfc3bb859b0f6e1dbc27f87db073e0ebc0fd407b81161a9c1a0818f00f50d4e6f58366864f057c128423f9172226c475832706a61d84395823e84c32ffc3a9864d16fd093e1e7824f0d7e1adc47a424f879e232435988c48137093c27d8bff080a26fc04d82c104c207b22dec64909820f3a2ddc81110520c3440742bb8d4e1a8415d85e10c75081e103802d002916e640f88270d6620aa2dac3e51471162e1dc86a4822308e40884215808608520b0c05b02c1160e02d898883df07bc2c144498be2162a1fec4491e890a9e15383fc8aa7259c2a9432d8d560cb216ac47705a9096e486825a85fb18b417e4231877a08c2111c2eb0445159608785648b472c746a343ff887e0ffa2ccc3d30b3107fe2ff81fe8b3b0f042de458f846e1ba22c5c5e710951606665882e8adb0f4c770456b999634422b2cf6b0ecd0dfe1d0837e86d30da42b545618aba057c0a58aae84e7178c2f7867c836709cc0d988808abb2b745c9814918b512760f580c9093915560c38be68a9f2b340498c2a87fb196c1fe85f882872acc0a18a9e87970f2c196854f18f22fe2281c8e70a0623a22a9cd651a82079a1e5c3cb14de30022a7c4ad094a2fda196c4b5065a12a4607452d8e8e12ac623451b904e20ac35688288a0f23ac47486b111710c2e4098811061620a2282ca9318cd140e35688ea89e713cc40943d787ae319a279c8270d6a20aa26bc3fb002909d642d884f04ea214a18ac30f062a22ba264c89f113a1aec44644b387ba106c21f839f0b46127a0cac195195912062c0883b11da1ac445d447d8c5a3d021f0c83d1116228c44c860307c111761a688b888ab33cc2578cde86270c4c45688b286271154189830d115d1156453830b1151111e1ee84471b7d064e0c98c66888f0d0c19f85ba87eb09240f643d787ae2bdc0ae8a9c87af057c0ac8b5e8327) (ReplayFast.packedGroup 6 0x1bac3bf8da10ef21c4c549893b12722c1c11c851104062a7c13d801904a600ec00583df118608640c081431b462aca05cc3d1052212fc48989150a2208ac50a4047808a048c05c84a101760f4425083ed0efe1edc1ef8031008e3b1400a825313460e7c27f8f27161502ee1e883ed0ef21a6c11d8c0d14ea0f441f687790d363b7428240b9808a048c05c8b03094610a43fa87f7042e011c58540b987a20fac3bc869b0476303453a823b07a2387400383eb0ef21a6c606877d00ae1dfc6d081a1094610a43948edd0292085c2ad8a2b031221e4461825304fa3b7c19283570ebe35f438b868b030a038c6ad40b380563cda032c3b31dfd01160228cb8808f0f740188308808b01141b180468097021c632835507be00c455f8e6d0fba173c0df81bd031a012c00a89a3015a0e7c2f885b10e69012e1e288df078e1cd42d986a8808f011c05c80650166319c11c804b15f627ec10183a70a321f5a025c0b9008a011c03280b30246299c4dc86f50dd6012c645816d19a9012e6338239097e012c738840d074e23443eb88d30a3211ec101887703123eea025c4bf13721bd437586f91b1a21c41e08e1709b613b42bf8dc3009619740b6846b0082334a059caf502460114023806518ce02cc53984bf121e24442888a1302b208e400d80630dea1c9437c8d8d078200c41ca801514e202642ac893f0f4e19742008471017628a4186811c816702e4022804700ca319c11c8cbd067a31d41e084bf0a2232dc25f803107be319c10185511a620d1412988c304321e340c7812f109e06b43cf4065808e299c57a81230172011465b820318ce32cc4dc86f71a521bd437586f91b1a005c214815f1c3207547d187570802136c3368387007632ec1d9801d0611013e0af80bc808f011405c80d1008a069c02280b90246013c078804701662bd463f823b1c2e26fc65b89af135a2bd45ae801b18ce056403186f90de21edc3b2825f05260192059c123008a02cc63f40bd9a561d5a059c3d515ea32cc2148c6700ae26bc1b885c700cb168c65d404786f6011c190837b09fa13b41bc84db00c9012e645898f15ce264425f873d0a22393c235804b1699019665e89af135a2bd425f873d0a22393c2358b5d009719747b389d6808f012c03280f3006a068444c889710fa02cc41e8047101902ce16f80df01fa0abc387888b0f9a18f428f88a280cb136c11a8c6715ea32cc0af8efb1f45012e01a804b0a92077c0f080f300c9013e02280b9017a013c0f5863d0165013e05c8045017a013c27e836f026a18ac2d18ed2817b39d40278103017a0e143eb892903ea1d7465b40f384762bd205ec1df15ea08ec44a40b39cae32da032c897107a222c05983e0808b2fd405e81c9008a03cc032840d02160edc6338239048e20f2079cd4902160edc3ff4065817a35cc02281230172072418583c518ea0f7c19e887109da319c39e8239069602c408583b7107a21040328e6f08e61b3c23640b190e235cc276873d078a05cc69e8cf70161011609180b9017a072418584c305aa082c15d804508020dec47180f30fea1fdc5348183113615cc2bb82410e3629c2022c4c31ae6299c65b8203110e245c022854903c2211447388ab01ee0b62185c3a717ea0c2c6cb810b076e210a185c4c305aa234a0e4c0bd1b9a02f409181c91ce2021455f82bb103611a42328def103e319c23d8479101220ac2fd83430b761bec18541c99ae6021455f8d430576352463381c910260d2c5fa41c983be1b8c0e483cc8577130c1e7418380ca319c0ab8866817b02e40918183071a025c15d80bd081a0e6a15dc097017a21c41e08e1709da31d41ef803100fe0cf400a873d13460efc0fb839e817b0aec05e438d83fe060e05c838f0172048c1dd818315ea39c458e823b080a103420583c1196e26bc63f8bf516ba386c0a686f90de21edc68b87650cae2eb421e825f0526139465d429387aa015c2ac85012016289a12fc9af10ca0e343098cba83072bd458e83bb02460a4c250823b1c2e136c1e089af17ea0fcc5ae825f175a169443884ed086a060c3df84ca87e7386c37c86f11b1a345c2bf86570cba23545d64293877602e4091823b004a385c26d83c1070231fc5fa83d505262d7443883f3008e0dbc406882703c60b6440743f397ea1f9c63385a5175a1a3c6b580608527386c0a686f10f7a1dbc1d7855905250f3e15d881e8777130c0918cb305762bd4132823b00ae1fdc1dd8555079e32221ddc42917ea08ec02b83bb1dc90f3e2ac8dc109a10eee4828cba834b10a40aa84a71d0103a60748014817302e470281a4875b0d5415b42f398ea0f7c19e837f05e50a5619e8288834b02e41e281a502460eb46d98c7f075a299c6598c67078a13dc1c3840107760a545ae43bb8cd210a4011801902ba115c3c386eb1f1d0eb627b83ad16d21db420c43ad94ce130c079ccb317ea0aec1d68c6704722e141a5866903061bcc2268bad01e60aac6d443ad97ea042c7ca884481730a6405c40bd812e02f205ccaf5024606941dd8a67075a31fc1e089b90de21be46c68371197a12fc05c8559127e3eb432e8471175902e64d689af017232ea1d6c1a50776299c4dc86f10df21d6411d8c7f00ae13dc0918cbd135e26b465984291e06289c2ab8cbb18ce057c1d683e50e5e0c2463382f9002619a418f82070e31)) (q (ReplayFast.packedGroup 6 0x1ee65c806f834e022c012810900961aac6aa807b00de18cc2e8835309e501ee31485a300f501be025809101e6012c35580450122012c03780f38cc630ea037c0fb0002024402586ab05f6012c355867f11d203d40e8854f00560e8c5fe806f01e503ee618809180960d2404840f38d56130414283db09160e62048c04b0d5619fc414804b0d5619fc04880f30746236a079c0010d5619fc07e809d11d203d41f684c103a61de4463869b069a2b742ae806d1aa62d0a048c0fb00961aac33f8c670cca0d3446380f303a6024432488e881f703ec02540fd895e028a01bc037184903ee3558c670cfe3f5207ac86d039a23a2079c28d10d903c66c0885881b70f6c23e89e901b6338a06ec4d70731036e1e0859d070102460c98d5307ad012e6aa804a80df0b3c73a404b814e012c048806e8097029c650804b01a2036a025c0a701b6012c650856f01b200044ca80dd192d03860008c9481670004648404b814e036c02580011942323a025c00107a2010c059804b07da1de434d80e081cf252c04740e1991a39ec5a740dd897e19dc06e8e3b09f63292059c3c31dfe3c7427c80b30825036e05389af011d02a66968278814f029c0028c40814f036c1e28005015230c405880e70246001406d80e1015230c40588dcd179e0a1c05380f11c1a1de438983931676103c5c540f181c2036c0918005015230c40588dcd050e029c08583df179e0f4422583c502d610f403883bf046a155c61f8e0d1d621de43bb84df09ba36042be80e5106e1fbc3f886fd086610c44bf897b1676053c3e940a787be31d46e680a681cf2da41d08e9f080a0bca054c0e1000a048c0548bcf18760f4471987791be22572070c00501b600e40588c308007055425583d11e363a3c12885750005036e00281231862038406d40e5979e290c07b8b3a81c307fc05840db95a211441e881b7148502ee315839c8163000461440a9800a30c2036c23b1c35011633f882880130d8c0c3400580120014022800b8002324a004c00b1b9a0024010800b0012001402281231b7601ac06c8a7b07be31d41f7877b0dd601b4053c40d016101b667786070d8900260918045000a002c03683ad0012130c06c828906ce308a036c00b000a048c022806d19de002426180a718de02a45428a3f1d86055c3c088670dda059c3478a2e81530024637820307de1dfc3c08da10dda33846048ecd0696060479a40a7821619ac422406d8072002e0ff800a80d712ac604400b800a2c24022800502460f4453d80171f8100262518ce0800b0114091800b001200140538793030e38343c086ed000212ac1e2808518c201b4419806b103e08d42328d7309b6343c631868f1751029e002800b008a00240d384c305e20004123889b0472316202ac5df1ad9002600280450246002c004896b1c06136c6dd81871c1a00043bf8da100aa293411c80f512a63ac202ace0d0efe368400082471c9601c419d858d1686103c5c9400980160014022812300aa0022051c0011919015627b8d7308020004025836309861fdc3fa88e3191a039c2b887288097128c646400982460114002800b06c6061c2558e0d00021de43bb877b1b021bac38d8e0309b6012c11c8c5b18be318c21485590012000c7048a4c8007000c003872880970004687857f193e19a4631403980620f7c1e2808718ca0d546a18e6d0fba089c0c68039077d00ee7d1805507e1002e002800b007621c401883df067a31d41e288630e36091c6a18e4b00e2005420c842d07f613b438a839f0a3a02a40fb878a80770114002800b05e200c41ef812307a20fb414784c30fea1fdc025871b048e226c00a823913460e7c47084ff007631ea025c7f70fea0f441f6877907be0f1423a8557077e1a4c07081250859002e0028123010e2afc0df8dbb078a218c40f804b0cd90016022800501760342002c045014e002c09180bb030e38343bc869b125a08ec38983d1095616bc0028fb300363c6c000802518b6099400a80a31a1e136c4df8b4281472d640518ba8817707fc00540a78246011400580bb014e03460008ae8814f02ec21583d101a20fb43bc85af003608ec34d8061026e360401a80a701be040c4df840d080e136c06d841f0afe18f40f1865d112e228c41e88990bfa0b8407d40df80022d3a053c0d10002323411d83d107da1de434d8061026e16bc003801b01be25d4081800100ae10a476e81a90ac226146318f23014628f40538d690c3a1024083826b0f520c0406a40df8d3600045a88edd1685034600083d10942128c4c98995191a14441158b4e8177274c068400b808a048c005800101762ba44fe83d101be0fb43bf8da11586025c14780e507422c1c2c6850481cb365c085822f153d037e2558ac2817701140058001012e048c14780bb07a2061c25585af002e006c3b68a10817701140058097051e048c05d823b07a202f41f687790d36018409b87130b5e006c00280df1f6628ac5e280e381ca375a06fc871078202dc4818a0b137e103426d84ed1a7a343c39e8cf71bee290205ec4ab1475002e0058b0d008a002c09180bb14fd011e7468f291185002e00580450246000414c804681770f4414840b9894629d2005c0450246002c000804795d200041e8829114b5002e0228123008e02e44fe80b9097e002a01dcdb9042d002e1e883eb0ef6) (ReplayFast.packedGroup 6 0x58c72f41858146017c010856f0ba6061405381ab188606f6228860883572b6c0348e5e830b028c02f817b804231d41ef8871050e10dc60d8e7703ee04ba0b9c3a107be0f041c1838109ea10140b9417182e208320b9c3a1072e0dfc12240e988721cf44ea89da80bf028c02f8c3a8147028c074818482d310d451540e980be028c0748a74817b02f453b40e382d2038a05cc0b91501028e6f280a282cf26fc72584db046a36f2070c3db0b09028e36480a281bf0f0421e89f88147017c0b380a301a205cc0c380e1000217341d38d97192a1da406f40e1830e0004070801f192505ce0008c950782000479683a71b2e0e042028e5f0ef21a6c4e2856702e605044a5416780be059c074c17b01d1060e7f4898682f70f041ef82591fde373c7d881aa82cf059c5f68ce082cf338c00f816681d300c412c8fef121a03a40d54167921a300a097c43707820f6c2ce8709083604bc1ff4143878210344df8eab08e502ee31680ba813f11cc50d847d0e7901ae0358ce880bf027c02f8a4281af1eec6c740b19ba215643398db50c0a197c195405f813e017c05840c383f6215a02fc09f00bd023e6c789d508220bd4724405f811e1c6c02f408f811e3ee402f408f8072017c01887e3011d024e1ef80311cda230c3c6818d0382024a047c05f04d2017c66583df0432023a034cadb03f62b5202fc06907420d642878e8d07be112c14380c30326035c02f83c51a1a3a7c17e864f1b9e04e615b83a11d3e10241ac8d0d0a6a14dc74684c308420a54053836d0c8d017e03480c301ae0e8404b805f0fba064c7468197091a1fac5e78b8b188615b462040c3818601a2063cdcf1059023e0638779011d031e4c58c250d3637c44e28ad515562b6425182828187112c1d680d7184a310c5688dd11881023e7618c3c80d304e4063808f00d230940c983ef0ef237c46c080c3188104e6063806902ce050a063c08f00d2050c0c9844b012e04e406385d30896262c0aec17b100904e60bb8139021603943fc40c78fba0f7c0188c75050e17dc0c18489002a031c4c588028287112c047852d07be130c0a183c502ba174c05386ab08ba06b60d3863f1df2141a0d3c0a70d560dac2de415d80d2105c0a14069811e0f7c0188c75034e065c2218ffb1186025c1e28f0f0fa2042c07281f7073e106c03485d303260f142258287184a05740d6883708020b1c6b9883d0e1208a430a883f061e2132034c193050e01a46128d7302ba10040d6cd9b0dde1c145758b3a834f023c1ef844b0a5a050c1e281a70ba6029c355845d014e1aac26286ab078a248433f8502834f0f7c0a18d7504962e8c485415d82ae05745944143811e017e04b844b0a5a017c261810b01ca1ff2047c039011e30945688c43002e3862047c08f10622b6462b81431721024e4d185130841023e0478ad918ae024c72f416383f6029a047c3df13be00c46128d69187a0f44251808f152e005c0b1419389622f3a0b3c24b02cd024e3c0882501262712092c0a704ae207a04fc125013e06160008a5a813f379436481250326243404f8a7d034e29ec1ef81851fdd027e04f8c7502ca05ce12c8368813f24340b9809f140e28c45208a8b06ba287a04fc1a7013d064e0928a7d121a0a2c0d382550325069e00f8a3513e6376c50541938516027e1ef8fef030a2a2450e809f1409052e5028a01029627c2061c0c30325052e334814b04a1064e1418b82826712c451d412f80260e7a094c4a314ed04966f28125025204ca02ac65900a9017e1ef80310b9e017c3ee41298252007c4868a931ba22b0a034c3c309f201a2094c90d07be05cc0948fef1cbe060422583350ef21a6c38989c5030a04bc55c41858eea2d948124129921a042c225817f066a0f7c2258fef032e0bc426188350c0e1dd4094902483070f0c1f385f70abe39220b9c259006231d400a80a506d105b62f78b2c82d7102449141678ac60f6c1188d1282cb10243a841339bca0a1c0998de502ca2fb45844105820a07620b2c05b02ca04ce00f813282cb0f4c0b28e47030d0596000805b089605941d38e5f0ef21a6c4e28e7b026e057c2ae8b4318de26140c48d51078611141c140699a4201a20b2c5cd0015050e1098e5e824b1b248078125181625cc721404f847a013a09acccb00150496092890d01c104961438124825f2d9c55241258536096a091c4ed041e275207dc4b11b221de46f88d810185015632d83be80a31aac2e280a68087065c02182250c21012e11b823915f9010e22187f28053012c045802500520f0402183a507623aba021c029009603cc25f83c11a76174c33b8471106100a6012808b0096059402183a501f601442a38eaf070a0ecc02a8028811f057404784a3174d023e2008bfe8087010c69d804b0ba62ffc02a808e808734ec02580430ba501961d1802b1b6e3f7c1618064823b0f6c6e7410782be08dc03086f90dee36346948106809f1f841d7804e82131034237410782be3e8c17b81d4820719943338c4a81fb266c637823b15b903ee012808b02063b6a079c5d91996175a037cd8d1f45012e0258ca100dd026e11b846700c1012e02580b11862012e03780f31aaa012c04d8d55047d03d6497808e81e7012c3558c67069a022c01283411025024611b801b02b23ba2037c7c100dd01ee25784a919f901be03d806f0015)))) (q (q (ReplayFast.packedGroup 6 0x1aac04b84c70b71028e0478009007200fc1ef803104de306c21b8e7703ee0e7c20d83c118ea21c419e8708811f0f7c018800d007e080c0048039001609bc2b7808f0476005c69889b90aa206dc16d82530df20d141d589e10942045473688c31836363436f857b0cba1af404b818d0c92136c05385d3070e0c9c30c86d3073e090c2cf408f8012023c05180cf07de1dfc6d086df018a0ca4006803f04060f7c0188009007209bc13d828104a60d1446182191d8a15a4119825d05a617ec6b084ff01e61b5c36940c5807e002404780b384de3ee2051c0b3011f0f7c018803f001a080c0048039001609bc2b785d30146082c06780a7011e1aac1268d4109821a9c062881f012e088c0f9807a8147002401f826f1836094c005803f001a028c11c800915bd033e58184a3160902ce01f826f0012034a051c03f0406002443f807187a62c2a006c039007e002c1ef8c75001a0f04059823b002e26e470e8fc70df20eac6c6857b09b621c41c3833d080a0c1c678400d81660cf401f800b13721a6c3bc83ef002e08ec70e89e10cba1be46d083d11f8e0034004803904de115467880a319f6306c5ed80708147002c01f8039016608ec00b8e1d07561f84636407198ea00c460d81910e621a6425e878f1b4a12cc4af849900e2110416b8d8e80bf0f04210824314d5003600680b7001200fc13780970072002c2b78c750146174c059823b002e06ac7e3805e816700e40048b06801b002401f826f012e00e4005856f1cda09a42e9828f02522b240ae40098e36003401c803f0002002c0048dbb1c06155426d80cf02ce02cc1018e5f1b7a1dec11c86eb1e962d0a067c00b007e15bc006809d007200046558c630406388c75c40b3807202ca004c00d00120d8c01f8001001615540678e5f0efe36842c68c58819f00fc000855507a600e40058c9b0d9a317a004c00d0002002c64f8009000203ec631405f8216017c3ff400d87be00341e48039007e002c137856f1b7605ec035c3df0b0a01ac21b8871006236ac63a83c9037a1c8c10e812e80d70f7c0188d0d007b0d6406e8961055900361ef800b0ade00e401f826f0ba60f1400680a70d561a74260845d048e03a42a98087034d0036753803d00d6338c72f877f1b420034601406b807200f401f820319bd00f6753803f001601ac01e80cf1cbe1de46c08f7b17b9033e1e9800b08a600fa01ec03d0efe3684605800d807e002c75c800c80d73a9c01c803f0016080c03587791b02033c7bd803f040600e463640cf807233c2035cc071e6633c201cc039019e0004574806b0531031e091888880d706b40358863076a00841ed8039007e09bc0058c1b0436031c129819116162c0c0788598818f00fc005826f012e1f74094818116162c0c5618ab30ab20f4c188406b818e06b4018824700d604e400a40c7835a3a9c05b8c7507b60f1415b83a10706059406341ad8072000457480cf878a13dc1238f73070e1a4c0f680cf182500e602d803f001606b42b78038835b0a641d08e8d0062002c01f89b90df2368411d826f1836106c129827b03f2008427b8f1f093a00520b9c7730a1104ae1e981fb1fcd00e604e81c8801700e4095800a82d7021c71e412b993a0c8c01cc039025629ea091c87b1119047626080870359031605386ab098216f47338646811f029c12b888680f73b143cb824e80e305941da8441011d017e5b980f7181500f66c88c0a8073017c0e880d9007e09bc63a83df00621c6c1238039078a350c043803d10e205ec7258071083204bc06e853b037900f60e882471a86021c1e2871b007e09bc02f80390ba60f7c01e80050d5601ec22e84c518120d4445c863f034d00f60e882471a86021c2d383c5007e017c01c803118ea036408e816b007a048c062416b840633ba09cce4b00e20fea035c03107be3a341cf85450a723dca01ec607007a1bac604877b1efd00e606c817300be074401f826f00720adc1d08d0d078a00c41ef8c7501b20e042f4816b023a193c035813880bf074463a805e83a307440958b0883a304ac01f803103a209a41c58dc91f862d9460689f90d361de476041d5807e09bc1e0804083a300fc0e8812b8ac60f7c0188d131d2604ac41841c9802e07220e8cfc3002e3f1c67a41c99f8638720d8c13314e902461a6809082e33d840d8414f8962302a0a3c2491d26183c66d83f506be0ce44794129832e1f7205cc129017103e60a38a2a81d3175440f40e58c1e0fd4158842281c30f4c1e88c50814721c41ee83c10ad237e421d80e8807f028c01f8a4280bf07bc6a7403f81f21c6c07c80a300be000461481711b760f141ef886302f631040b883c510c6174c63a8dbb134e03842ab80e50216310c61282871cbe1de43bd8d81007e1bac5e781c909721e9c2008b3b029e2baa0e4c36b069e21020dec0e110e23dcc6fa812f056a0af4322417b8ba6029c35585d108ba131c1b5824e81f3028c02f817b10e206f41f283c1050e00044bb820901f220520dec3c1043601020d5cc0d0d361de437c8d8d137e136c730418598ea00c41f283c11cca306c66785ad11250106018856904d234d44fc838b012e0104079861e82f7017c051817b00022b3461781bd07d230b20bdc2870146017c0e48021030a05ec0d541c9804231d427d8bff1c7606fe124856a8357315c2e98c4f02c7) (q (ReplayFast.packedGroup 6 0xa410f813d012a040462e89d105960b24032874d043a24a41c2400785ce001a008c4b10315003e1be861b0e11001e060810c8007001c2b78009011a373400780e1007214b41f680a700d200446288c4d00062f62008c009011a14b41f687790ade029c6c08036801f002404680071f1200240468dcd000e003c0088bd115a63e141008eba8023156400483a306b213fc0468dcd0056064c75d87790efe1a6c3db859704a6184415681810022160c228806080232aec1888aaa801f00240468dcd000e2b6c6268bd900223092003c00704de15bc004802b07be373401c80a7001e0f4c1e88b9719fe306411d8118801f001c2b7826f0072029c19683ed0ef21a6c6c0800f047601841fe812b1fd631aa007c0070ade09bc01c80a7001237340078b13158a030c587403980120e8c1ac897d0056174c2a08038801f00241d1835909fe373456383ed0efe1ddc3db876f001e08e457285590b2e094c0238c6a801f00246e68ac704de0e8c1ac897d0ade00ac0208af31a1e029c26d8541001d010613780090746373456383ed0eee1dbc3bf8da106b225f42b7802b15962c540238253033209ec05381f90ba600e629a800f8572014a003c0b70012002c00383d3001e08ec11c8ae4801f00241d1800707a600ac007803901b500fe0ce8267118500e61e9814f007d003e00480b7001601c4003c009016e002c003823b04722af4570800907b602dc0058007047601041f6877f0f6e08e46db84ff00562c2c2ac859704a61844156818106222ab2003c00907b602dc005802b001e01040038c03001200ac1ed83a3016e002c0078041000e36dc27f847701b600e40a68ef104e22daa01cc559096a002401580610ce61be437b8d8d1b421edc2ed8f79035e16542cb860502e20cbc3208ef706963a2a003c0091e3600e400382710886065c1568b3104a624ac03640078ab225b44b4805717063bc454d842f0de23a1c4e689cf000e0dd41b980b0808307f4581400f80120f6c05b800b1b6e13fc01583ed0ef21dfc34d87b7001e386c030804100b22ccc138835a80b30fb43bc869b001e018423b88f08083386c0048f1b15362e0c13882ad0f8e2cda007c009016e002c581800907b60fb43bf87b70ef21c4c6c08db709fe11dc0158041159615645798f790b2a165c7bd865f065e1a3412987df0c220ab43a7818117060bfc02c842f001e047a020c00907460f6c1f6877f0f6e1de46f8802b1b6e13fc58585591a1e165c26d8253070a0ab42008f59156500fe1e9818b181500e678d8c0a80170e8c01583db0732106c6db80bb078a343474f84d30c36373c2fc40098012000452d800b07a2002453b808f1f3e0102005c0010012296c020803900b6086c0ea800b007e010401880090fc602e201fc0410072016c01f826f016e028c03588710309002e020821b0072016c0ea808f007e002c01c823b07da1de434d8061008200240b0803105c9023e01f80390082016c0594041811e0f4c020408f8002002452d809b008202bc01c8009007e09bc005856f00620f7c05e80b9011e029c2e981a3137a268c3c88a09013902f601f803907be02bc02d826f0016064460d8253013a02f403681410d36110c2cc40bd807202f409b8c7507be128400480c50f9210dc3d88e77083623fc27740c5801229d205ec0090292056c7f240af8942000400480a314b60f8c05b803900b600fc13780970012002c63a87dd030604a4248841b013a04dc51083c10c2e39da04ec03f015e002a04dc0091efa026c01f80390002002c11d800904de16bc1f6801b0ef21dfc34d8d811b421edc030809d075e15ec2be86050cba113c05e80cf04a609f4062831714ad033e1ef803100b6306c76280cf043205a2067ca8102122862062c03f0002002c11d827b1e4e149c3cd409d807e002c01c823b07da1de434d80610b5e006c003800100ae00240d48a63143e00c46b480f914ad026e01f80390002002c11d800901360ea41d784270b5e0fb400d87790d363604030857d089e027405e828b178902f6508876d14b9027609b8a2b144239fc0a18a0a813700fc01c805b0012002c137856f017a0f4c1e8809d14ae29045458c1b02a60d2c129809a817b00fc02b8009001616bc1f680070ef206a434d8a57125a2902006c49b093210fc0064039807200040048a5a811f00242548a76807719742ce846a8073002401c85230076023c05e80c503aa27fa062c0390a4600ec04780bd07be0024005803f04de15bc1348219029627da05ec009140200fc137800b0ade174c0b18a068147002405e408f8e360f1429183df001600fc137856f0ba6029c355845d011e36ec0bd408f801615bc01f826f014e1aac00480b9023a049201dc039001227f438d803a80d700240d8403b8a4601ac0048a75006205ac0048133007e0fbc00587791be2360401d8a4e8083002453e4039801200e41d08a788073082c00489fd1d1a0f7c01883c51b56343474f85e91b9e0bf2006c44101ad00260068039007e002c1d38009047626e40db82db0df20eac08a8d8d0d2215ea004c00d00120342006c08f0782002401c803f04de0104051808f07820f7c018800d007e080c0048039001609bc2b785d3014e1aac22e85d1018a01ec12980cf04fe1cdc6d0869b0efe26e45cb83ea819f0f7c43886ab078222fc327867a818b) (ReplayFast.packedGroup 6 0x11ac002815f8c2a192c665867a829b023401486ab06d6131c24783e3086e211c3278615099e19ea065c08d005202bc0a580cb033e2ffc21e808d0052032c1e08381074a27e405c40cb87823bfc70b8b1d07c6065c21b84b9019639dc235846d0e66135433a85f9029a029425b8174829b009400a414b811a09dc002410b821602da0a0c3e3032e1d0480a41058bea0f8c0c884bd1cf2041209fcccb003d04c669a801e8217164c00f4027846a036c11d802701b903a62b7826f0342112c33f836b069e1a5c0b540cb8be2110406587430929032e2208a528173174c05340ab8f6a047a01dc15f0bd9008e11b82a2803f001405c8023001a00ec0748de5003d00ee5f6800480470a84002c0050012008c1e2803b1b7626c40068011023e03a411c82470196392c085403b805602ac00680050012008c00880b901d200ec11c811e80770f1434981370076047a085c10b029620f2065c5d31baa13dc7cc403b9ef619a41a5803b0f5a07e44cf80cb1be902ae002808986c6002201dcf7b06963d42011c00501120022002c011021a03ec05c80e5047600141f180230076003409f8025086e21c41e0859d0e1200541c380ab014a136c7768672807710dc1e080110476156408680fb005212ec01f8017007636d2011c0e50172156401587e1023d0016072856f002202e40628023001a04c4015813f0c66174c00286ab0d0e12b4139413f847600fc4dc86f90dea363437587251b86136c4df8e170176052c200814d15d504c60088023001a0314072856f0476190c0d28183014e100401f8db10ba5008e072856f005200fc0c1802b002208ec05c89b90df236346e184db1c2e10144df80bb10e20f042ac80171b6a197437880c507b2043407d87150046015c1ef80211cee04fc2e981cf08be116c0a0870d0009008e07d88711c2e101408687150eca008c5dc8391022a13fc098830303ad060e07280b9002e386408f40e5821a03ec07280e88097012c4df8d971c7e13ac1d3873d07be4092072cbff09f60924072814e828f05bc4df8d971c7e0e9c1ef8ccc81cb0394016814682f708e414041118222094c6e541738b1e047a0b8c23d023d05ae1a38c7282d30dac33f885c82cf0d2c334831c82cb3c2c4b38d7282c7199433480d0827f10f41df412d827e404c368812c82ab04fc0aa810282c3053409c415d99960142002c26f0009038e0e180e2829f07a460981ec809713e42088de680030004025414b80020eda0a4c00107ad0176000805c8287000448d413d80021c4209cc001178504d600085a4826700047ca412f8002335a095c00119a504a600089c0824f00044ad41258002272a091c001136d047e0008c66823b0004498411980022bf208ac0011759043600089ac82130004560410380022ac2080c001160103f60008b6281f700044d740f98002334207ac001190d03c60008c3681d3000465c40e7800230ca070c00112f103760008af681b7000466140d7800226ca069c001198103460008cc6819f000465f40c780022be2062c0011969030e0008b5e8183000454e40bd80022cba05dc00116b902e60008cba816f000466240b380022eca058c00117ed02be0008cbc815b00045da40a38002256204ec001175d026e0008b9e812b00045c4408f800232da03cc001199101c60008bfa80db000466a406b8002270a034c001190901960008ae680b300046404057800231fa023c001184d01060008990807f0004533403d80022b3a01cc00115f500de0008934806726f43b6402b800232ca008c001186100360008bf48013000457a40078366031a001cc2502063112000c0030012010401482650012010401480b7000600041d1802b006626d405d8006800300340048003008200a41328009008200a4000800300560e8c05d89b5006602dc003cf570836107416885c90faa27940564001801200dc0208029030e001c0088001191a010401b8001001200a40c3803907de1de434d892d18b100e6020800100120f04014818700062a4401c40378012000c77180d0801b04d4001400b92be0032003c001008230a2001c0030002001c64a40038002002c01b80091ae2000c27d8563037d00e62558c8e806f2fb4005c0071926000c00584590011002e0208007001630a407e8dbc801701040038003001218cc2e98029016e0f4c26d8e17137e397c3bc869b1b02002c0e780fd1ef218140128039104e098c093852104a6208c43f81f1006d00e601280151c2e10144df87d710e218cc3ec82b5057e0b0415e80ad17c61c542908e7703ae01e422440378a4a05ca005c0090052061c5668d951671001e004800307820e8c0158dc51e3a18cc1ef803d0415000e0008003191a0004003800a802308ec008400780020f4c0018009011a00a426680370072001c763821501cd00e6004899d006f000c004808d07a600a40c38039006e3c6c07e8451185900e64d58008806f00240148187159a2b743668aee8017000c64a400781ea0022001c00303fe0022001c037000600e46708039006e000c6048039006e000c67a800b00120e8c01583db0732107401b80b701760f4c01f8f1b046a08140f2800700a5002e005803980120e8c01583db0732106c01b80b7017600e2005c037001202dc005800316110106046800880730f0c1f38706806f00241d1802b0176))) (q (q (ReplayFast.packedGroup 6 0x9c05a803a808722140844017867a37140058005002a005c01dc14700670f7c20683c102de1b0419e89bf006221c428884ed097e1e1404f40179b8a038c04b81091cda094c09a8d2e800b0044002800b8e36007a002c00b006600ec09f8119003e037400b800d000200d404b800500a203a201dc01f002e0034005803900660374665811906520004101872f023e0be4026834b02ce1d540bd4005801600cc09f811901ba005c0068001006a025c1348569045a026408d814103020012019c017001a000401a83890ed9002e00b800d000200d402d8097071200ec00585f5137e00cc06f899704b9002e01d8017001a000401a805b012e0e244df8d890066136c769808d00160284411400b8086002c09740438dce010c07c403b803e004400b800d00020ca46578ccb01ca00ac0478643009202ba00bc017004e00fc001801f01ca0044665805106aa023c7828008802f02e4013803f00061924072802b018a0d542148009002e00ec08f40b98712009c3b640b585520a9407f40b3814a007a024c0b31eb5004e02480128167012407640ad809202e2053c04902d101460248050814b01240ae40a38092029a050c0490285026e02482ec8133012414e40978092025a04ac0491881024602480f280230124008408d8092174a03ac0490ba901be024809480db01241b540478092011a01ec049007901ae0248c42805f1024208802f1c91018e0248bce80c31384041405d8902017435c86b30d7e233a02ec05d0d6e1af447c405d91961abc46640558d52194c27140538cce198c637404f800605fc2d540498d92007a021c23b016901060ac8111012100be02a80d4805b112c001813702aa2c8402e401380ca011c02c810701e9002e782812a8007007c11087e3005a00c40c883e31ed6043c00184bd0015000e020804304d23cc43f18de31aaa064439782f9005a00bc0188013052e0f8c024844316b60c046cf81cd092e10546658149023e00fc11a810f04d215a47b587bb009e0e9c1bc820703d60aac004801700c61be437887590eca0c7c00181631f8a03d2027cf1f070a265c2c040498fc609a40c8872f005a00c414b83e304ba0b4c2fd80f30a6a14fc1c18f1f076a1eec24f40418fc609a40c8872f00820ed43c78d53005a00c414b83e304ba0b4c2fd80f30a7e127c3dd8f1e80830f8c6fc83bd0c621f8c0178031052e3554024828701c20102024cd55077a18c43f1802f00620a5c0248037023a010602087e5132e09a42c04041887e0ef402040499aaa010c01f8ccb087e0ef431887e30062013c024812301ae036c02c8f050082034a027cccb087e0ef46a980a3013602b40938f05008202ca024cd55007e005c3f1801d09061bd4375804904061982024cccb087e0ef43188d550092049406c804101f101266aa803f002e120c37c8d8d087e0ef4318823b009203ec0868041905a0e1c1c18e4900821362024c7e3005e00c414b8d5502521f9403584db132e2d842c0806d00ea0412021c7c90976084421b87e3005a00c40c883c1053e1eec2f287cf08d5010628b850d074d002e34c800a805303dc4cc4027811a00a2002c103025a0402000c11f007e02340008005004e06847b58b1d0daa099200acc750081000600081a1001f009400a80a50142009c0648d691b56104400f83e504ca3dac13b82690e5e0c6c102816d054e003c0f54001804a04c40468027010a010c11a814f09f60004078823d0079010e0428009011a0044042804d00a61bdc6948043004a033409f8027080202340d0826502161a0405c4043810a013402986f91b420d2c0d0817f0086009c012808d10a22a54027804906f6079a029c0631dca006c0614043804a009c00f81131eae010c311404987c60094046804f00a60ccc02482ec809f0f8c0fc82eb04f20d941298048809b054c0ab80dc809306740414027811a00a40128049003e009c0428c611ae6350c65481df002a013409080bf02f1009e00f83e517fe01240468029004a018426d8385074609946f1826904ee009c4f2811f1b9208d400a8181026a0c142fd809901d60ba40a684a101960d2c078804f0079018600f8bff009201bc013c0dd011a039c0148027004a0994134827713ca372409a80150302027417c80610132045a037c01f17fe0234014802504ca378c13b89e5023e04d411a80150302026400480611d961be404a806f0159032e0a681b50e3a1a6c3898061019505360848ecb170504e60ad81388297042425380c681db1a6402840cb9d6e040a02ec1610e41012602482cb057e052c076856480930f041c083a51dfe385c58e808d0052009402482cd0196109402e814d0d56057c05c867706c1057e1e08eff07020e9470b82c9132e0b3458e802507ca065413687830b2216fc1de84d50cde11ac33a82dd02e905361e08eff07020e9470b80490592265c012808d01e6052c13687830b6d052e046800480bb009402480cb011a00a402e84c681970f8c0ce8d1880bb0f0477f8381074a385c02482c9132e023435584b902960cfc1a18bff01720f9476a404987820e041d28e17011a00a401280cb0d560dac02e80f30ba223140a6815f098e3b241f184370c22012473b81f711062304294808e82bf023401486ab06d60174462824f11721ae4002815f118d053604680290d560dac0a6824f0b16) (ReplayFast.packedGroup 6 0x84004400f800e000c0108015000a4014003800300b6022c006c02302ee0026013800f000f04fc003801f015a004c00483c51239002600380270012004c006801f015a0f940088025007200cc084814b04d2005c00c80f702a206e403f871f003a3baa012c007004e0024006801f015a0044194808100e200f403c84a70051004e003800d003e02b4004871b011500260038027001a007c056800906520204047400d8002004c01f800c8027001c00f80130159007e00380a3003e17140574011800e005406880b3004e005400880d3003e332c06d8025008e066a012c015004a000469a803f0161009e00d80110696047a011c015009d006e006801b011100260038003015a00240438c650bea1cbc4998e7904d217ec04982b28037001c00680030036007c05280ae80370054006801f07ca332c194801b01b6034c011802700b20134012803f00f9009e46187dd04a601bc01f4023802a00ec00180cf030206244dd809c8037007c00680b9000e003400f83290006332c051809100b6006c034808f009a015a00dc031001a007c1f28c0d0de2345c013808f00de094c4618cd903022d9c08a4007802a001c355813f0cfd001e00a86ab004600dc043813f0036072c0e980071b32019419883370e5e0112011c6ab00da006e00a8023000e07e40028011023e0d34015806502fa2174333803b01ba027400d82370a6611fa015c0150022047c1a68005006e1aac043813f027a05e405380750cca036a011c02b00be008a015c023002a000c7424023805e00ac01b80230116019c00f402f802a00ac00386ab005e357c0028055023e0f2c18983c503c2320a017c0070d5600ba015c0070d56000c0158d5f005f01742a680508057005401b808700ca047c008802b005e08dc0178037007e00441a6800703f214cc351402f802a00dc0438003018e129406e402b8022047c1a68005000e22f4189831503ba0b142644007802a1aac003802f0006007c260802b006a0172015c015006e00bc0e5802b002a00dc017801f1996000c35586490982021c032805310d100be01180370016022a011c037010a0152003c0370d56012400381c50081001e00a8037009201dc00886ab000e021c0e381bb0312018c13a80910a96218442a86bd10bd001e00a8037009201dc00886ab0046015426283cb048e001a011c037009201dc03986ab003e008c04583c513f215a40b2849300c214f40254023802a06040008085016200bc01180430f72025a024c6ab009201ec6af872f003d015601b808b00a901ee02480030d56007c03d869f02ca0f144fc810f0aca13a431a88ee80f709a404c4075802a1aac0bc8053014d015601b803f01410126355801f0e8a012429e8090808b1aac03a886710da1abc437404185de3bca01bc0371bc6007a01bc041157e01ec0208805046a02a403d80370d461be43ac8249008a004435580750e5e0be4767811e806f005403d8249008200443558037023a015408f867f069a21b4053885d00ea02442da84f705c501ee00a8064808b04fc00a803b00821aac06d8abf01ba047c00a815902c619fc4034041802a02a411a8011026e091c02280dd00761a8c37c87590492036c03d8041023d01ee00a8045048e037412480db007602ac05b4045849200541238005008a0f940be817f03121e72022c053002a1aac03a804480bf005412b4055802a0374331811880a3014428386bd0d6e23da028c50711921abc46340478476154201acd5f0e5d005600a80b50016022c1e0891d003d0086028800c802b007c00a80310069005601a8dab004221c40018f5d18ea0f9400a80470b5a20e2010c871078200d401883df18ea0cf43c6805f1d8a0084023809b0b51008601a88c3031e00841ef803110e20f04001813f011a02b402a826100f500d605a801f021a03ec04a803508c1017e00180831d8a1e3402f40b9807e004a05ac0a1007e02a601281308143000400640698b8a03e407a80690231027e045809780020422007c00307c61fe40078800806b00d41d3408b806a025a01fc08b007d0216042803e804b009401f405f81de017a030c3b900c1026e1f281da812b0f942bc409387ca0c62040c551002101be698801080d7112c09c4069995e0042021c04300210196002814880c700140a24051800a04ca026cf050021012e1f285be80930f9443a404780623a4201ec00501f900ee00280c280670014060402f800a02f2013c0050175008e00181971705005e1018010802b00c41ef839e802734e401f400f8102026a002c03b000a086c00f4005800a015c009800b0062007c0078035012e34d2007c013001e00fa009c027027e005c0058005002a0e9c009811e802b001400f8269021e0f940018015006224cc04988c30f1a3a3474887c3031e07042018377005d005e0028017008e37140248005002e011c6e2800b002a008c01980968047005c04a8005008e002c01e8015004600cc0314023800a011c071806f137e136c09d81710ce624cc0354017802e0004002802300d2080c005817300c9008e00b8001006a008c024c005002a0cf402540238092002c00b81a1000200d404b8e6d04a6047c004834b1f8602a40114049802e0004101808e802f04fc01d8005002a00cc01d801700e2080c6e2803e8077001402b40178016001400a80170086)) (q (ReplayFast.packedGroup 1 0x1400380030012006c000800b01ba027c016800c8003006c000800700060082004c0070006028400a805b000e000c002808b001e02c4035802302ee) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25831 : (runProg 6 (evenMask 217) (s25831,get4 s25831 0) p25831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h71 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4757 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1007,Z6726,Z1007,Z1007⟩,⟨Z2117,(R Z7467 u104 104),Z2117,Z2117⟩,(R u57 Z2949 57)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z5366,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6869,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2403,(R Z7770 u104 104),Z2403,Z2403⟩,(R Z3209 u94 94)⟩,⟨⟨Z596,Z5964,Z596,Z596⟩,⟨(R u85 Z1487 85),(R Z7015 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2600,Z7836,Z2600,Z2600⟩,Z3415⟩,⟨⟨Z724,Z6472,Z724,Z724⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z7299 u104 104),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2784,Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4886 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z6764,Z1035,Z1035⟩,⟨(R Z2219 u108 108),Z7486,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z434 65),(R Z5499 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6911,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2435,Z7786,Z2435,Z2435⟩,Z3258⟩,⟨⟨Z645,Z6034,Z645,Z645⟩,⟨Z1526,Z7179,Z1526,Z1526⟩,Z2645,Z3472⟩,⟨⟨Z777,Z6592,Z777,Z777⟩,⟨(R u98 Z1847 98),Z7364,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2836,Z3792⟩⟩,⟨⟨⟨Z175,(R Z5008 u56 56),Z175,Z175⟩,⟨(R u85 (R u82 Z1122 82) 85),Z6791,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 Z2316 101),(R (R Z7670 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z488,(R Z5743 u56 56),Z488,Z488⟩,⟨(R u91 Z1382 91),(R Z6938 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7804 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3286 u56 56)⟩,⟨⟨Z676,Z6086,Z676,Z676⟩,⟨(R u91 Z1597 91),Z7236,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2680,Z3563⟩,⟨⟨Z808,(R Z6614 u104 104),Z808,Z808⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z7380 u44 44) u108 108),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2886,Z3854⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5155 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u71 Z1184 71),Z6853,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2366,(R Z7702 u94 94),Z2366,Z2366⟩,Z3167⟩,⟨⟨(R u27 Z524 27),(R Z5819 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1404 27),(R Z6986 u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2563 u18 18),(R (R Z7820 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3337⟩,⟨⟨Z698,(R Z6317 u104 104),Z698,Z698⟩,⟨Z1651,(R Z7267 u104 104),Z1651,Z1651⟩,(R u101 Z2734 101),Z3617⟩,⟨⟨(R u82 Z924 82),(R (R Z6634 u44 44) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1998 101),(R Z7440 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2931 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4780 u8 8) u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,Z6748,Z1021,Z1021⟩,⟨(R u98 Z2152 98),(R (R Z7471 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u71 Z382 71),Z5424,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1235,Z6875,Z1235,Z1235⟩,⟨Z2412,(R Z7774 u104 104),Z2412,Z2412⟩,Z3221⟩,⟨⟨Z608,(R Z5988 u94 94),Z608,Z608⟩,⟨Z1502,(R (R Z7019 u44 44) u108 108),Z1502,Z1502⟩,⟨Z2618,Z7843,Z2618,Z2618⟩,Z3433⟩,⟨⟨(R u71 Z752 71),(R (R (R Z6508 u44 44) u94 94) u108 108),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1765,(R Z7335 u104 104),Z1765,Z1765⟩,Z2801,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4899 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),(R Z6771 u104 104),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z2278 37),(R (R Z7653 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z447 65),Z5601,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6917,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2443,Z7791,Z2443,Z2443⟩,Z3263⟩,⟨⟨Z660,(R Z6057 u94 94),Z660,Z660⟩,⟨(R u27 Z1564 27),Z7190,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2656,Z3486⟩,⟨⟨Z783,Z6599,Z783,Z783⟩,⟨(R u37 Z1879 37),Z7368,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2841,Z3811⟩⟩,⟨⟨⟨Z186,(R Z5047 u56 56),Z186,Z186⟩,⟨(R u85 (R u82 Z1128 82) 85),Z6825,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2325,Z7674,Z2325,Z2325⟩,(R u57 Z3118 57)⟩,⟨⟨Z495,(R Z5749 u56 56),Z495,Z495⟩,⟨(R u91 Z1387 91),Z6942,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7808 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3301⟩,⟨⟨Z680,(R Z6192 u94 94),Z680,Z680⟩,⟨Z1617,(R Z7244 u94 94),Z1617,Z1617⟩,Z2688,Z3572⟩,⟨⟨Z815,(R Z6619 u104 104),Z815,Z815⟩,⟨(R u101 Z1940 101),Z7392,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2894,Z3861⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5176,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z6857 u104 104),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨Z2374,(R (R (R Z7712 u44 44) u94 94) u108 108),Z2374,Z2374⟩,Z3178⟩,⟨⟨(R u91 Z550 91),(R Z5848 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z7002 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u82 Z2571 82),(R (R Z7824 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3352⟩,⟨⟨Z704,(R (R Z6321 u44 44) u108 108),Z704,Z704⟩,⟨(R Z1655 u94 94),(R Z7271 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u101 (R u85 Z2742 85) 101),Z3645⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R (R Z6646 u44 44) u108 108),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7454 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2936 121),(R Z4021 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4845 u8 8) u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1027 82),Z6755,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u98 Z2163 98),Z7475,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2975 121)⟩,⟨⟨Z390,Z5462,Z390,Z390⟩,⟨Z1243,Z6881,Z1243,Z1243⟩,⟨Z2421,(R (R Z7778 u44 44) u108 108),Z2421,Z2421⟩,Z3236⟩,⟨⟨(R Z616 u108 108),(R Z6000 u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1511,Z7023,Z1511,Z1511⟩,Z2626,Z3441⟩,⟨⟨(R u71 Z759 71),(R Z6572 u104 104),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1788 u36 36),Z7340,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2805,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6777,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u37 Z2287 37),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3075 u44 44)⟩,⟨⟨Z460,(R Z5689 u56 56),Z460,Z460⟩,⟨(R u82 Z1347 82),(R Z6924 u104 104),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2450,Z7796,Z2450,Z2450⟩,Z3268⟩,⟨⟨(R Z668 u69 69),(R Z6070 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z7195 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2672 u36 36) u56 56),Z3540⟩,⟨⟨(R Z798 u8 8),(R Z6605 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7372 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2850,Z3817⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5091,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z1140 82),(R Z6833 u94 94),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2350 u38 38),Z7680,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z506 u66 66),(R (R Z5764 u36 36) u56 56),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1393 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2503 57),(R Z7812 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3311⟩,⟨⟨Z684,Z6220,Z684,Z684⟩,⟨Z1626,Z7259,Z1626,Z1626⟩,Z2695,Z3596⟩,⟨⟨Z821,(R Z6623 u104 104),Z821,Z821⟩,⟨(R u37 Z1960 37),Z7428,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2906 u104 104),Z3868⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5191,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1202,(R Z6861 u104 104),Z1202,Z1202⟩,⟨Z2379,(R (R (R Z7716 u44 44) u94 94) u108 108),Z2379,Z2379⟩,Z3187⟩,⟨⟨(R u91 Z558 91),Z5852,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z7007,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2579 98),(R (R Z7828 u44 44) u108 108),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3372⟩,⟨⟨Z712,Z6328,Z712,Z712⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7275 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2758,Z3663⟩,⟨⟨(R u27 Z945 27),Z6715,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2067 57),Z7459,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2940 121),(R Z4107 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1031 82),Z6759,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2188,Z7481,Z2188,Z2188⟩,(R u121 Z2979 121)⟩,⟨⟨Z406,(R Z5484 u56 56),Z406,Z406⟩,⟨Z1249,(R Z6906 u94 94),Z1249,Z1249⟩,⟨Z2431,Z7782,Z2431,Z2431⟩,Z3245⟩,⟨⟨Z640,Z6016,Z640,Z640⟩,⟨Z1521,Z7032,Z1521,Z1521⟩,Z2639,Z3463⟩,⟨⟨Z766,Z6580,Z766,Z766⟩,⟨(R Z1813 u97 97),(R Z7349 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2830 u56 56),Z3780⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4933 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1110,(R Z6785 u104 104),Z1110,Z1110⟩,⟨(R u101 Z2307 101),(R Z7665 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z482,(R Z5734 u56 56),Z482,Z482⟩,⟨(R u91 Z1378 91),Z6929,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2464,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2464,Z2464⟩,Z3276⟩,⟨⟨Z672,(R (R Z6074 u44 44) u108 108),Z672,Z672⟩,⟨(R u91 Z1590 91),Z7229,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2676,Z3547⟩,⟨⟨(R Z803 u8 8),(R Z6609 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1895 101),(R Z7376 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2855,Z3830⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5143,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z6848 u104 104),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R Z2355 u38 38),(R (R (R Z7698 u44 44) u94 94) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z510 u66 66),(R (R Z5783 u36 36) u56 56),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1398 27),Z6979,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2537 u81 81) u97 97),(R Z7816 u104 104),(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3316⟩,⟨⟨Z688,(R Z6262 u104 104),Z688,Z688⟩,⟨Z1641,Z7263,Z1641,Z1641⟩,(R u37 Z2703 37),Z3603⟩,⟨⟨Z828,(R Z6627 u104 104),Z828,Z828⟩,⟨(R u37 Z1972 37),Z7432,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2911 u104 104),Z3879⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z5294 u56 56),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R Z1222 u8 8),(R (R Z6865 u44 44) u108 108),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2388,(R Z7720 u94 94),Z2388,Z2388⟩,Z3201⟩,⟨⟨(R Z588 u44 44),Z5872,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z7011 u104 104),Z1447,Z1447⟩,⟨(R u98 Z2584 98),(R (R Z7832 u44 44) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3378⟩,⟨⟨(R Z720 u94 94),(R Z6464 u104 104),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u98 Z1750 98),Z7287,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R Z2774 u38 38) u56 56),Z3690⟩,⟨⟨Z989,Z6722,Z989,Z989⟩,⟨(R u121 Z2102 121),(R Z7463 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2945 121),(R Z4733 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4761 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,Z6727,Z1008,Z1008⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R Z7468 u44 44) u108 108),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5369 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1230,Z6870,Z1230,Z1230⟩,⟨Z2404,(R Z7771 u104 104),Z2404,Z2404⟩,(R Z3210 u94 94)⟩,⟨⟨Z602,Z5972,Z602,Z602⟩,⟨(R u85 Z1493 85),(R (R Z7016 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2604,Z7837,Z2604,Z2604⟩,Z3417⟩,⟨⟨Z728,Z6488,Z728,Z728⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z7300 u44 44) u108 108),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2796,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4894 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1040,Z6767,Z1040,Z1040⟩,⟨(R Z2220 u108 108),Z7487,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z437 65),(R Z5503 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6913,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2437,Z7787,Z2437,Z2437⟩,Z3259⟩,⟨⟨Z650,Z6044,Z650,Z650⟩,⟨(R u27 Z1558 27),(R Z7180 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2647,Z3473⟩,⟨⟨Z778,Z6594,Z778,Z778⟩,⟨(R u98 Z1848 98),Z7365,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2837,Z3794⟩⟩,⟨⟨⟨Z177,(R (R Z5017 u36 36) u56 56),Z177,Z177⟩,⟨(R u85 Z1124 85),(R (R Z6822 u44 44) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2317 101),(R (R Z7671 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z489,Z5745,Z489,Z489⟩,⟨(R u91 Z1383 91),(R (R Z6939 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7805 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3288 u56 56)⟩,⟨⟨Z677,Z6088,Z677,Z677⟩,⟨(R u91 Z1598 91),(R Z7239 u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2682,Z3564⟩,⟨⟨Z810,(R Z6616 u104 104),Z810,Z810⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7384,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2887,Z3858⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5156 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6854,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2367,(R Z7703 u94 94),Z2367,Z2367⟩,Z3172⟩,⟨⟨(R u27 Z531 27),(R Z5839 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z6988 u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2565 u18 18) u34 34),(R (R Z7821 u44 44) u108 108),(R (R Z2565 u18 18) u34 34),(R (R Z2565 u18 18) u34 34)⟩,Z3339⟩,⟨⟨Z699,(R Z6318 u104 104),Z699,Z699⟩,⟨Z1652,(R Z7268 u104 104),Z1652,Z1652⟩,(R u101 (R u85 Z2736 85) 101),Z3620⟩,⟨⟨(R u82 Z927 82),(R (R Z6636 u44 44) u108 108),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7441 u94 94),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2932 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4792 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z6749,Z1022,Z1022⟩,⟨(R u98 Z2160 98),(R (R Z7472 u44 44) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z384 71),(R Z5439 u56 56),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1237,Z6876,Z1237,Z1237⟩,⟨Z2414,(R Z7775 u104 104),Z2414,Z2414⟩,Z3233⟩,⟨⟨(R Z613 u108 108),Z5994,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1504,(R (R Z7020 u44 44) u108 108),Z1504,Z1504⟩,Z2619,Z3434⟩,⟨⟨Z754,(R Z6512 u94 94),Z754,Z754⟩,⟨Z1782,(R (R Z7336 u44 44) u108 108),Z1782,Z1782⟩,Z2802,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4900 u8 8) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6772 u44 44) u108 108),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z2281 37),Z7654,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z450 65),(R Z5634 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z6920,Z1307,Z1307⟩,⟨Z2444,Z7792,Z2444,Z2444⟩,Z3264⟩,⟨⟨Z663,(R Z6060 u94 94),Z663,Z663⟩,⟨(R u27 Z1565 27),(R Z7191 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2662,Z3531⟩,⟨⟨Z787,Z6600,Z787,Z787⟩,⟨(R u37 Z1880 37),Z7369,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2843,Z3813⟩⟩,⟨⟨⟨Z187,(R Z5051 u56 56),Z187,Z187⟩,⟨(R u85 Z1131 85),Z6826,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2329,Z7675,Z2329,Z2329⟩,(R u121 Z3132 121)⟩,⟨⟨Z498,Z5750,Z498,Z498⟩,⟨(R u91 Z1388 91),Z6944,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2490 57),(R Z7809 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨Z681,Z6200,Z681,Z681⟩,⟨Z1620,(R Z7246 u94 94),Z1620,Z1620⟩,Z2690,Z3575⟩,⟨⟨Z817,(R Z6620 u104 104),Z817,Z817⟩,⟨(R u101 Z1941 101),Z7395,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2896,Z3863⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5187 u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1193 71),(R Z6858 u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2376,(R (R (R Z7713 u44 44) u94 94) u108 108),Z2376,Z2376⟩,Z3180⟩,⟨⟨(R u91 Z554 91),(R Z5849 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z7003,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2573 98),(R (R Z7825 u44 44) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3353⟩,⟨⟨Z706,(R (R Z6322 u44 44) u108 108),Z706,Z706⟩,⟨(R Z1656 u94 94),(R (R Z7272 u44 44) u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u101 (R u85 Z2745 85) 101),Z3649⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6664,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7455,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2937 121),(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4855 u8 8) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1028 82),(R Z6756 u104 104),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z2166 u108 108),Z7476,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z391,(R Z5468 u36 36),Z391,Z391⟩,⟨Z1244,Z6901,Z1244,Z1244⟩,⟨Z2424,(R (R Z7779 u44 44) u108 108),Z2424,Z2424⟩,Z3237⟩,⟨⟨(R Z617 u108 108),(R (R Z6002 u44 44) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1513,Z7025,Z1513,Z1513⟩,Z2627,Z3443⟩,⟨⟨(R u71 Z761 71),(R (R Z6574 u44 44) u108 108),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1799,(R Z7344 u94 94),Z1799,Z1799⟩,Z2806,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4907,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6781,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z2290 37),(R Z7661 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3076 u44 44)⟩,⟨⟨Z475,Z5691,Z475,Z475⟩,⟨(R u82 Z1348 82),(R (R Z6925 u44 44) u108 108),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2451,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2451,Z2451⟩,Z3270⟩,⟨⟨(R Z669 u69 69),(R Z6071 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1584 91),Z7196,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2673 u36 36) u56 56),Z3543⟩,⟨⟨(R Z799 u8 8),(R Z6606 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1889 101),(R Z7373 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2852,Z3820⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5111 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1148,(R Z6834 u94 94),Z1148,Z1148⟩,⟨(R Z2351 u38 38),Z7682,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z507 u66 66),(R (R Z5770 u36 36) u56 56),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1395 27),Z6976,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),(R Z7813 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨Z685,Z6222,Z685,Z685⟩,⟨Z1627,Z7260,Z1627,Z1627⟩,Z2696,Z3598⟩,⟨⟨Z823,(R Z6624 u104 104),Z823,Z823⟩,⟨(R u37 Z1961 37),Z7429,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2908 u104 104),Z3873⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5192,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z6862 u104 104),Z1203,Z1203⟩,⟨Z2380,(R (R (R Z7717 u44 44) u94 94) u108 108),Z2380,Z2380⟩,Z3195⟩,⟨⟨Z565,(R Z5869 u56 56),Z565,Z565⟩,⟨(R u91 Z1429 91),Z7008,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u82 Z2580 82),(R (R Z7829 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3373⟩,⟨⟨Z715,Z6338,Z715,Z715⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7276 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2760,Z3665⟩,⟨⟨(R u91 Z967 91),Z6716,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),Z7460,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121),(R Z4539 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4879 u8 8) u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z6760,Z1032,Z1032⟩,⟨Z2207,Z7482,Z2207,Z2207⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z411 1),(R Z5490 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1252,Z6908,Z1252,Z1252⟩,⟨Z2432,Z7783,Z2432,Z2432⟩,Z3246⟩,⟨⟨Z642,Z6018,Z642,Z642⟩,⟨Z1522,Z7034,Z1522,Z1522⟩,Z2641,Z3469⟩,⟨⟨(R u71 Z768 71),Z6589,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1814 u97 97),(R Z7350 u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2831 u56 56),Z3786⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4948 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1111,(R (R Z6786 u44 44) u108 108),Z1111,Z1111⟩,⟨(R u101 Z2310 101),(R (R Z7667 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3100⟩,⟨⟨Z484,Z5735,Z484,Z484⟩,⟨(R u91 Z1379 91),Z6934,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2465,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2465,Z2465⟩,Z3277⟩,⟨⟨Z673,(R (R Z6076 u44 44) u108 108),Z673,Z673⟩,⟨(R u91 Z1591 91),(R (R Z7231 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2677,Z3548⟩,⟨⟨Z805,(R Z6610 u104 104),Z805,Z805⟩,⟨(R u101 Z1896 101),(R (R Z7377 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2856,Z3833⟩⟩,⟨⟨⟨Z247,(R Z5144 u56 56),Z247,Z247⟩,⟨(R u85 Z1178 85),(R (R Z6849 u44 44) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2356,(R Z7699 u94 94),Z2356,Z2356⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z511 u66 66),(R (R Z5784 u36 36) u56 56),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1399 27),Z6980,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,(R Z7817 u104 104),Z2541,Z2541⟩,Z3317⟩,⟨⟨Z689,(R Z6264 u104 104),Z689,Z689⟩,⟨Z1642,Z7264,Z1642,Z1642⟩,(R u37 Z2708 37),Z3604⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z6628 u104 104),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u101 Z1995 101),(R Z7435 u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2914 57),Z3880⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z5320,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6866 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2389,(R Z7721 u94 94),Z2389,Z2389⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z589 u44 44),Z5954,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1450,(R Z7012 u104 104),Z1450,Z1450⟩,⟨(R u98 (R u82 Z2586 82) 98),Z7833,(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩,Z3380⟩,⟨⟨(R Z721 u94 94),(R (R Z6465 u44 44) u108 108),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u98 Z1752 98),Z7290,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2776 u38 38) u56 56),Z3691⟩,⟨⟨Z995,(R Z6723 u104 104),Z995,Z995⟩,⟨(R u121 Z2106 121),(R Z7464 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946,(R (R Z4741 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4764 u8 8) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1018 82),Z6728,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u98 Z2148 98),(R (R Z7469 u44 44) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z380 71),(R (R Z5378 u36 36) u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1233,Z6871,Z1233,Z1233⟩,⟨Z2406,(R Z7772 u104 104),Z2406,Z2406⟩,Z3211⟩,⟨⟨Z603,Z5982,Z603,Z603⟩,⟨(R Z1496 u94 94),(R (R Z7017 u44 44) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2606,Z7838,Z2606,Z2606⟩,Z3420⟩,⟨⟨(R Z745 u7 7),(R Z6500 u94 94),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z7301,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2797,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4896 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1070 85),(R Z6768 u94 94),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2221 u108 108),(R (R (R Z7636 u44 44) u94 94) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z441 65),Z5535,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6914,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2438,Z7788,Z2438,Z2438⟩,Z3260⟩,⟨⟨Z654,Z6054,Z654,Z654⟩,⟨(R u27 Z1559 27),(R (R Z7181 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2649,Z3475⟩,⟨⟨Z780,Z6596,Z780,Z780⟩,⟨(R u98 Z1860 98),Z7366,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2839,Z3799⟩⟩,⟨⟨⟨Z184,(R Z5038 u56 56),Z184,Z184⟩,⟨(R u85 Z1125 85),Z6823,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2320 101),(R (R Z7672 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z491,(R Z5747 u56 56),Z491,Z491⟩,⟨(R u91 Z1384 91),Z6940,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2485 u104 104),(R Z7806 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3292⟩,⟨⟨Z678,Z6094,Z678,Z678⟩,⟨Z1606,(R (R (R Z7241 u44 44) u94 94) u108 108),Z1606,Z1606⟩,Z2683,Z3566⟩,⟨⟨Z811,(R Z6617 u104 104),Z811,Z811⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7385,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2890,Z3859⟩⟩,⟨⟨⟨Z287,(R Z5168 u56 56),Z287,Z287⟩,⟨(R u85 Z1187 85),Z6855,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2368,(R Z7704 u94 94),Z2368,Z2368⟩,Z3173⟩,⟨⟨(R u91 Z544 91),(R Z5843 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R Z6990 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2568,(R (R Z7822 u44 44) u108 108),Z2568,Z2568⟩,Z3341⟩,⟨⟨Z701,(R Z6319 u104 104),Z701,Z701⟩,⟨(R Z1653 u94 94),(R Z7269 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u101 Z2738 101),Z3642⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z6642 u44 44) u108 108),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7442 u94 94),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 Z2933 121),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4809 u8 8) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,Z6752,Z1025,Z1025⟩,⟨(R u98 Z2161 98),(R (R Z7473 u44 44) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z385 71),Z5457,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1240,Z6878,Z1240,Z1240⟩,⟨Z2415,(R (R Z7776 u44 44) u108 108),Z2415,Z2415⟩,Z3234⟩,⟨⟨(R Z614 u108 108),Z5996,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,(R (R Z7021 u44 44) u108 108),Z1507,Z1507⟩,Z2621,Z3437⟩,⟨⟨(R u71 Z755 71),(R Z6528 u94 94),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1786 u36 36),Z7337,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2803,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4903 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6773,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 Z2284 37),Z7657,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z455,Z5636,Z455,Z455⟩,⟨(R Z1329 u18 18),(R Z6921 u94 94),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2445,Z7794,Z2445,Z2445⟩,Z3265⟩,⟨⟨(R Z665 u69 69),Z6066,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),Z7193,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2668 u36 36) u56 56),Z3538⟩,⟨⟨Z789,(R (R (R Z6602 u44 44) u104 104) u108 108),Z789,Z789⟩,⟨(R u37 Z1881 37),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2845,Z3814⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5052 u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1133 82),(R Z6830 u94 94),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2332,Z7676,Z2332,Z2332⟩,(R u121 Z3136 121)⟩,⟨⟨Z501,Z5751,Z501,Z501⟩,⟨(R u91 Z1389 91),Z6973,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2493 57),(R Z7810 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3304⟩,⟨⟨Z682,(R (R Z6206 u44 44) u108 108),Z682,Z682⟩,⟨Z1621,(R Z7257 u104 104),Z1621,Z1621⟩,Z2691,Z3577⟩,⟨⟨Z818,(R Z6621 u104 104),Z818,Z818⟩,⟨Z1958,(R Z7426 u104 104),Z1958,Z1958⟩,Z2898,Z3864⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5188 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1194 71),(R Z6859 u104 104),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2377,(R (R (R Z7714 u44 44) u94 94) u108 108),Z2377,Z2377⟩,Z3181⟩,⟨⟨(R u91 Z555 91),Z5850,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z7004,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 (R u82 Z2577 82) 98),(R (R Z7826 u44 44) u108 108),(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩,Z3355⟩,⟨⟨Z708,(R (R Z6323 u44 44) u108 108),Z708,Z708⟩,⟨Z1657,(R (R Z7273 u44 44) u108 108),Z1657,Z1657⟩,(R u101 (R u85 Z2746 85) 101),Z3651⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z6666,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7456,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2938 121),(R (R Z4033 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z4857 u8 8),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u82 Z1029 82),(R (R Z6757 u44 44) u108 108),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2170,Z7477,Z2170,Z2170⟩,(R u121 Z2977 121)⟩,⟨⟨Z396,(R (R Z5469 u36 36) u56 56),Z396,Z396⟩,⟨Z1246,Z6902,Z1246,Z1246⟩,⟨Z2429,(R (R Z7780 u44 44) u108 108),Z2429,Z2429⟩,Z3239⟩,⟨⟨Z618,(R (R Z6004 u44 44) u108 108),Z618,Z618⟩,⟨Z1515,Z7029,Z1515,Z1515⟩,Z2630,Z3446⟩,⟨⟨(R u71 Z764 71),(R (R Z6576 u44 44) u108 108),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1811,(R (R (R Z7346 u44 44) u94 94) u108 108),Z1811,Z1811⟩,(R Z2827 u56 56),Z3775⟩⟩,⟨⟨⟨Z141,Z4914,Z141,Z141⟩,⟨Z1095,(R Z6782 u94 94),Z1095,Z1095⟩,⟨(R u37 Z2291 37),(R Z7663 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3093⟩,⟨⟨Z480,(R Z5716 u36 36),Z480,Z480⟩,⟨(R Z1356 u94 94),Z6926,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2455,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2455,Z2455⟩,Z3271⟩,⟨⟨(R Z670 u69 69),(R Z6072 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1585 91),Z7199,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2674,Z3545⟩,⟨⟨(R Z801 u8 8),(R Z6607 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1891 101),(R Z7374 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2853,Z3823⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5138 u36 36),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z6835 u94 94),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R Z2353 u38 38),Z7683,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z508,(R (R Z5775 u36 36) u56 56),Z508,Z508⟩,⟨(R u27 Z1396 27),Z6977,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),(R Z7814 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3314⟩,⟨⟨Z686,Z6224,Z686,Z686⟩,⟨Z1628,Z7261,Z1628,Z1628⟩,Z2699,Z3599⟩,⟨⟨Z826,(R Z6625 u104 104),Z826,Z826⟩,⟨(R u37 Z1969 37),Z7430,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2909 u104 104),Z3874⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5264 u56 56),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R (R Z6863 u44 44) u108 108),Z1206,Z1206⟩,⟨Z2381,(R Z7718 u94 94),Z2381,Z2381⟩,Z3196⟩,⟨⟨Z570,(R Z5870 u56 56),Z570,Z570⟩,⟨(R u91 Z1430 91),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2581 98),(R (R Z7830 u44 44) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3375⟩,⟨⟨(R Z718 u94 94),Z6458,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7280,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2762,Z3666⟩,⟨⟨(R u91 Z971 91),Z6719,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121),(R Z4657 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4883 u8 8),Z88,Z88⟩,⟨Z1033,Z6761,Z1033,Z1033⟩,⟨Z2214,Z7483,Z2214,Z2214⟩,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z417 1),Z5491,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6909 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2433,Z7784,Z2433,Z2433⟩,Z3247⟩,⟨⟨Z643,Z6022,Z643,Z643⟩,⟨Z1524,Z7173,Z1524,Z1524⟩,Z2642,Z3470⟩,⟨⟨(R u71 Z770 71),Z6590,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1815 u97 97),(R Z7351 u94 94),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2833,Z3787⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4962 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1115,Z6787,Z1115,Z1115⟩,⟨(R u101 Z2311 101),(R (R Z7668 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z485,Z5736,Z485,Z485⟩,⟨(R u91 Z1380 91),(R Z6935 u94 94),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2471,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2471,Z2471⟩,Z3280⟩,⟨⟨Z674,Z6080,Z674,Z674⟩,⟨(R u91 Z1592 91),Z7232,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2678,Z3550⟩,⟨⟨Z806,(R Z6611 u104 104),Z806,Z806⟩,⟨(R u101 Z1901 101),(R (R Z7378 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2857,Z3839⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5146,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1180 71),Z6850,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2361,(R Z7700 u94 94),Z2361,Z2361⟩,Z3158⟩,⟨⟨(R u27 Z518 27),(R Z5807 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R Z6983 u94 94),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2542,(R (R Z7818 u44 44) u108 108),Z2542,Z2542⟩,Z3319⟩,⟨⟨Z690,Z6304,Z690,Z690⟩,⟨Z1649,(R (R (R Z7265 u44 44) u104 104) u108 108),Z1649,Z1649⟩,(R u101 Z2729 101),Z3613⟩,⟨⟨(R u82 Z920 82),(R (R Z6630 u44 44) u108 108),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1996 101),(R (R (R Z7437 u44 44) u94 94) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z5323 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6867 u44 44) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2394,(R Z7728 u94 94),Z2394,Z2394⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z590 u44 44),Z5956,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1457,(R Z7013 u104 104),Z1457,Z1457⟩,⟨(R u98 (R u82 Z2587 82) 98),Z7834,(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩,Z3401⟩,⟨⟨(R Z722 u94 94),(R (R Z6466 u44 44) u108 108),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u98 Z1755 98),(R Z7296 u94 94),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R Z2777 u38 38) u56 56),Z3692⟩,⟨⟨Z999,(R (R Z6724 u44 44) u108 108),Z999,Z999⟩,⟨(R u121 Z2109 121),(R Z7465 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57),(R Z4744 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4766 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1019 82),Z6729,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2150,(R (R Z7470 u44 44) u108 108),Z2150,Z2150⟩,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z381 71),(R Z5399 u56 56),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1234,Z6872,Z1234,Z1234⟩,⟨Z2407,(R Z7773 u104 104),Z2407,Z2407⟩,Z3219⟩,⟨⟨Z605,Z5984,Z605,Z605⟩,⟨Z1501,(R (R Z7018 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2616,Z7840,Z2616,Z2616⟩,Z3432⟩,⟨⟨(R Z749 u7 7),(R (R (R Z6506 u44 44) u94 94) u108 108),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7304,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2800,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4898 u8 8) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1072 85),Z6770,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2276,(R Z7652 u104 104),Z2276,Z2276⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z443 65),Z5591,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6915,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2439,Z7789,Z2439,Z2439⟩,Z3262⟩,⟨⟨Z656,Z6056,Z656,Z656⟩,⟨(R u27 Z1560 27),Z7182,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2651,Z3479⟩,⟨⟨Z781,Z6598,Z781,Z781⟩,⟨(R (R Z1869 u104 104) u108 108),Z7367,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2840,Z3810⟩⟩,⟨⟨⟨Z185,(R Z5043 u56 56),Z185,Z185⟩,⟨(R u85 (R u82 Z1127 82) 85),Z6824,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z2322 101),Z7673,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z492,(R Z5748 u56 56),Z492,Z492⟩,⟨(R u91 Z1385 91),Z6941,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7807 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3294⟩,⟨⟨Z679,Z6172,Z679,Z679⟩,⟨Z1608,(R Z7242 u94 94),Z1608,Z1608⟩,Z2686,Z3570⟩,⟨⟨Z812,(R Z6618 u104 104),Z812,Z812⟩,⟨(R u101 Z1939 101),Z7386,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2892,Z3860⟩⟩,⟨⟨⟨Z288,(R Z5174 u56 56),Z288,Z288⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2371,(R (R (R (R Z7705 u44 44) u94 94) u104 104) u108 108),Z2371,Z2371⟩,Z3174⟩,⟨⟨(R u91 Z548 91),(R Z5847 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z7001 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2570 98),(R (R Z7823 u44 44) u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3351⟩,⟨⟨Z702,(R Z6320 u104 104),Z702,Z702⟩,⟨(R Z1654 u94 94),(R Z7270 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u101 Z2740 101),Z3644⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z6644 u44 44) u108 108),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7453 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2935 121),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4834 u8 8) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1026 82),(R Z6753 u94 94),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2162,Z7474,Z2162,Z2162⟩,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z387 71),(R Z5460 u56 56),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1241,Z6879,Z1241,Z1241⟩,⟨Z2418,(R (R Z7777 u44 44) u108 108),Z2418,Z2418⟩,Z3235⟩,⟨⟨(R Z615 u108 108),(R Z5998 u104 104),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1509,Z7022,Z1509,Z1509⟩,Z2623,Z3439⟩,⟨⟨(R u71 Z758 71),(R Z6570 u104 104),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1787 u36 36),Z7339,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2804,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6776,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z2285 37),Z7658,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3052⟩,⟨⟨Z459,Z5656,Z459,Z459⟩,⟨(R Z1331 u18 18),Z6923,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2449,Z7795,Z2449,Z2449⟩,Z3267⟩,⟨⟨(R Z666 u69 69),Z6068,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),(R Z7194 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2670 u36 36) u56 56),Z3539⟩,⟨⟨Z796,(R (R (R Z6604 u44 44) u104 104) u108 108),Z796,Z796⟩,⟨(R u37 Z1885 37),(R Z7371 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2847,Z3816⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5084 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1134 82),(R (R (R Z6832 u44 44) u94 94) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2339,Z7679,Z2339,Z2339⟩,(R u121 Z3137 121)⟩,⟨⟨Z504,Z5752,Z504,Z504⟩,⟨(R u91 Z1390 91),(R Z6974 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2499 57),(R Z7811 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3306⟩,⟨⟨Z683,(R (R Z6208 u44 44) u108 108),Z683,Z683⟩,⟨Z1622,(R (R Z7258 u44 44) u108 108),Z1622,Z1622⟩,Z2692,Z3591⟩,⟨⟨Z820,(R Z6622 u104 104),Z820,Z820⟩,⟨(R u37 Z1959 37),(R (R Z7427 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2903,Z3866⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5189 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1201,(R Z6860 u104 104),Z1201,Z1201⟩,⟨Z2378,(R (R (R Z7715 u44 44) u94 94) u108 108),Z2378,Z2378⟩,Z3186⟩,⟨⟨(R u91 Z557 91),Z5851,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z7006,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2578,(R (R Z7827 u44 44) u108 108),Z2578,Z2578⟩,Z3359⟩,⟨⟨Z710,(R (R Z6324 u44 44) u108 108),Z710,Z710⟩,⟨(R Z1658 u94 94),(R (R Z7274 u44 44) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2753,Z3661⟩,⟨⟨(R u27 Z941 27),Z6693,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7458,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2939 121),(R Z4105 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4861 u8 8) u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1030 82),Z6758,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2181,Z7478,Z2181,Z2181⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z405 u104 104),(R Z5477 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1248,Z6905,Z1248,Z1248⟩,⟨Z2430,(R (R Z7781 u44 44) u108 108),Z2430,Z2430⟩,Z3240⟩,⟨⟨Z639,Z6014,Z639,Z639⟩,⟨Z1516,Z7031,Z1516,Z1516⟩,Z2632,Z3460⟩,⟨⟨(R u71 Z765 71),Z6578,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1812 u97 97),(R Z7347 u94 94),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2829 u56 56),Z3776⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4917 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1109,Z6784,Z1109,Z1109⟩,⟨(R u101 Z2304 101),(R Z7664 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3096⟩,⟨⟨Z481,Z5730,Z481,Z481⟩,⟨(R u27 Z1377 27),Z6928,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2460 u44 44),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3274⟩,⟨⟨Z671,(R (R Z6073 u44 44) u108 108),Z671,Z671⟩,⟨(R u91 Z1586 91),Z7200,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2675,Z3546⟩,⟨⟨(R Z802 u8 8),(R Z6608 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1892 101),(R Z7375 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2854,Z3824⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5140,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z6837 u94 94),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R Z2354 u38 38),Z7685,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z509 u66 66),(R (R Z5779 u36 36) u56 56),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1397 27),Z6978,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),(R Z7815 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3315⟩,⟨⟨Z687,(R Z6252 u94 94),Z687,Z687⟩,⟨Z1629,Z7262,Z1629,Z1629⟩,Z2700,Z3602⟩,⟨⟨Z827,(R Z6626 u104 104),Z827,Z827⟩,⟨(R u37 Z1970 37),Z7431,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2910 u104 104),Z3875⟩⟩,⟨⟨⟨(R u71 Z334 71),(R (R Z5273 u36 36) u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1212,(R (R Z6864 u44 44) u108 108),Z1212,Z1212⟩,⟨Z2382,(R Z7719 u94 94),Z2382,Z2382⟩,Z3198⟩,⟨⟨Z576,(R Z5871 u56 56),Z576,Z576⟩,⟨Z1446,(R Z7010 u104 104),Z1446,Z1446⟩,⟨(R u98 (R u82 Z2583 82) 98),(R (R Z7831 u44 44) u108 108),(R u98 (R u82 Z2583 82) 98),(R u98 (R u82 Z2583 82) 98)⟩,Z3376⟩,⟨⟨Z719,Z6460,Z719,Z719⟩,⟨(R u98 Z1749 98),Z7281,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2771,Z3689⟩,⟨⟨(R u91 Z980 91),(R Z6720 u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2100 121),(R Z7462 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2944 121),(R Z4659 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z4885 u8 8) u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1034,Z6762,Z1034,Z1034⟩,⟨(R Z2217 u108 108),Z7484,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z429,Z5492,Z429,Z429⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6910 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2434,Z7785,Z2434,Z2434⟩,Z3257⟩,⟨⟨Z644,Z6024,Z644,Z644⟩,⟨Z1525,(R Z7177 u94 94),Z1525,Z1525⟩,Z2644,Z3471⟩,⟨⟨Z773,Z6591,Z773,Z773⟩,⟨(R Z1817 u97 97),(R Z7362 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2834,Z3789⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4998 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1117 u18 18) u21 21),Z6790,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z2313 101),(R (R Z7669 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z486,Z5737,Z486,Z486⟩,⟨(R u91 Z1381 91),Z6937,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2477,(R Z7803 u104 104),Z2477,Z2477⟩,Z3283⟩,⟨⟨Z675,Z6085,Z675,Z675⟩,⟨(R u91 Z1596 91),Z7234,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2679,Z3551⟩,⟨⟨Z807,(R Z6612 u104 104),Z807,Z807⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7379 u44 44) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2858,Z3841⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5150 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1182 71),Z6851,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2362,(R Z7701 u94 94),Z2362,Z2362⟩,Z3166⟩,⟨⟨(R u27 Z522 27),(R Z5812 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),(R (R (R Z6985 u44 44) u94 94) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2552,(R (R Z7819 u44 44) u108 108),Z2552,Z2552⟩,Z3326⟩,⟨⟨Z691,(R Z6308 u94 94),Z691,Z691⟩,⟨Z1650,(R Z7266 u104 104),Z1650,Z1650⟩,(R u101 Z2732 101),Z3614⟩,⟨⟨(R u82 Z922 82),(R (R Z6632 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7438 u94 94),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2930 121),Z3882⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z5333,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6868 u44 44) u108 108),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2398,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2398,Z2398⟩,(R Z3208 u94 94)⟩,⟨⟨Z592,Z5962,Z592,Z592⟩,⟨(R Z1469 u21 21),(R Z7014 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2594,Z7835,Z2594,Z2594⟩,Z3413⟩,⟨⟨(R Z723 u94 94),(R (R Z6467 u44 44) u108 108),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7298,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R (R Z2779 u38 38) u56 56),Z3694⟩,⟨⟨Z1006,Z6725,Z1006,Z1006⟩,⟨(R Z2112 u97 97),(R Z7466 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2948 57),(R (R Z4747 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25831 ok25831)
