import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s36205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8707863083279293595668) (lf 57349)) (node (lf 99517413531813) (lf 837768496066019380) (lf 9445795937305731367006) (lf 99517413531813)) (node (lf 113812943986823) (lf 7822284270745919422504) (lf 113812943986823) (lf 113812943986823)) (node (lf 61029808136231) (lf 135805256138832) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1171471) (lf 3195211) (lf 1071978767440527454) (lf 1171471)) (node (lf 59926672416805) (lf 1117010368419266646) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 1144024268192858158) (lf 14966972559) (lf 14966972559)) (node (lf 16980484301) (lf 8191075021639542636556) (lf 16980484301) (lf 16980484301))) (node (node (lf 2080579607) (lf 3375481) (lf 7305703376888051138596) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 8264852999531353325596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 1135032463845720164) (lf 14698569883) (lf 14698569883)) (node (lf 16980582645) (lf 8707908114877520871436) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 878304192522305566) (lf 127550328799300) (lf 88521357615255)) (node (lf 4362444829) (lf 9371909845535072895004) (lf 4362444829) (lf 4362444829)) (node (lf 53332690018337) (lf 990890334245060628) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139548161054703836) (lf 990869989521752078) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335431) (lf 3490079) (lf 90170288963620) (lf 1335431)) (node (lf 6912598055) (lf 954865384912748602) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 7822203208151649861676) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 1153057310131617900) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088335) (lf 3211609) (lf 7305703374689027883040) (lf 5436088335)) (node (lf 129753983254668) (lf 1135032463510175844) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327135043605) (lf 8265006138411358617658) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718415) (lf 7305703363693911605260) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 3539327) (lf 1062939679261327396) (lf 5972893717)) (node (lf 1466519) (lf 9297915703657241051164) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 9298194964217533874272) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 84671925354510) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 109964250382376) (lf 108857557385286) (lf 1318945)) (node (lf 8523341883) (lf 6862945487022662680606) (lf 8523341883) (lf 8523341883)) (node (lf 106390194929471083827036192) (lf 1112485875721568288) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9408965512754617893054) (lf 9445777878926756741134) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 1153018271965904944) (lf 4630618117)) (node (lf 7046766629) (lf 1008913531800387648) (lf 7046766629) (lf 7046766629)) (node (lf 1794187) (lf 8265006130714777223212) (lf 1794187) (lf 1794187)) (node (lf 136904835899561) (lf 693635715870916620) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3514795) (lf 1071944679626932256) (lf 10134659219)) (node (lf 1071961176731410574) (lf 900812294651707416) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 103367511432038939215151126) (lf 8412724206189379584058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 130857723297968) (lf 1071933684510654476) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 8043492070650799079562) (lf 1135014318682636312) (lf 96762392510512) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 8412499009715336232988) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034719) (lf 98415686582284) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 8560009904213916385294) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 837764098019508268) (lf 122052099637328) (lf 123705863954589)) (node (lf 8657575985) (lf 1144024267119116318) (lf 8657575985) (lf 8657575985)) (node (lf 15772442787) (lf 1071944680231256096) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002337) (lf 8117288049742616723476) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 891803995751956615) (lf 3440961) (lf 122056126218320) (lf 891803995751956615)) (node (lf 3959808045) (lf 138551888011388) (lf 3959808045) (lf 3959808045)) (node (lf 15906480269) (lf 8412724198492798189612) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 891797398010511372) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 999887084515426336) (lf 83418980840614172431630340)) (node (lf 11879702697) (lf 1026930676404617240) (lf 11879702697) (lf 11879702697)) (node (lf 66526426865689) (lf 1144024269400817728) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056419) (lf 1152998479011381260) (lf 2056419) (lf 2056419))) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 1062946276331094064) (lf 86322065875085)) (node (lf 137451705688242) (lf 900825489059872796) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202699612375) (lf 806234502782550030) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 792711605648752654) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235063971) (lf 1135014320024813612) (lf 1153049056546455632) (lf 15235063971)) (node (lf 1597507) (lf 6862999535715749363752) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 108863664209988) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162371) (lf 81369229721620) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286727) (lf 3293455) (lf 891800697484918816) (lf 286727)) (node (lf 99517413499013) (lf 954870335466537012) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 9371810772940340330536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 135805524607056) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927828394254614662) (lf 3342667) (lf 1153051257314738284) (lf 927828394254614662)) (node (lf 3020201997) (lf 1026943873429831776) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 9371972905825460846638) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 9445453618654073847820) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893331) (lf 3473785) (lf 8707655926492527198244) (lf 10268893331)) (node (lf 1098979476296319140) (lf 9371657643955939688476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817045) (lf 1144050658216755320) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549861) (lf 693635716005134350) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 1008913529518686238) (lf 129749620555844) (lf 88521357582479)) (node (lf 8389042221) (lf 9298167905236374257692) (lf 8389042221) (lf 8389042221)) (node (lf 53332555800657) (lf 12013748292) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138711704186634747998) (lf 1071934784022380558) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1062939682348564516) (lf 1597579)) (node (lf 15503532199) (lf 1008913531397734458) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063703106) (lf 7084360466799689891884) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1621361843598311464) (lf 6051171644292049518604) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 663565) (lf 3195229) (lf 8191147090228696973344) (lf 663565)) (node (lf 7449485359) (lf 1135033563021803622) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 1035937877941076026) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040960233) (lf 8191147079233580695564) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715631349909) (lf 878288798956634136) (lf 1071946878650351652) (lf 101715631349909)) (node (lf 1368215) (lf 7084324429206577840156) (lf 1368215) (lf 1368215)) (node (lf 139103322218701) (lf 806225706555179020) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926621024345) (lf 1044919785475604494) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 4362346527) (lf 1008898684836642856) (lf 1062958370958999622) (lf 4362346527)) (node (lf 12953575611) (lf 8264916051025648255006) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 891811143248035872) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841345) (lf 792718206745051156) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 120956614574148) (lf 10000375941)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448837) (lf 954873083708735532) (lf 5436448837) (lf 5436448837)) (node (lf 136904835670185) (lf 666609715228344332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3539301) (lf 8560181050895361425440) (lf 14161240211)) (node (lf 26941189365801) (lf 900814493674995736) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 9371954898024021098554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 8117459182130410602508) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 878294296783290396) (lf 1044931877553078320) (lf 1286173)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 135799081992204) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 6493992582353198022670) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893785) (lf 109964250415148) (lf 140746079010896) (lf 106113677893785)) (node (lf 141300197744817) (lf 6641602578033813061672) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520101) (lf 98417297195044) (lf 59930162520101) (lf 59930162520101)) (node (lf 17249067233) (lf 8781370836397368541204) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1171595) (lf 3195205) (lf 140747824169040) (lf 1171595)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8486529189186280128556) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845590572) (lf 999883789067599884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516339658901) (lf 3162479) (lf 8560280130087163756576) (lf 99516339658901)) (node (lf 12953460909) (lf 1144024266716463128) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987481624) (lf 1026937276695609428) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1859763) (lf 1062926485121859596) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682645) (lf 1026906486276390940) (lf 999895880608448560) (lf 121506840682645)) (node (lf 4362559533) (lf 1026930676673052700) (lf 4362559533) (lf 4362559533)) (node (lf 8265145767599913156766) (lf 98415820800014) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 8707655914397899292686) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528357437477) (lf 878307492130979886) (lf 999920069864292440) (lf 55528357437477)) (node (lf 1728707) (lf 8412526037910170271784) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 16576544836) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 891794095449096212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 999887088542007328) (lf 9518817198302440767492)) (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646790) (lf 1117002670025932840) (lf 1646790) (lf 1646790)) (node (lf 9076870068535266394310) (lf 135804584968280) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 122893) (lf 3260753) (lf 738678305187987488) (lf 122893)) (node (lf 97318390243469) (lf 1135030260728823904) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 9297996781644673400884) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 738667310608580620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3219847) (lf 1062939679261229092) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 6862945485923151052828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 9150593983432754987092) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 666610815545278478) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 1135014319085289502) (lf 1071977664975962180) (lf 87421577519247)) (node (lf 11658900736126495326236) (lf 9298185919634883772444) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 53332555735073) (lf 16577151064) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358985951) (lf 1152999578523074574) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 891809493577941040) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1116994971498381370) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 9297969755648862617644) (lf 1925325) (lf 1925325)) (node (lf 16712016103) (lf 639588118269378572) (lf 16712016103) (lf 16712016103))) (node (node (lf 401441) (lf 3162463) (lf 9445525687243228184608) (lf 401441)) (node (lf 97318524477583) (lf 1144052856904466556) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960574963860) (lf 8412670162993851039802) (lf 120960574963860) (lf 120960574963860)) (node (lf 16040927409) (lf 9445525676248111906828) (lf 16040927409) (lf 16040927409))) (node (node (lf 101165338640532) (lf 878304192119652376) (lf 8560289139485441769508) (lf 101165338640532)) (node (lf 4362543157) (lf 8412490002516081475612) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 1112477078286237708) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643491687329514818043960) (lf 6051252710184853962766) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830173) (lf 1035935127954047016) (lf 1153030364848652358) (lf 6509830173)) (node (lf 12819325103) (lf 7822257243650597011486) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 135800424103968) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590881) (lf 999883789604470804) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 122887) (lf 3473719) (lf 130852219371588) (lf 122887)) (node (lf 128105521160357) (lf 117661167542358) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241755205) (lf 1035937877001551916) (lf 6241755205) (lf 6241755205)) (node (lf 893035) (lf 8117234002149041668108) (lf 893035) (lf 893035))) (node (node (lf 46730922074131) (lf 3457383) (lf 87966836457504) (lf 46730922074131)) (node (lf 4362477615) (lf 9371720692151699734552) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348821) (lf 9371972912422530613306) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 8781541968785162420236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241394717) (lf 878297595318222876) (lf 8191246178216592326704) (lf 6241394717)) (node (lf 12416524441) (lf 900822190524940316) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 1044933529236733964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 8117306060842591354894) (lf 17114816747) (lf 17114816747))) (node (node (lf 864779649745649816) (lf 1008900880973979692) (lf 1071977664975962192) (lf 864779649745649816)) (node (lf 141300197695649) (lf 8412490009113151242280) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139018789) (lf 1153019921904435236) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751809) (lf 8117306064141126238228) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9887797121271134789636) (lf 3342661) (lf 140747824169048) (lf 9887797121271134789636)) (node (lf 7315267629) (lf 1117009265149542484) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944442740780) (lf 1153006176398475276) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136348821) (lf 3285391) (lf 8707863089876363362336) (lf 117110136348821)) (node (lf 483379) (lf 8265105198911463276568) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 1035945575461994582) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 8560280119092047478796) (lf 8389599349) (lf 8389599349))) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 8781650074967428808752) (lf 990879889489084564)) (node (lf 3959857181) (lf 1144024266984898588) (lf 3959857181) (lf 3959857181)) (node (lf 9371950412022486253726) (lf 1062947927880466446) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719085) (lf 78070694838286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 1008901983371526190) (lf 1062971565098647640) (lf 88255274378863047984037892)) (node (lf 11953868503918561476612) (lf 7084387486198430908456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041039229092) (lf 129754385449028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1153009475872882720) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1144021519816441908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647245) (lf 9298167911833444024360) (lf 647245) (lf 647245)) (node (lf 9076870067985174806694) (lf 1112516666208354398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 270351) (lf 3359063) (lf 8707601881097975398432) (lf 270351)) (node (lf 96768634421388) (lf 1035953271707844708) (lf 96768634421388) (lf 96768634421388)) (node (lf 51133264076869) (lf 1026930678283665460) (lf 51133264076869) (lf 51133264076869)) (node (lf 13503584176538181550126) (lf 8707601870102859120652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642887) (lf 3383707) (lf 90165859713060) (lf 14429642887)) (node (lf 1515671) (lf 8264898035527627112476) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726983196) (lf 9372081013107238862932) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1040503) (lf 8707529813608332689422) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 878300894658461736) (lf 1062977062656868420) (lf 122608365592719)) (node (lf 4362592303) (lf 9298275991627431346204) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 129754385825900) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106334) (lf 8781641049076476379150) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 303109) (lf 3195179) (lf 999895884635029552) (lf 303109)) (node (lf 2751782949) (lf 1144021520219095098) (lf 2751782949) (lf 2751782949)) (node (lf 1925327) (lf 8412553061706957799468) (lf 1925327) (lf 1925327)) (node (lf 16712016101) (lf 8559928838321111941132) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3318163) (lf 990879885126303776) (lf 1204243)) (node (lf 131404458745999) (lf 7822122132363240767512) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 9371900854828492554298) (lf 134155184283796) (lf 134155184283796)) (node (lf 17248919729) (lf 990868890010025996) (lf 17248919729) (lf 17248919729))) (node (node (lf 102815008792731) (lf 963877532842246168) (lf 9445777891021384646692) (lf 102815008792731)) (node (lf 4362543145) (lf 9371720694350722990108) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 98415686483980) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284664) (lf 720654011073822734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6510092321) (lf 1144021519011135528) (lf 8781650087062056714310) (lf 6510092321)) (node (lf 17114325167) (lf 9297996769550045495326) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 1062947929088426016) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421467232) (lf 6493974571253223391252) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 11208351879) (lf 3309885) (lf 1044943975536721990) (lf 11208351879)) (node (lf 1044931881915957412) (lf 125357748936804) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6241755149) (lf 9150539918246993887276) (lf 6241755149) (lf 6241755149)) (node (lf 16846266603) (lf 720660612170121228) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3309929) (lf 1062937480238071840) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 900825488791437336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332287348761) (lf 954873085050912832) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007251) (lf 999876089399083020) (lf 2007251) (lf 2007251))) (node (node (lf 6241361933) (lf 878307490923020316) (lf 96762929479728) (lf 6241361933)) (node (lf 1531963) (lf 8486340029205837201436) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1153019920293822476) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 8781388847497343172622) (lf 16846119099) (lf 16846119099))) (node (node (lf 1008911880453062808) (lf 1035935128222482476) (lf 1071978764487606352) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 900815594260381736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 64328208785445) (lf 98418102501424) (lf 64328208785445) (lf 64328208785445)) (node (lf 17249018081) (lf 792714903646765076) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 918820095354028164) (lf 3260743) (lf 1071977667928899676) (lf 918820095354028164)) (node (lf 368653) (lf 1008923977362178134) (lf 368653) (lf 368653)) (node (lf 14966972615) (lf 9150422825756193669166) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639725) (lf 7305631306099873546252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 8781695102167609573408) (lf 7822230218758660702340)) (node (lf 1466531) (lf 6346391615862070296604) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 1135030264822464608) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 8560289126291302236172) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 878294296917508126) (lf 1062958370958917700) (lf 1302559)) (node (lf 8389091357) (lf 9298113862040845713436) (lf 8389091357) (lf 8389091357)) (node (lf 70925010329693) (lf 806234503185203220) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 1062927584633323534) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552483) (lf 1035935128356700206) (lf 9445732885811436437596) (lf 95119098552483)) (node (lf 1630279) (lf 8412553059507934543912) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 135802974240838) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178765) (lf 990873288056700948) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 738678310154043424) (lf 155653)) (node (lf 95119098552453) (lf 878304193998700596) (lf 9445795942803289505896) (lf 95119098552453)) (node (lf 127008023060679) (lf 8265006128515753967656) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 129749620490291) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3154370575) (lf 3244363) (lf 1153043560733343838) (lf 3154370575)) (node (lf 3288702989) (lf 1135024766928781398) (lf 3288702989) (lf 3288702989)) (node (lf 16040714383) (lf 8265096203806836424750) (lf 16040714383) (lf 16040714383)) (node (lf 16980484269) (lf 8560009903114404757516) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838675991) (lf 3408249) (lf 792723699739787300) (lf 5838675991)) (node (lf 101716973625493) (lf 8412426952121298173980) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 1144039663100477540) (lf 16846119067) (lf 16846119067)) (node (lf 16712114405) (lf 8781695091172493295628) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 878307491057238046) (lf 129749620490308) (lf 88521357615247)) (node (lf 8389140525) (lf 8412724189696705167388) (lf 8389140525) (lf 8389140525)) (node (lf 70925010329681) (lf 98417297801252) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609204256988) (lf 999877188910710798) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597575) (lf 3522847) (lf 990882088310505508) (lf 1597575)) (node (lf 11342766243) (lf 954870335869190202) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 8412499018511429255212) (lf 876623) (lf 876623)) (node (lf 66527500738601) (lf 5460875833932270125068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219407) (lf 3227993) (lf 792721500716531744) (lf 5436219407)) (node (lf 1062946280693858444) (lf 1144039659006836836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632900) (lf 9298023806540972556346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718383) (lf 792710505600253964) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 3277185) (lf 1071946878650286116) (lf 5972959257)) (node (lf 1564839) (lf 6420241642551826022428) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 9298276029010826690656) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023655) (lf 84671925452814) (lf 2023655) (lf 2023655))) (node (node (lf 2214846493) (lf 954855489308098600) (lf 990900775847329862) (lf 2214846493)) (node (lf 4228243487) (lf 7084306415907579953182) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929469984315408416) (lf 87965494042656) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 2105473) (lf 8781713106670514438158) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 108861986488388) (lf 2483200005)) (node (lf 7046832169) (lf 1026926277485690944) (lf 7046832169) (lf 7046832169)) (node (lf 1925259) (lf 9150449846254446313516) (lf 1925259) (lf 1925259)) (node (lf 16712016073) (lf 5903624713299868942348) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 3375461) (lf 1153009474127560736) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 6641602569237720039448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 8486511182484352008250) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753462198448) (lf 1152998479011282956) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 8043618172539944263818) (lf 1144021517937393688) (lf 96762929381424) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 9150368772665060474908) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 76973800554508) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 8707583856803861233678) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910169) (lf 878304193461829676) (lf 127550328864848) (lf 106113677910169)) (node (lf 8657575969) (lf 9298113863140357341214) (lf 8657575969) (lf 8657575969)) (node (lf 8634112179769926238370) (lf 98417297096740) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002305) (lf 8191075026037589147668) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 335897) (lf 3522881) (lf 127553684439120) (lf 335897)) (node (lf 1342130966160048162) (lf 138551888470140) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 129757137707148) (lf 9150593961442522431532) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792478821) (lf 84671791235084) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371656237060) (lf 3260781) (lf 1062937480238137376) (lf 83418980840616371656237060)) (node (lf 12953460911) (lf 1035937875659374616) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 9298167925027583557696) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 990868890010189836) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230805) (lf 963877533110681628) (lf 1071953475720052784) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 9298023790048298139676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 792711603165724686) (lf 122610245099679) (lf 122610245099679)) (node (lf 8658067565) (lf 8117360104038119899150) (lf 8658067565) (lf 8658067565))) (node (node (lf 1017911383462019235) (lf 1144021519279570988) (lf 1071986461069115472) (lf 1017911383462019235)) (node (lf 565315) (lf 7084360464600666636328) (lf 565315) (lf 565315)) (node (lf 130307766132963) (lf 5369266227) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227907) (lf 81369766592532) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548871) (lf 3391763) (lf 87971265642528) (lf 548871)) (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 954873083440300072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 130853897093200) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 927837190347636870) (lf 3178833) (lf 6493992592248802672672) (lf 927837190347636870)) (node (lf 7315234853) (lf 1035951072684589152) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 7084387492795500675124) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 6493992581253686394892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3506553) (lf 90165322743844) (lf 10671562903)) (node (lf 1098979476296319124) (lf 6346436651858344083484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1144052857240010876) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 5903624714399380570126) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 1026907585788018718) (lf 140746079010884) (lf 105014166282383)) (node (lf 8389042205) (lf 9371954881531346681884) (lf 8389042205) (lf 8389042205)) (node (lf 70925010313305) (lf 16577151044) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711704186634747966) (lf 1152999578523009038) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1071946881603321892) (lf 1335443)) (node (lf 11745419427) (lf 1026922978950807610) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 900818893063749676) (lf 1695949) (lf 1695949)) (node (lf 1621361843598295080) (lf 6493893502061884063756) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 3288604685) (lf 3244381) (lf 8560081971703559094304) (lf 3288604685)) (node (lf 7449468967) (lf 1144040762276560998) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785941) (lf 1135017069743407162) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248936173) (lf 8560081960708442816524) (lf 17248936173) (lf 17248936173))) (node (node (lf 828750302635278484) (lf 878294296514854936) (lf 8191345250811324891172) (lf 828750302635278484)) (node (lf 2023591) (lf 900814493943431196) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 98416626597900) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943320) (lf 1062934183985119246) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509830175) (lf 1008913530189774888) (lf 1071965570347958342) (lf 6509830175)) (node (lf 12953575599) (lf 8412490003615593103390) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 87966299349024) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 84672328007700) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 122056126218308) (lf 11074117765)) (node (lf 128104984289447) (lf 1135014321366990912) (lf 128104984289447) (lf 128104984289447)) (node (lf 6241787981) (lf 963880282963492908) (lf 6241787981) (lf 6241787981)) (node (lf 9150634525732254580904) (lf 7305577262904345001996) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 8707755003485306273824) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 7822194189957278826520) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 8486529196882861523002) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958547) (lf 8191246158425383026700) (lf 958547) (lf 958547))) (node (node (lf 2214830101) (lf 774704907143184412) (lf 1062946276330995760) (lf 2214830101)) (node (lf 12953526441) (lf 900818891990007836) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 1112510063635562508) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 738668408778031118) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938201) (lf 954870334929666092) (lf 999920069864292432) (lf 123705863938201)) (node (lf 141300197744801) (lf 6862963506918730334248) (lf 141300197744801) (lf 141300197744801)) (node (lf 55531981545509) (lf 990890335318802468) (lf 55531981545509) (lf 55531981545509)) (node (lf 17249067201) (lf 9445453623052120358932) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1269899) (lf 3227973) (lf 120956614574168) (lf 1269899)) (node (lf 3288703013) (lf 1008922877850550356) (lf 3288703013) (lf 3288703013)) (node (lf 5436465167) (lf 9150611975841031946284) (lf 5436465167) (lf 5436465167)) (node (lf 13429720636300764741676) (lf 1044919785341386764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525703317) (lf 3211631) (lf 8707854082677108604960) (lf 117108525703317)) (node (lf 12953460905) (lf 7896161310237346398232) (lf 12953460905) (lf 12953460905)) (node (lf 1794139) (lf 1035944475950366804) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 1071933684510818316) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 1026927927893983260) (lf 1062946276331159600) (lf 121506840682637)) (node (lf 4362559517) (lf 1035937875927810076) (lf 4362559517) (lf 4362559517)) (node (lf 9371954918371161194654) (lf 135799216144398) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 8781442890692871716878) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528894308389) (lf 109964250431534) (lf 1062970465587003480) (lf 55528894308389)) (node (lf 1859779) (lf 9150395800859894513704) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 12013207620) (lf 134705812644005) (lf 134705812644005)) (node (lf 3514795) (lf 81369766690836) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 1044923084815794208) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1035935128759353396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15570903238) (lf 1135017068535447592) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266394278) (lf 135805256138840) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214715405) (lf 3293521) (lf 8117306070738196004896) (lf 2214715405)) (node (lf 130304007577765) (lf 1135030264486920288) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 8265006135112823734324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538450182222) (lf 8117306059743079727116) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 3391869) (lf 1071946878650187812) (lf 14429642899)) (node (lf 1515699) (lf 7084306414808068325404) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 9298167936022699835476) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 666610816082149390) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 1144021518340046878) (lf 1044957166320730180) (lf 105014032031887)) (node (lf 11658900736126092673052) (lf 9371972895929856196636) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 70925010313249) (lf 120958292803676) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887647) (lf 8191345238716696985614) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3457321) (lf 96767358664752) (lf 1089541)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 7084387488397454164012) (lf 1679499) (lf 1679499)) (node (lf 15638257865) (lf 639588118806249484) (lf 15638257865) (lf 15638257865))) (node (node (lf 663585) (lf 3211615) (lf 891800691847757856) (lf 663585)) (node (lf 105015240155279) (lf 6346382606463792283672) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364884) (lf 8486457139288823463994) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248936113) (lf 891789696731480076) (lf 17248936113) (lf 17248936113))) (node (node (lf 101165808427158) (lf 878307490654584856) (lf 8781650068370359042084) (lf 101165808427158)) (node (lf 3825639465) (lf 8486276978811053899804) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 806234502648332300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445145505848) (lf 6493974567954688507918) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4362346521) (lf 1116985075893731368) (lf 8560280150977884684358) (lf 4362346521)) (node (lf 12819325087) (lf 7896044219945569435678) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 135800424169504) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 1062934184387772436) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 581639) (lf 3506487) (lf 140747824169028) (lf 581639)) (node (lf 128105521225897) (lf 123158724870211) (lf 128105521225897) (lf 128105521225897)) (node (lf 7315497029) (lf 1117002670294368300) (lf 7315497029) (lf 7315497029)) (node (lf 909419) (lf 8191020978444014092300) (lf 909419) (lf 909419))) (node (node (lf 29139004497941) (lf 3539303) (lf 990879885126402080) (lf 29139004497941)) (node (lf 3288703017) (lf 900818891721572376) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882133) (lf 9298194943326812946490) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 9445624755439914237964) (lf 2023669) (lf 2023669))) (node (node (lf 1946329101) (lf 878300893853155356) (lf 8560181059691454447664) (lf 1946329101)) (node (lf 16711622825) (lf 7822257242551085383708) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 1112516660705427468) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 8191093037137563779086) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008894837821505688) (lf 1008913530458210348) (lf 1153042459476590672) (lf 1008894837821505688)) (node (lf 141300197630113) (lf 8486276985408123666472) (lf 141300197630113) (lf 141300197630113)) (node (lf 64328745918533) (lf 98418102403120) (lf 64328745918533) (lf 64328745918533)) (node (lf 17249050849) (lf 8560027921910960783380) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 95118293049477) (lf 3162439) (lf 999920073890840668) (lf 95118293049477)) (node (lf 368677) (lf 1117009268907638868) (lf 368677) (lf 368677)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 6051252709085342334988) (lf 15906726117) (lf 15906726117))) (node (node (lf 6641530511650192507012) (lf 3309935) (lf 8781650066171335786528) (lf 6641530511650192507012)) (node (lf 417811) (lf 9150548914451132366872) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 1117010368754810966) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 8707854071681992327180) (lf 8121131109) (lf 8121131109))) (node (node (lf 990879889489084556) (lf 1134992877333479452) (lf 108857020432452) (lf 990879889489084556)) (node (lf 8389091381) (lf 8265096193911231774748) (lf 8389091381) (lf 8389091381)) (node (lf 1843297) (lf 1071955127135223822) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 990869989521653774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 1153043558988234840) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 900822191330246696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1062977070778040484) (lf 135805524607044) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227913) (lf 1062930883168305172) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 792723704705843236) (lf 1597573)) (node (lf 1368103) (lf 864793392365174842) (lf 1368103) (lf 1368103)) (node (lf 745549) (lf 9298194933431208296488) (lf 745549) (lf 745549)) (node (lf 1908841) (lf 1153049059969204328) (lf 1908841) (lf 1908841))) (node (node (lf 401423) (lf 3408215) (lf 8781388857392947822624) (lf 401423)) (node (lf 129754184655012) (lf 1117018061242564708) (lf 129754184655012) (lf 129754184655012)) (node (lf 51133264076821) (lf 1135017069340753972) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943847) (lf 8781388846397831544844) (lf 16040943847) (lf 16040943847))) (node (node (lf 1253401) (lf 3408255) (lf 990882084149657636) (lf 1253401)) (node (lf 2023609) (lf 8412471988117571960860) (lf 2023609) (lf 2023609)) (node (lf 105181121531399715726917660) (lf 9150593984532266614870) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974951) (lf 720660612304338958) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 878304193193394216) (lf 1153049056546455620) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929471084095537232) (lf 130853897453678) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099734106302) (lf 9445723835731228196878) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 565253) (lf 3244331) (lf 1044931880908816432) (lf 565253)) (node (lf 3288670245) (lf 109964250579008) (lf 3288670245) (lf 3288670245)) (node (lf 1794243) (lf 9150422824656682041388) (lf 1794243) (lf 1794243)) (node (lf 15638241481) (lf 8707502790911056789516) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 3375457) (lf 999887084515262496) (lf 1543675923)) (node (lf 855780697969049742) (lf 8264843990133075312664) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 8265105217603160948794) (lf 1761367) (lf 1761367)) (node (lf 17248886961) (lf 999876089398984716) (lf 17248886961) (lf 17248886961))) (node (node (lf 120407194837147) (lf 1008913529116033048) (lf 9445795905419894161444) (lf 120407194837147)) (node (lf 4362543129) (lf 6862972507520915324956) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 891811141905858572) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1121531563521933496) (lf 720654011610693646) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87046201075363972919820312) (lf 878297596391964716) (lf 9445777909713082318918) (lf 87046201075363972919820312)) (node (lf 17114325151) (lf 9371783745845017919518) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 1112518861070893088) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421467200) (lf 720657308803399700) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 13355835527) (lf 3326269) (lf 1062958374046236742) (lf 13355835527)) (node (lf 1044936279962468516) (lf 126457260564582) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315496973) (lf 9298113870836938735660) (lf 7315496973) (lf 7315496973)) (node (lf 16040943843) (lf 738675010679635980) (lf 16040943843) (lf 16040943843))) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 1071944679627030560) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 954873082366558232) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 1026930679088971840) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007219) (lf 1044912086343876620) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 109961632899100) (lf 990888681219424304) (lf 88521223397525)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 140202833862863) (lf 1153057303689166860) (lf 140202833862863) (lf 140202833862863)) (node (lf 9372081034554964132026) (lf 792711604306575374) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1335331) (lf 1116987274916986924) (lf 1153043558988234832) (lf 1335331)) (node (lf 1153027620231053472) (lf 8412499016312405999656) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 107598678076773038304280612) (lf 135801497845808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249018049) (lf 792714904183635988) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 918828891447050372) (lf 3293511) (lf 1153042461221716060) (lf 918828891447050372)) (node (lf 892973) (lf 1026938372113596502) (lf 892973) (lf 892973)) (node (lf 16040714439) (lf 954873083842953262) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 720652911562194956) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957683957892) (lf 3506547) (lf 8781713116566119088160) (lf 7822230220957683957892)) (node (lf 1466515) (lf 6862900449926877265948) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 1144037464077221984) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8707863078881247084556) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551816850933027094542) (lf 878296495940796446) (lf 5906235460) (lf 10551816850933027094542)) (node (lf 4362510381) (lf 9371900838335818137628) (lf 4362510381) (lf 4362510381)) (node (lf 53332690051105) (lf 806241100255068180) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975724) (lf 1071934784022282254) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99517145063587) (lf 1116999921649516590) (lf 9445795936206219739228) (lf 99517145063587)) (node (lf 12027736550504854511682) (lf 9150422822457658785832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 1112516664597741638) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1062930883168370708) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 792721505682587680) (lf 286725)) (node (lf 125905692598437) (lf 878307492533633076) (lf 9445804950002544263272) (lf 125905692598437)) (node (lf 118210990497927) (lf 9150449844055423057960) (lf 118210990497927) (lf 118210990497927)) (node (lf 108203214755541699262988326) (lf 129754385449040) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9961593105864873598982) (lf 3260747) (lf 1062977065743908968) (lf 9961593105864873598982)) (node (lf 7315267629) (lf 1144031966183538774) (lf 7315267629) (lf 7315267629)) (node (lf 1513262256791076940) (lf 8412724199592309817390) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 15906480301) (lf 8707583855704349605900) (lf 15906480301) (lf 15906480301))) (node (node (lf 5838659603) (lf 3424633) (lf 8191147092427720228900) (lf 5838659603)) (node (lf 134702322458773) (lf 9150296715071022415900) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 1117019164847833190) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114389) (lf 8781713105571002810380) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 109964250300446) (lf 130849266335812) (lf 105014166282395)) (node (lf 8389140509) (lf 8486511165991677591580) (lf 8389140509) (lf 8389140509)) (node (lf 53332689952801) (lf 98418103107632) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 1044913185855504398) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3244321) (lf 999889287565262884) (lf 1204363)) (node (lf 11745435815) (lf 963877535123947578) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 9150368781461153497132) (lf 745539) (lf 745539)) (node (lf 1621361843598311524) (lf 693632417335984140) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 270349) (lf 3277145) (lf 792721501253402656) (lf 270349)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 954873084648259642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407411994799) (lf 792710506137124876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84628054252200188107210772) (lf 3309953) (lf 1153011673150914596) (lf 84628054252200188107210772)) (node (lf 1564823) (lf 6641602571436743295004) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 806222408020246540) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 990876589947060238) (lf 2023639) (lf 2023639))) (node (node (lf 2214846489) (lf 954870334661230632) (lf 999907975236288582) (lf 2214846489)) (node (lf 8523341871) (lf 9297915704756752678942) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 98417028661280) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841401) (lf 9445795893325266255886) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 10335420484) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 1026927930309902400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8634058124478226382986) (lf 9298023798844391161900) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712016041) (lf 6051198665889813790732) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161191059) (lf 3391845) (lf 891800692518862880) (lf 14161191059)) (node (lf 1071961176664227982) (lf 6862963498122637312024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 9150593969139103825978) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753462165680) (lf 891789697402585100) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 8043618171440365453450) (lf 878288799225069596) (lf 990888681219326000) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 9297942725255005323292) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 135799081926668) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 8781370833098833657870) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954585) (lf 878307491996762156) (lf 129749620555856) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 9298167906335885885470) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 135800692441124) (lf 1876069) (lf 1876069)) (node (lf 17249067257) (lf 8560009907512451268628) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1188972293469028356) (lf 3547567) (lf 129752707727440) (lf 1188972293469028356)) (node (lf 1342130966965370924) (lf 139651399639166) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 9298167914032467279916) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429613) (lf 84671791300620) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 3309933) (lf 1153009474127724576) (lf 99516071190675)) (node (lf 106114751766697) (lf 1117002668952191000) (lf 106114751766697) (lf 106114751766697)) (node (lf 12691792317210438565912) (lf 9371954901322555981888) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056371) (lf 999876089399148556) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 1008892087766876188) (lf 1153018270220681264) (lf 121506572230797)) (node (lf 137451504287898) (lf 954873082634993692) (lf 137451504287898) (lf 137451504287898)) (node (lf 140202699579551) (lf 806241099852414990) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658067549) (lf 8191147080333092323342) (lf 8658067549) (lf 8658067549))) (node (node (lf 1351717) (lf 878300895061114926) (lf 1153051255569743952) (lf 1351717)) (node (lf 581699) (lf 900818892795314216) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 12013142084) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260675) (lf 990873288056537108) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3490067) (lf 87971265708064) (lf 286739)) (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1026930677478359080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 135805658841168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354310794) (lf 3211601) (lf 738678304382681120) (lf 927837191354310794)) (node (lf 59926403915789) (lf 1117015862219309152) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 900822192135553076) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 738667309266403340) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3539321) (lf 990882084149559332) (lf 10268893319)) (node (lf 1098977826827436180) (lf 6420223628153316507676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605853) (lf 8265105231896812109908) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 6051198666989325418510) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 1035935127282958366) (lf 1044956066809086020) (lf 122606352326799)) (node (lf 8388976669) (lf 8486529180390187106332) (lf 8388976669) (lf 8388976669)) (node (lf 53332555800609) (lf 12013748304) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138711704186634616894) (lf 990869989521817614) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1153011674896138276) (lf 1597587)) (node (lf 15503515811) (lf 1026927929907249210) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 7822230229749414133804) (lf 1679555) (lf 1679555)) (node (lf 15638257893) (lf 639588117464072204) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436088333) (lf 3277149) (lf 8707655924293503942688) (lf 5436088333)) (node (lf 7449600047) (lf 1135043458626453624) (lf 7449600047) (lf 7449600047)) (node (lf 134705007206549) (lf 1144024268998164538) (lf 134705007206549) (lf 134705007206549)) (node (lf 16040960177) (lf 8707655913298387664908) (lf 16040960177) (lf 16040960177))) (node (node (lf 87971199107220) (lf 878296495538143256) (lf 8560280132286187012132) (lf 87971199107220)) (node (lf 9076653869361316282518) (lf 7822194192156302082076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 135800021942284) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 1071941383239876622) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53330676293663) (lf 1026913083346157608) (lf 1153030364848586822) (lf 53330676293663)) (node (lf 12953575583) (lf 9150359766565317345310) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 98417028759584) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023808577) (lf 84672328106004) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 127553684439108) (lf 11074183301)) (node (lf 101716705222821) (lf 1144021520621748288) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315529805) (lf 1008916279237279788) (lf 7315529805) (lf 7315529805)) (node (lf 1925227) (lf 666609716033650700) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3408231) (lf 8781541979780278698016) (lf 1220629)) (node (lf 35737416622121) (lf 9150359763266782461976) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553853078) (lf 9150611983537613340730) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958515) (lf 8560181039900245147660) (lf 958515) (lf 958515))) (node (node (lf 51129505521685) (lf 878296495806578716) (lf 1071953475719954480) (lf 51129505521685)) (node (lf 12953526425) (lf 9371756723147742019612) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 999897532962947084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 738668409583337486) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 963877534184423468) (lf 1044956066809086032) (lf 123708011454621)) (node (lf 106115288670369) (lf 7084324435803647606824) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930430971973) (lf 999897534573559844) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050873) (lf 738671707312914452) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155085) (lf 3260741) (lf 122056126218328) (lf 1155085)) (node (lf 401453) (lf 1026937272601968724) (lf 401453) (lf 401453)) (node (lf 6375989319) (lf 9298185928430976794668) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845393964) (lf 1062934183850901516) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 99516071190661) (lf 3244399) (lf 8781641058972081029152) (lf 99516071190661)) (node (lf 864788446912544936) (lf 8265096191712208519192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 1144030867007455316) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 1152998479011446796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572181645) (lf 1035913685531148316) (lf 8191345257408394657840) (lf 121506572181645)) (node (lf 8389140539) (lf 1117002669220626460) (lf 8389140539) (lf 8389140539)) (node (lf 9371954918371161129118) (lf 1044933529370951694) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 9445525677347623534606) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528894341157) (lf 954870335063883822) (lf 1153042459476590680) (lf 55528894341157)) (node (lf 55531042086981) (lf 9297969753449839362088) (lf 55531042086981) (lf 55531042086981)) (node (lf 134706081079461) (lf 16576610372) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 990873288056635412) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1062937483325308960) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1116999922052169780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15570903238) (lf 1144024267790204968) (lf 15570903238) (lf 15570903238)) (node (lf 9076843046387410583718) (lf 135805524607064) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288457229) (lf 3342673) (lf 8191093047033168429088) (lf 3288457229)) (node (lf 130304007577741) (lf 1144037463741677664) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 9298023803242437673012) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 8191093036038052151308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 3416479) (lf 891802891542118436) (lf 10671546503)) (node (lf 1564857) (lf 900812294920142876) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726983244) (lf 9298185950421209350228) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298276040562678857908) (lf 8117234003248553295886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 878296496611885096) (lf 1062971565098647620) (lf 122606218076303)) (node (lf 1564735) (lf 9150620974244193681436) (lf 1564735) (lf 1564735)) (node (lf 70925010280529) (lf 135804451242076) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358756543) (lf 8560280120191559106574) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3522857) (lf 96767358730288) (lf 106501)) (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 900822191598682156) (lf 1695939) (lf 1695939)) (node (lf 15638257833) (lf 8117206980551277395980) (lf 15638257833) (lf 15638257833))) (node (node (lf 663601) (lf 3277151) (lf 87966299488288) (lf 663601)) (node (lf 131403519221903) (lf 6641530511643681980440) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154714497172) (lf 9150539925943575281722) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248919785) (lf 76971183210508) (lf 17248919785) (lf 17248919785))) (node (node (lf 101165808427156) (lf 109964250251288) (lf 8707908128071660404772) (lf 101165808427156)) (node (lf 3825639449) (lf 9150359765465805717532) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344028) (lf 806241099718197260) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284712) (lf 720654010268516366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830169) (lf 1116999921246863400) (lf 8781641079862801956934) (lf 6509830169)) (node (lf 17114325179) (lf 8264979101420431556638) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 1112510064977739808) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889394241) (lf 1071941383642529812) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 108861986570310) (lf 4764852231)) (node (lf 828759099802173604) (lf 123158725681248) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5167947789) (lf 1135017068803883052) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 8707529812508821061644) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3178857) (lf 999887084515360800) (lf 46731190542357)) (node (lf 4362477613) (lf 9150395792063801491480) (lf 4362477613) (lf 4362477613)) (node (lf 48934106603545) (lf 9298276008120105762874) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056437) (lf 76971720179724) (lf 2056437) (lf 2056437))) (node (node (lf 51129237020685) (lf 837755301926486044) (lf 8781541988576371720240) (lf 51129237020685)) (node (lf 16711622809) (lf 8264979100320919928860) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 1062947927746248716) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816699) (lf 8560027918612425900046) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079196) (lf 1026915282369413164) (lf 1044957166320730192) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 9297933724652820332584) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 64328745918501) (lf 135801497747504) (lf 64328745918501) (lf 64328745918501)) (node (lf 17249050817) (lf 8781388850795878055956) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 112711552966797) (lf 3211591) (lf 1044956070164627548) (lf 112711552966797)) (node (lf 3020201997) (lf 1135023667417153620) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 16980484331) (lf 6493974566855176880140) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 9445732852826087604256) (lf 7822122132367603810436)) (node (lf 1482931) (lf 9150593950447406153752) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 1144031966519083094) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 8781641047976964751372) (lf 8121131093) (lf 8121131093))) (node (node (lf 990878240020267148) (lf 1135014318951071772) (lf 990900775847247940) (lf 990878240020267148)) (node (lf 3959791645) (lf 8412670146501176623132) (lf 3959791645) (lf 3959791645)) (node (lf 53332690051161) (lf 98416626663444) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224653533) (lf 999877188910612494) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 1026916381881040942) (lf 1062977062656868440) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 7822257249148155150376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099005867797004452) (lf 130853897093188) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293449) (lf 1071938082557263892) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 90170288799780) (lf 1138823)) (node (lf 3154452519) (lf 878307492936286266) (lf 3154452519) (lf 3154452519)) (node (lf 876621) (lf 9298275998224501112872) (lf 876621) (lf 876621)) (node (lf 66527500755045) (lf 1071986465699643500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 663567) (lf 3424599) (lf 9445471644047699640352) (lf 663567)) (node (lf 1062946280693858444) (lf 1117018065000661092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1144024268595511348) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 9445471633052583362572) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 3441023) (lf 999889283538616356) (lf 2214797333)) (node (lf 1564851) (lf 8486258964412544385052) (lf 1564851) (lf 1564851)) (node (lf 105181121517887267174711324) (lf 9298167937122211463254) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974935) (lf 738675010813853710) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 864783491928686632) (lf 1071986461069115460) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 106390194929471084095537184) (lf 806234503990509600) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881521099733975230) (lf 8707863079980758712334) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1062946279418331184) (lf 1409392645)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 15638241449) (lf 8781289767206029213708) (lf 15638241449) (lf 15638241449))) (node (node (lf 5570207763) (lf 3440993) (lf 1044923081460056096) (lf 5570207763)) (node (lf 1071961176731410598) (lf 6641584554839210524696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232775721031) (lf 9150548933142830039098) (lf 52232775721031) (lf 52232775721031)) (node (lf 140753462198504) (lf 1044912086343778316) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 120409073901723) (lf 1026904287253135384) (lf 9445804912619148918820) (lf 120409073901723)) (node (lf 8120705081) (lf 7822203199355556839452) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1112497969007476748) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 8117288046444081840142) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357631641) (lf 810742500255236140) (lf 8781713137456840015942) (lf 88521357631641)) (node (lf 1581121) (lf 954873082769211422) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 1071944679626792992) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 720657309608706068) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 10335486032) (lf 13355901063)) (node (lf 1044936280432255142) (lf 136352864755832) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15906611405) (lf 8265105209906579554348) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 792718206208180236) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 1153009474127659040) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 963880281621315608) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 1117002671636545600) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 1062926485121794060) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397517) (lf 109964250284060) (lf 999895880608383024) (lf 88521223397517)) (node (lf 1007675) (lf 9297996768450533867548) (lf 1007675) (lf 1007675)) (node (lf 123710025097375) (lf 806232303759261710) (lf 123710025097375) (lf 123710025097375)) (node (lf 2072701) (lf 7305703364793423233038) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1116999921515298860) (lf 1062977062656868432) (lf 303139)) (node (lf 9445602264933327044768) (lf 8486285992607378423848) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598382910851810972958756) (lf 990890336124108848) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17248821441) (lf 8117360107336654782484) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 918828892453707914) (lf 3342663) (lf 1044957169676255326) (lf 918828892453707914)) (node (lf 7315234829) (lf 1035945575126450262) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 1026930677881012270) (lf 13893165199) (lf 13893165199)) (node (lf 15906676941) (lf 720652912099065868) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230220957885309060) (lf 3539315) (lf 9445795903220870905888) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 1035953272043389028) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 8781650055176219508748) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613844549646) (lf 878297595452440606) (lf 120952453726276) (lf 10551960982613844549646)) (node (lf 4362510365) (lf 8265105201110486532124) (lf 4362510365) (lf 4362510365)) (node (lf 53332690018385) (lf 98416223453204) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153060609606975708) (lf 891790796914212878) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517413499043) (lf 1135014320159031342) (lf 8707908159957497610334) (lf 99517413499043)) (node (lf 12027664488512300269574) (lf 9297996775047603634216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 122057803939920) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260685) (lf 1153002877057957908) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 87971265544224) (lf 155655)) (node (lf 125906229469349) (lf 109964250480692) (lf 9445804952201567518828) (lf 125906229469349)) (node (lf 127007083520135) (lf 9298023796645367906344) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 129750358917200) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783713206178758790) (lf 3293515) (lf 1071986464021921900) (lf 783713206178758790)) (node (lf 59926672416781) (lf 1026943869671735392) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 9150611976940543574062) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 8781370831999322030092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3449251) (lf 8560081973902582349860) (lf 5838725143)) (node (lf 828761849185206420) (lf 9297870667660967264284) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810525) (lf 1144040762612105318) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 9445795892225754628108) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 954870333990141982) (lf 140746078945348) (lf 122606352326811)) (node (lf 3557138461) (lf 9150593952646429409308) (lf 3557138461) (lf 3557138461)) (node (lf 70925010329633) (lf 135801498452016) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023726687) (lf 1062927584633421838) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1044925283839049764) (lf 1335435)) (node (lf 11342766215) (lf 1008908580441292858) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 6862999537914772619308) (lf 876635) (lf 876635)) (node (lf 1621353597059760168) (lf 5903597691702104670220) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 401421) (lf 3178845) (lf 8117360113933724549152) (lf 401421)) (node (lf 3288719375) (lf 1117019164512288870) (lf 3288719375) (lf 3288719375)) (node (lf 102762974726248130400632852) (lf 1026930678686318650) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 8117360102938608271372) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929301) (lf 878287699444989976) (lf 990882084149723172) (lf 88520954929301)) (node (lf 2023615) (lf 6862963500321660567580) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 1112467182681440268) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 999883789201817614) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 963877533915988008) (lf 1044943972181082182) (lf 35736342749209)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212065) (lf 87968916733984) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 720660612706992148) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 10335486020) (lf 4630814725)) (node (lf 97318121824421) (lf 1035935129564659776) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 6493920523659648335884) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403111059) (lf 3457381) (lf 8117459193125526880288) (lf 10403111059)) (node (lf 1450033) (lf 7084324427007554584600) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 9298167921729048674362) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753327947952) (lf 891789697939456012) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 8043618172539877081226) (lf 756690508633669660) (lf 999895880608284720) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 98415686647820) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523833403) (lf 9445453619753585475598) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 109962706640940) (lf 130849266401360) (lf 123708011454623)) (node (lf 106115691323553) (lf 6420241649148895789096) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 891811143516471332) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969537) (lf 8707583860102396117012) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1155211) (lf 3178821) (lf 130852219371600) (lf 1155211)) (node (lf 1342130966965354530) (lf 139651400097918) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 9371954890327439704108) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590604) (lf 990876589812842508) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108525670547) (lf 3342701) (lf 8191345248612301635616) (lf 117108525670547)) (node (lf 11879686313) (lf 1135017067461705752) (lf 11879686313) (lf 11879686313)) (node (lf 12691900403601495457816) (lf 1008922878186094676) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1859795) (lf 1044912086343942156) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 990888681219489840) (lf 88521223348365)) (node (lf 4362559541) (lf 1008916278163537948) (lf 4362559541) (lf 4362559541)) (node (lf 9371954918371161194702) (lf 98415820701710) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389501021) (lf 8560081961807954444302) (lf 8389501021) (lf 8389501021))) (node (node (lf 29140078370853) (lf 878304193596047406) (lf 1153052355081388112) (lf 29140078370853)) (node (lf 1630403) (lf 8264952085320225423400) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 7986610244) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293443) (lf 1062930883168206868) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3522835) (lf 990879889287249952) (lf 548883)) (node (lf 6641602578041397330052) (lf 1026919680415924276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15570903238) (lf 1035937876733116456) (lf 15570903238) (lf 15570903238)) (node (lf 131407143297191) (lf 140749501890640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 7305649331493499338784) (lf 7600842271574514024582)) (node (lf 7315234829) (lf 1117015865977405536) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 8264979113515059462196) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 738667310071709708) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429659287) (lf 3187075) (lf 1044925280483311652) (lf 14429659287)) (node (lf 516147) (lf 6641584557038233780252) (lf 516147) (lf 516147)) (node (lf 68725987057749) (lf 9150548947436481200212) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 6493920524759159963662) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 1116999920575774750) (lf 1062970465587003460) (lf 122608365609119)) (node (lf 11658630516849915559964) (lf 9150611967044938924060) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 70925010313297) (lf 16577151056) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711701987074490430) (lf 1044913185855569934) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597603) (lf 3326245) (lf 96767358566448) (lf 1597603)) (node (lf 11745419399) (lf 1035935129162006586) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 8264952087519248678956) (lf 1794253) (lf 1794253)) (node (lf 128108608659657) (lf 7305550241306580729868) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219405) (lf 3293533) (lf 8781442900588476366880) (lf 5436219405)) (node (lf 7449468943) (lf 1144050657881211000) (lf 7449468943) (lf 7449468943)) (node (lf 134155184283858) (lf 8265096210403906191418) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248936169) (lf 8781442889593360089100) (lf 17248936169) (lf 17248936169))) (node (node (lf 828750302635278484) (lf 878300893584719896) (lf 9445723847825856102436) (lf 828750302635278484)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 806232303625043980) (lf 139103053652125) (lf 139103053652125)) (node (lf 113643749955258445950812216) (lf 1153006176532693006) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362346525) (lf 1026927928699289640) (lf 990900775847395398) (lf 4362346525)) (node (lf 17114341567) (lf 9371720695450234617886) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 87968916832288) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023611969) (lf 990876590349713428) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 90169886736517) (lf 3408183) (lf 129752707727428) (lf 90169886736517)) (node (lf 128104984289445) (lf 116561655914580) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448781) (lf 1026930677746794540) (lf 5436448781) (lf 5436448781)) (node (lf 7449976939) (lf 666609716570521612) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029715) (lf 3424615) (lf 9445624766435030515744) (lf 29138736029715)) (node (lf 3288719401) (lf 9297933715856727310360) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 9298185936127558189114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 8707754992490189996044) (lf 811091) (lf 811091))) (node (node (lf 2214830093) (lf 783712106397941788) (lf 891809488611885104) (lf 2214830093)) (node (lf 16711688377) (lf 7084387479601361141788) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1112511163147206668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 738668410120208398) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454617) (lf 1008900883859898412) (lf 1062970465587003472) (lf 123708011454617)) (node (lf 141300197695665) (lf 900814494748737576) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971941) (lf 1071955128611618852) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 738671708118220820) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 3020136461) (lf 3293509) (lf 129752707727448) (lf 3020136461)) (node (lf 3288702989) (lf 1035944475614822484) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 9371972904725949218860) (lf 7449731143) (lf 7449731143)) (node (lf 110016824868412175078228012) (lf 1071941383105658892) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136316053) (lf 3260783) (lf 9445723845626832846880) (lf 117110136316053)) (node (lf 434227) (lf 9150539907251877609496) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 1008923977697722454) (lf 6241869907) (lf 6241869907)) (node (lf 2007157) (lf 8191345237617185357836) (lf 2007157) (lf 2007157))) (node (node (lf 720662262378037388) (lf 1116978478823964700) (lf 8707863098672456384560) (lf 720662262378037388)) (node (lf 3959857197) (lf 1135017067730141212) (lf 3959857197) (lf 3959857197)) (node (lf 9371954918370892693662) (lf 1112516660839645198) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 891790796243107854) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88253503491431971867082756) (lf 963877534318641198) (lf 1044957166320730200) (lf 88253503491431971867082756)) (node (lf 11953940565911115702338) (lf 9371756729744811786280) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1099008067021611234) (lf 127555362160708) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 999880487445594132) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1071944682580066336) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1135014320561684532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1900745) (lf 9298113868637915480104) (lf 1900745) (lf 1900745)) (node (lf 9076870068535266164902) (lf 1044957171353976926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435940877) (lf 3391829) (lf 8560027928508030550048) (lf 5435940877)) (node (lf 130303739076749) (lf 1035953267949748324) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995625029) (lf 963880283500363828) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503584176538449985582) (lf 8560027917512914272268) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 3359103) (lf 8117459195324550135844) (lf 14429708439)) (node (lf 1515687) (lf 7822176177757792567324) (lf 1515687) (lf 1515687)) (node (lf 105180088500219139439820828) (lf 9298276022413756923988) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 991351) (lf 8559955861018387841038) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 878297596123529256) (lf 1071978764487606340) (lf 122606218043535)) (node (lf 4362592315) (lf 9298194926834138529820) (lf 4362592315) (lf 4362592315)) (node (lf 70925010280481) (lf 135804585459806) (lf 70925010280481) (lf 70925010280481)) (node (lf 140204578824415) (lf 8707854072781503954958) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 172037) (lf 3162411) (lf 990888685380272176) (lf 172037)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8264979109117012951084) (lf 1794255) (lf 1794255)) (node (lf 136904835915977) (lf 8190993956846249820172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219425) (lf 3293535) (lf 87966836359200) (lf 5436219425)) (node (lf 131403384938639) (lf 900805697581842456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 9298113878533520130106) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906709681) (lf 76971720081420) (lf 15906709681) (lf 15906709681))) (node (node (lf 87421711769747) (lf 954870333587488792) (lf 8781695104366632828964) (lf 87421711769747)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 1112485874379390988) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445854497302812360888) (lf 7305631307199385174030) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 8560289158177139441734) (lf 53330676293657)) (node (lf 12819226783) (lf 9150422816960100646942) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 1112511164489383968) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926620958785) (lf 6051252713483388846100) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 990900780008177734) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 125357748478052) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7315628109) (lf 1144024268058640428) (lf 7315628109) (lf 7315628109)) (node (lf 15906726115) (lf 9445399575458545303564) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3211625) (lf 1044923081460154400) (lf 46732801155093)) (node (lf 4362477609) (lf 900822190256504856) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769431) (lf 9372062984415078187066) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 990868890010124300) (lf 2007267) (lf 2007267))) (node (node (lf 6241361941) (lf 878304192388087836) (lf 9445624775231123537968) (lf 6241361941)) (node (lf 9150449853405299277976) (lf 8412553052910864777244) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 1071955127001006092) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846250171) (lf 8707601871202370748430) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079192) (lf 1026927928967725100) (lf 1062971565098647632) (lf 1008911880453079192)) (node (lf 1153027620231119024) (lf 7084333443002902364200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162274341) (lf 1112497971423395888) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224555201) (lf 792714902841458708) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 774704907278172292) (lf 3227975) (lf 1062970468674142300) (lf 774704907278172292)) (node (lf 7315234853) (lf 1144030866671910996) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 8264979110216524578862) (lf 7449731087) (lf 7449731087)) (node (lf 15906726061) (lf 720652910756888588) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309074) (lf 3359091) (lf 8707908125872637149216) (lf 7822230220957885309074)) (node (lf 1532083) (lf 6198817663272125448220) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 1117015866312949856) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 9445723834631716569100) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889489035404) (lf 1144021518205829148) (lf 1044943972181000260) (lf 990879889489035404)) (node (lf 8389091373) (lf 9150539909450900865052) (lf 8389091373) (lf 8389091373)) (node (lf 53332690051153) (lf 806232304161914900) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 1044913185855406094) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044227608580) (lf 1026927929101942830) (lf 8781650099156684619868) (lf 88255274414894044227608580)) (node (lf 97926681115943859833552900) (lf 8264979106917989695528) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008066820260004) (lf 108863664291910) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 1153002877057892372) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 90170288898084) (lf 1204359)) (node (lf 6912548903) (lf 109964250529850) (lf 6912548903) (lf 6912548903)) (node (lf 647235) (lf 9372080988917983051816) (lf 647235) (lf 647235)) (node (lf 57731273498665) (lf 1112519965682810988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604687) (lf 3490135) (lf 792721499911225376) (lf 3288604687)) (node (lf 129754184654988) (lf 1135032459752079460) (lf 129754184654988) (lf 129754184654988)) (node (lf 51132995510293) (lf 9298167918430513791028) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 792710504794947596) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233365) (lf 3506559) (lf 1044925280483409956) (lf 48930482233365)) (node (lf 1466535) (lf 9150341751067296202780) (lf 1466535) (lf 1466535)) (node (lf 105181121531399715324264476) (lf 9298185957018279116896) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2040055) (lf 792718206342397966) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843072142) (lf 878307491728326696) (lf 1153051255569743940) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 6641584558137745408030) (lf 4228341791) (lf 4228341791)) (node (lf 106390194929471084095471648) (lf 806241101060374560) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881518900173848766) (lf 8707908115977032499214) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 1071953478673088560) (lf 2483134469)) (node (lf 3825541157) (lf 963877535526600768) (lf 3825541157) (lf 3825541157)) (node (lf 1925339) (lf 900825490133614636) (lf 1925339) (lf 1925339)) (node (lf 136904835899593) (lf 9445372553860781031436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10109185075051545919507) (lf 3490145) (lf 1062937480237973536) (lf 10109185075051545919507)) (node (lf 1071953480082833550) (lf 6862945483724127797272) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232641470535) (lf 9371909862027747311674) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153052362330144944) (lf 1062926485121695756) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 6862900449933387776138) (lf 1116999920173121560) (lf 891809487940780080) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 8264925057125391384604) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701915) (lf 76971183071244) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056315) (lf 8191075022739054264334) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 878300894926897196) (lf 120952453791824) (lf 106113677910173)) (node (lf 4362477601) (lf 1035937876062027806) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 1071955128343183392) (lf 15504007331) (lf 15504007331)) (node (lf 17249067261) (lf 720657310145576980) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 120956614574160) (lf 13356032135)) (node (lf 1044936280432255140) (lf 136352865214584) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832738445) (lf 9371909854331165917228) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 84671791136780) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980840616371656237074) (lf 3195245) (lf 990879885126467616) (lf 83418980840616371656237074)) (node (lf 106114751783081) (lf 1008916277895102488) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287332377) (lf 1135017070146060352) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023603) (lf 1071933684510752780) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 954848892238331932) (lf 1044931877553176624) (lf 121506840682651)) (node (lf 104466155454618) (lf 9371783744745506291740) (lf 104466155454618) (lf 104466155454618)) (node (lf 140202833862815) (lf 1112477078420455438) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615709) (lf 792711605111881742) (lf 8389615709) (lf 8389615709))) (node (node (lf 11208532131) (lf 1135001673426501676) (lf 1071984262045827152) (lf 11208532131)) (node (lf 1153027619828400288) (lf 9150368779262130241576) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 107598678058756990325784612) (lf 1071955129416925232) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9482770506747171569856) (lf 8707655917696434176020) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 7527046286980775231620) (lf 3162443) (lf 1062971568185770078) (lf 7527046286980775231620)) (node (lf 3288703013) (lf 1117010364661170262) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 1117002670428586030) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 8117288045344570212364) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 3252619) (lf 792723698934480932) (lf 1237015)) (node (lf 3557072917) (lf 7895918118056491204636) (lf 3557072917) (lf 3557072917)) (node (lf 14967070875) (lf 1117018065336205412) (lf 14967070875) (lf 14967070875)) (node (lf 7852433461) (lf 9445732841830971326476) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550765582) (lf 878300893987373086) (lf 122052099571780) (lf 86441664369572614550765582)) (node (lf 8389140533) (lf 9150548916650155622428) (lf 8389140533) (lf 8389140533)) (node (lf 70925010329689) (lf 135799618797588) (lf 70925010329689) (lf 70925010329689)) (node (lf 1153060609606910172) (lf 78071231807502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 125906229436579) (lf 1144021519413788718) (lf 8781713150650979549278) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 9371783751342576058408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 127555362160720) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293453) (lf 8707854076080038838292) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p36205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e644b91ab08e6469244bc46908ce46e240cc819112d4d5e04d8f7ca6ab3b1404a8f7ca64716a499153538a4611129a8c74f06c14d3e1f586eca69724449a5534d97fa0d9c5f6534b91be19b29a4c5790a354d1e05890c4a68b02d49a1c0a71d894d061dc82bca67f492446e533d80960a6a42bc8f110ad200642e880091532444454533b80d24cac0098088a673238c91e851aa66f13cc2b6533589e61e4c2d2856ca6671c2c3bd533180d64cbe0618782a65b030c27f8140a657117c034932982d601e2993c7250e42159a992c31f0dd2184a46cc03b0ba2090446c83f2a6471e4c2b653218cda4c7e47288aea63b0f2c1e8832ca6370bec17c8030a443488433653199dde16247725317831a15a298ad315262e15f42c491f8a62f4c548e9857523b54c562bf85950b16472a989c025002e118403f53118312062c196530f843e4822472c8b911c915be1a881328ad715bc21b856aa61b044c264529d8e420ed494e479d8e421e72985c74f0ef54c261a9825ca60f0bd4074834706154c16035835f85ee0d7a981c6e30daa12d2980c5a70a6d22264448428a5ff21a4446435f87660d7a39cc71f0e714bf603492dc8c931c7c32452fb875e0f5a3f9c8ff0fe54b0638f864324b51cf638f873c938327044aa8377129527061bc838d138127c64f880691e66019c73a80972145245e9608916a5f3244446f522d8e3e48b297bc355245945a62a19168a5eb01ac0348319062a066a979c85f25e3246448b49f180ce01a44f88e2b015a3d7a4f8c09301423a8a4e7c9f104c2273a57ac1cd07b521a648888688c93192457a52ef822e4bb624584caa5d7200442e88709093241c42452e99d7a4b9e7bb809723014b9631a8228a5c701ac93f52e1868a0972114c2290c294b761d592dca5bf0c9409545e38bc61bb294cc71f06a64a6296ec22505be0aea320c71f0c821cda96dc71f25314b66384867b0ef14b5e1dc86a3044a0b1296ac71f06a61c043228736a5531c2495452d386960ebc17583d6a5a303bc29952cf8e2e1bd490d873111334b0444c52bf82ae399a425c3b5257d1fb63f6884aa59b1c843a48798a597245444b52c99dae4b1e04e8e34a58b01ac03381cd02dd4b0e17a83430e1a0c2a960c919120120ce47a8832a57f01ac90ac2f724294af6341877ea5772184482c90712094ae610a82a0a56f1fac485430d85ea0c3295ac6a3057d4ace03592a185ee4a82958c7490ef54abe41988f512114ab6341829ea5571a0c3bd52a98cf61dea423c84712054a9e08583ad03354a96384867b0bde1b843bc52a38e1a1df2431c7ed10c54a861d4835e91a323d446848f78e3e1c1c1a487369033245440c47ef8fde23dc368529f8b761852423c915108d4a763aa879c909b1fbc426831090632184483883091972464465529b84621a7c30b52998e021cda94bc6e506594a566a09293812235a240dc06900ce499a3f5c7eb10354a4617b87210eaa1bb24dec9bd03d2079c50749bd93aa07ac4de430985ea0c22946c067251a4a3e13a82771d594a36033928ba21209f47455267a4ce0244944c09d01363a8a943c45b04fa19443365251a4a24a16048809d1d1d4a0e48c889885831d243cd42bf857e0c8c1604acd959a1374565481591e22052940c48b09691e0e27c8140860f0bd4183477f8f061b543bf4b1396262f8c1b88bf0a4ff0bdc3a78364a4fb1c94087848b099149ee17b835ea4f31c2c3c049b3936602940598e309367389c4d4c0a91e71268e4d489b309ba268a93bcc0518021374601522787320f14188922710bd494671480a91e9917e638f92508be71c8c11685bf0c250f7e36a86e3096504d62f986d70bf104b609a831902590f6e1ef831507b549d638785eea4e70d4412e5271826604c4937c16724db019c0248078a4d70d34934c1c302650f3e1e783c90659236643786270fd31fa446c5267a4ce02d40548e2aa4cf3d7c0538e30a4cb019c14b8461009601ea931c8e110d723fc43552618696097492fc32307ad497622f804902da01e292dc34f0e79496627488a190d22444450440b87ce102a92bc71f15eb0d4c39e4af195e20c943cf44b986960d440eb44b189621b6425c4af3852201ea578c72109921b8c3cc425f8452185a12cc259062e097a577caf115de2bcc2688af4a4ab03bc25a525386aa1cf2928c3550e752bc65758af109a62bb2575c4d709ba2baa927c0690115493611885bb0c25492e3818734a493243c41b524787c61fe443383f1092a01c40a48538a48b0f8c22985cd00760fca921c4530b9a19aa920c34307b148fe3fe923d91e222b291dc3e308a6175c02383f2907f1fa441f52398caa111291bc04707c60fcc0fa923590de20b645c882ca4671ddc3764839922220e2911d223107148c627f8444a45f194c1548262a45b1c0439c522b922a23e2439c90f10e548a6328866a908b0c44422922792322132912c5fd18a11f061dd87490f81200e4878802a4472444402522191ca22e43ff521f8ff620a647f8828a43b173c33548bf918222fa90dc48909811f06390855f0f821e7290cc72304520cb290bc3b5242b1d541b152138906023a908c34d039204ba907c39b035a0f12906c2310c31094e08784c88497094c125832ca417017420652098b72180a0fcc1f9040600c2395c7170e552b56198833b15a9) (ReplayFast.packedGroup 6 0x11129fdc65310a54fe630986e709914f3e23793cea7ef0d2439c53f5818a124a9c8c02b042503f69c8830a81ef03f400b80f6a7e7060c04745018a021bb29c0c7770ede4e1c9c086eca7e3060c9d553ef876223029f6c653109d4fae41f8816a7cb11449f253e988fa493a9f3c49d07e123b634a88eb11da20e443b922f00120ffa9f2c49f07e14f8e1da87550f41178e2f385e2a7c316ec30953dfa6220224046805705660cb29eec08900ae0cb29edc48b09914f6635b85f4a7af13b428b53b589da4ed29eac3fd27a60fc29e7c5d1279d4f4e4398866a7a317441f953cf87e617f4433887307fd4f362a788b510f11fc643987f0a797012c1488076a793175c0ee866f267e098a9e3c48d01951e4e3c98566a78b1d641b141158222045401853c3830a05149e0c36111821b8c9dfc6d5277b12d429c5223810a488c13153bb82d6117c03e53b9809201da9dbc1dd04c54ed62ba8516a46311fc91853b388ae1d8433653b1885601e29d6d3ad04c54ebe15781dd0bae098c99f866aa75b210444453ab82b64b3a9d4c6e309954e9e1578262a74b10dc3ac808d27470acc1b053a189320fc29cec1df00614dae0aa803d00e12bce0ad8af2923313fc48c535d893e0fda9a8c04d27394cd62fe83fea65f0ffc991c695261f23cc43d52cf8186050292ac2b5249d491e09381290659486e15a9209890602328dcc47d00b6023a579c0c301e92bc632882a704c92bae23e805b0111249622a92469247134c967491988fe4c8a48ac48326b9244e38d930e922309ac947490f8e26495247fc72115e123f60338af291f7138c57548f98e364822302c71b0c09180e38d860287e30f8c1f843f587c60fd21fbc3e307ed0fbe1f183ee87e70f8c1f944c18e3a130247ac71d24351cbe38b872e8e671c5c399472d8e2e1cb2398c7170e611e3638c878c8f1f1c643c747898e321e223c5c7190f150fee1f283fa87ff0f941ff430185de0c021fec3e507f923c60ad932e91830bdc9a8486590ca46e244bc48126d52196232889690bb11fc99a480b90ca202a41ac8651069208e4328822903b219440e485b90ba216a420c85d108120be42e882e90a7244442940bf918202fa44fc8c1113d231e47a88c691d3245447c47e5922a1f92462c915122522e648a88c4903f246440f48b19172249242cc8b910b122964788922914723c445247e391fe1f8a443c8ff114521de47f8876909f243c42747e1921e1f82442c90f11d1220e48788b08da323f4368488191f61b42214c885085121fe441842890a722042144851910e10a2427c87f08510c464298310901f2144188480d909e0c4205fc80d017d202e40780be8fcb202c05f40118fca00423f3c7e700211f8e3f180108fc31f84008539f87c6173401d922b88a648aa992c15d00f210bc0a052f78e3e4bda960c7db258108a63918228a5cb1c8c972530d89224c32160c721058119061a98640a5371c8c94d529f8e464a7a969c7cb25a51e0e0358782a4971c7c925525b8e3e496a926c7232499097e391825e828701ac0a1413f80d604fa0a2c06b0289051e0358146881b0f9c206408780d2021a909c0692425023e034808ea4170f9c90547998e421e6256ac33d15a90d9617b83648f431c843d0479b8e421e6a0a0c06b0281124e1f4849280fb019c03e407f80ce01fa03bc06700ed1cee38f873a8e6f1c7c39b47358e3e1cd23cfc7210f3d032e17d80ca86170bd418546158e461852906c7232419186639186188c231c8c30846138e46184a30bc7230c2d10261f384088b870fac2e141e385f2078a044c069011101ee033807a80f3019c03c42538e4a094a263c725098d133e39284ce89931c9426444cd8e4a1332045c48301151b7e36f9324a5ab1f3496a48ef8d2e154447788b591e222d29cec32d02520c0c079539b88f611129c3c4f7270d4cbe034932ea73310ac21b8532a72f01a40c1878303aa007c06383c7079a021c9cac2b1065923ce45c88f2a7271e1c34b5317890213cc2d39316a7230134109532980ce117c994538f8c9e1a5a915c3f30fef498c33542b790ba1fda128c7670a35086618886d12456213a108c2510659006610c80190421022e0348059056e022a9c6c7090f014e2e1a1834d01e54e260c8832ca70f13d437651b9a37211b423791d8a70b0d341a180f890ab0c444328854a6d701a427f819526d54e0e1028258a7030fa4222537f9e4a055c784532d80d64cb290bc2f7242d107e5208a4d0f56292220cc0450842107c20c849f0a3a0fc4456c8ad11e221b29b5d36b02814df6734815920e54cbe0c1932ea6f71d4c3ce53618ece19b241bd361106d0d8e17b83b306c54de69bc814f02a2399a9bcd00f02b2396299cc423084210643b39338a4a71c7c929537785ee0d8a1b0c2f706c14d7e376935f07d61112483c7630ece43ba265c7250995233e48388cea6eb07540e9834d07ad4ce699c866c91f323e43685373816243629b8c10b076e066a9b7c02104254db6010820ea6d7007c04448219182208292ec06724b94da62c68516a6cf22a444648df91be2444446526b821649aa9b2c22505794bbe39292eea6c71c9408b84ca902723fc40948bd920a22f29b0c90f10cd2276483889ca60313cc98052ed8e4a4bb29afc65d0cb61bb29aec18d26450236034808ca6b708549acc3030659)) (q (ReplayFast.packedGroup 6 0xeec3cf4f55aa463d2c7aa85cd1ead548ea9185d10bae3e7aa91cf790b9e3ddaa90c6470829547626488fa870f0e041c38375191530f613d8e3a965302447914b27964e30a45928367165130a6593836b06e230a2619c0a91f0d309e22984491db92c9e5938c2706fa30ca618d51d188a30c41b38c3caa3b54746198373185154761b6837f184d509e2a294268ce3041c4914109821a042401846698cd210743384d65816a02746b2551baa365472a8fc82d03dd54766ec8d65012e34d2a8dd51b012a02bc6b4551b9a82028c69252359d6a028c71641f787e648d40fb5519822600c246cc3e311b1545e39187210d4d5456a8a8ead1c76028c76e5515aa2a458404b8f68aa2b02bc04a8f86a2130a0c14491089d2f3a5c2eb8f00aa27450404d8f70a8bf027405a8f5a95cb026c8a74adf813602d47c24add95ba517c56f84d715c9517e26d84d919ed2b766778add09c633ca45dd2f11175489e166821d244d32ae1c583711955346e04a8f709a23119c2be84849a1f011489b4d0d8dee517a577c5cd0b9e370a47dcaef11f6343426c84d51a21343668784df1a3523ee27088fb09b63432a88c64f08d2213aa87c1790976154a29dc4ed08ce214a29ac535085e14eaa86c74f06c53f4e7e990970166447aa85d23d0a3d50ce0ca943300460222a84c4f902ca01e429b80172a0f0514a5d8140aa0b1e1c2a85503907e0992a78c145002e01e27e9cfd3223d48861a8825aa26b116c9108070a20f057c3c1502780aa0ff27e9d4f1223e02d48838fd3226a409ca074fd3a23e02747aa8fd3204f057481355018ece1472a7fc49b276953f6456851ca9f71fe403854f782520f340ec451787e222b428b54f5890a51b444654f3862e04c29f3c46124d94f0e9e18140a26f11241f851318ca2099a896c05307f9443e01d93e69fa753dca7a94f100923f4c009910f29e6113415a91370ca211a416e807d0856117c0449131225953e616e807ca2630f8c9f28867109e13b489854f7816a441aa7ad4f100ee0b74a79d4f529e60232a7ac42b00f2004c04394f38166425c0c19026a9e302a474b54ef84f619b2898d027032a44c2a29c46128a553b610782130c7223daa75c79f0f320c5436a8738a9d31bcc395531b89fe050a418c031263608ac196474d90620f123a5c74b0e9a11123c5c3a50f15539e30e88f8a9cb004c0108216a9c70ae40c5808ca9c313b42258850a9bf117c0b58532a9bb1bdc39854db87524ddaa6cc1cd07b14fa602d93e8a9af1d043c554d58f7e0ee435182c0a56f1bd42708125256e1cbaa69c6d50db2155c26483250f39534634e879ea99f134c47a54cd89ba1cbaa65c70d260d33fe06b812486c704e41b14c1199fe3044607861d181933fe67f86230c4233f267fcd050c3e33faa64c7490f394d262769348a98f13cc23f8444a98b15dc24246278c4e1fa443d54c3852201faa60c58f0909142e242850b0ccd52fe0b2807ca97b213c46e866c91fb012c47e5455a8aa4b3aa5dc3b3118152e60c681d6a72f057c9cb548d89e65232a5bc15f296b13e429954b3887e14caa58c5a50f2552be024816d00fd52b627f94ab82c24b3aa54c361028d529e0b5940ea94b13e40a2479388fe1e4aa51c429247a1452a50c15b030e4b3aa00c4ff2801527e13a81dd00e21f8c3fd549d890206340445433890250caa4dc18d03a952660c381d4a92f048406e5495909e222aa49c277089a19442e7866b03e220be41788e6a9231dd429841f183ba07c2a47c877111d522ea459254a91b12042b4548b80b25212a44c18d2435521e4478484a90b486c15a9311079a0934176548389fe067aa40c14927954cb60ca932ca8df1c44a37547f8e9e4ddaa3ec04900f551ee91a81f0a8f309c4a2453698076114424c9369115a0fc29fdc46f27f5065e0cb8088a8ef120404443f7808e175c1fb54758ca2213aa39c87710fd51c6024816100f151be1058308a8db1944429546b8ca209c413154698ca2098aa31c45128c60fc2a33c45f02ca01e2a32c451093e4f94a31c8ad27ad51863b085930a3d517e19b872ca4571734915545d88a60fc2a2dc883114d516629b85330e161d2c37654578eae510a1dac755076a1e6aa2ac3b302894f9602293e4a8a70a5403d5433832a13fc044808d088a007c1599433028d51461ac8144a6d312649b44925a4922492a27c1170999513625e88a187e22284272544b8e1217c2a24c6512485511e239884ea72b02249ca924ea88b0d1c185544387620d82a20c9a10c46297aa1fc4ab280950f6047943b832e06641965395876e4e529ebc57b27ad50e60b1943781860512a1ac445028a50ce3ab8360a86307fc018542f8ca6098aa16c483011150ae02b805906594cd62379334a713064c9c45429828a064c46054278912130425392cb113550960a39423876a1d541b0542180420852a08c3e72821507e02f832ca83b193c335541b88ba1ddc2568538a46319540359230a8334fd43765417868e04caa0ac5790a29504e2308297009601faa08c6552735503e230829500f9503613a8070a7ef1c1c9fb4cf18bfa33c2a05c0f30e2603d2a04c74f06c5501e2d58536a4ab120c92a54058cb2195c37654038e220c32a00c18702814ffe43b88aaa7fb12f41fe53a78ca607749d3523388ba111429b865924654e1e9c386ed0cb2) (q (ReplayFast.packedGroup 6 0x19c16e829ea5e74bcca6b55a380d6019c0348e2501522ca2ad0c063127955be035956eab3f019c1505595ab2a206aacec3b90f3d565661e8a4313aa56540e5959cab2b290caca898b038256761c08968ab37098451555998f52565e3a0878cab2b290c0bc81d12b2e56541c1877f153d56562959594ab2f1f4cacac383153d30f617589d525fa019c013801500d2084cac9928d0392070c1718969131627d403780831879564e49e80631359563eac78067004e0054ac8c29f042d563e033928d053a2752ac6c067053d4bf616582d505a627d452192fd1359286e95d941e94031d741b98a1b14020dfc51a496d8c4225b290fd21f03e9562e19482c4ab131d1c3c655878e264a02ac2c7470a921e32ac1c7072af956061d683d88e9b0ce43a68244aaff0d24185557d86921ceaabdc3490e0e0c22abcc8570ff955de0ee81eeaaeb019c10082e7053155ce93d8365062a1b5418455718dc217ba9e4c2770ca60abc9e4556f876249eaab0c06b00ce5582ab6c6e30f3555860b781cb2ac155a613e845b00e15586ab08174aacf077491b556181d2110421983470616532c3898530aabb1c34185552f90d621faa4ac06700d2525476a94f9813a38caa4ac0a901223dfa992c3e707d254ca3e3c34f0f8e4bea8cfc18302ba4c9403c801f085602223cac795031e15b28cec32905794666a97872ca32f0774917519580b600c28bcc43d0d4d444632993228d331a648a58df1816a460a560c481031a4cea529c347060d154602d88930aa223cc21386928d33460caaf8df1111a460c05990bf2332463c34c9255293a46748ca8653233e14ec1f291788d331a648c180b3217e294c8cb8ebe8d33460c8cc918f089602cc85f8a531d7e37c444688390d3209a416e829115824fa4888801f22f2104c0ee83e50d62467432993fb0a76099c275919506b2413c0c68146a333460c05990bf14a63afc9dd9199265114ee225853aa33f559c5754df380aa4cd26f8d1832abe37c46f9519980262b026f9c4110d3137c68c18a531d7e37c49f4805b05ba02cc85f949d277637cc8ca918f2aba12126f8c46908d611948ce8f79181e45e2272c49b09c9303e15a93e894a702a48c14699a3061a640548ebe8d33460caaf8df1230602cc85f869914a6004c02d8059265645e4a4a82912222467c35d86b32332467430b82410bfa303a8cfd18f233e1dfc3b2858f19f152568c180b3217e294c8cbc0132ac201da529d183016642fc34c9255293a46748cb91950ca62b049dd8df3231e55742768a53276352542424ac185ba559c04346999582466435d919f230602a40598ebf217e4ec402591110d3201cc0b5877f231e09cc3b28c548d332b048cc86b1233a1aec8cf9183016642fc04e8f792762004ca4e91950f0e02a475f84690ae653e403e93bb0856463c3298698a9f3460c04e8f7901523afc05990bf2762004cab4956f038a072c21594f9010d4ec68c18df1016642fc0548ebf013a3de456091990d76467c995877f231e1d94609806315ce55bc0e593b09583460c560955f813a3de28c4c2791d7d3f9ea0584af01e92b068c18df12ada10ac8c4955f217e02a475f8fe72ade2b0412091112ac24f2aab7c1c50396023404482dd002601da7f3d18301523afc08d81211fce059c02480772ad30ba4ab4556da30655b415a8483249e023400980a901663afc85f81c100f155b68c4861b230637c435e80a901663afc85f88fd24de16ac8888fe70962463c120849b18151a66276869899bb1ebc66e536f80264dbaab5c0210be6102aab2c46f07fd4c8e237932307fd558e2dd86109be337c48c147f18fe201926f8d55f217e0b9c6f88df38896113c8c793bb1d7d37c6aaf90bf05d60b9c1708237013a3de49f4917908ca014cab19565111e1fcc6f88df32ad30744ab3c183209d37ce9f4917900a6046c0e28065011a02a4019842b00f63afa6f8c2371be237cc0ec81d502360d449888065048e00e488855659be237cc24280a90ae63afc0ec81d500fa01dc08583510856004c9ca5563aabe42fc0548ebf2ac30574827555f8166460aaaec5772305060641f8266818f031c0c08140aa7f0d1418348ef8ca654fa314c5ed0bca1bb2312c72711ee18a431282370b8a006234cc089249e05e415288ee8aa311f4449888b11e6220c2a8854d02f212ec047840d054a17ec34c555b83822baa8cbc46908ce465aaacc7670c9e44d2aabc469089255569f292ff2981554e1a380ef0261554610f86058b721812305c48300b6182c20553cd8ca24e7a1fec053097a4f341fe554f82a215ec276845704a1553601d9136aa97115402083f0aa93117421f86750a710ffe02983feaa8f0fc44568514aa8b0eac15e55438112075c02b80592639493608b84c88c5b18b4926554183062baaa48c18d15d51b2e134807a895313cc2d29490894b12a436584a499ff0cd467f48f5820e23d23c4c7410f11507e19b872e80bb0174a0f54b582ca52d2a9fc7870d2508661ae8218aa7b0914a9dd2af0e61129e24484a6aa730ebca9a539b87ce4e6a55ac2ff156954de02d847d081154d61a683d8aa67043c2655531864a0c54099552f9172240aa10c013284154b61a692dfa5be0f62423c8470601409ea958f0688e311c4813552b81524792a94c4e10dea1cbaa93c5250e161de2a92c55f2a47) (ReplayFast.packedGroup 6 0x15c0cb55cb8e421c940c68570ab730134ae5801929ca085c123824d2b720be49ee55cb85ea0c0c9efd3df0652572602c9394ab8f016c575818927295716391872500b61032ae1c1830285570622e95490d1556fe0ac81531f8156f623493bf8b2a1212064c18311e213e40af87830286007c06495b906c223049df55bb82a61274975c07125d60fc2adcc2b30316021a8fbc46908ce47daadbd3e525d64daa87ac5770b1e43d2adac5d12b670774915542f83ba50ba9c3c45d270d56c62348484ab5f11bc8965429818650a4967544789da194ca2355ad80a64cd28dac46908ca46d2ad5c4ed20c156a617d82f70289569e2c2859923f156960448191272956860ac8070aaf312040ca8088871f01c4abc838eab3f057c0c187832b37007c04445018a061402accc42f087e1a2aacac18514564d4244ac8411129564e240818d0119563e00d802f041d56362658570aab3030c0a34439885610e4345551187522302a82c71106114f7698893dca72711cc9c94d0f893a343aa70c10b025d131608984c4a457011c915549f851e5562913c339244d4f2601f949e9853114c9e443fd88da0ff2477c47311dd0e1e1c38c28a56f1134a88434186824adaa6cc46729c1530623494c0a79f011c9e753b588a24ed23cac5a90f294e8601d93a0a79b09c49e654cd868653629e8c6f529990bce01c93d0817f0bcc05f480b85e6202a3f2c2f30fc92bc61388af0a6bb01149ae45c18b825412536c3ad14d928062688a00ab130e74acc558587425622aa8c61f2aa1309e22a8c2687ef114c1fb54dd866e5372a71c48329c54dae22c936a9233061c48c49138c3e244a3fbc4530fee0fcaa57c45f295d1f3e3e792f6aafb043c976530d8e4a4c32320c7030c8155d6329826681fb03f400c539b89f24e6a0c0c653030155ce3ba845d0a6d55be27c815f0a6d153e276854eaa0b1d5c32f4fe78af25412262c10f098a3f9aab0c7110bdd554e2d3853280232054008533182c64cc2a94c46507fd52d697f8484a8cb0534a3254a1897615a2a49c3b7057951ee2f48212a89b0d5439c541f828210dc04453fd905220ea9dac49927694f160728030a73b1484222535994564d629b8c4ed0a354d3e222930587d24d3a97ec01700361e0c0c99434a5eb0a5c34552e382c24cb2959c03925654b763828734a58b0f94276846d109d4ae62af879ca5670904a4952a789fe5282946c45f296904f609e93c4a45751ec1f94c3d8242513254fc48b098d2a1e276944694f70f8c9154a6d838654d252bc46100fd290e061813e94570f9c02f939c943711b49fe4a0f80d6019c9bc4a018a8a23d24fac71301de51124f8c0e92ac127563798623137b0cfc39649ad868254a24c5c3a12b091f9e37b8a1a888720b43f341a58c8a495a0d1c81b0346110c21981a513161a2c00a802704262754035927f145626b4521893d06de283a4d6c06b24fe28ac1b489d49317068c035829313162a7c1748a4306da0dfc5159573141d262e34181a2927b0d0c2b7c70d06110a763e8834f245906960d1844308660b9c34589d505c227d4035927f2b35068e14e81a3135a290c0d281a90366262c49e810b0add06964f889bd053a068c0d282e700ce009c00a82171ce6009c00a89d5042e295a4f8c29d034626b452189f105a227d40d295a5004e00544ea821725fa4a324dec1e500ce26f415089d4937b0a7413a827700ce01a461e80991c7526b603492dd13ea019c9598a2b135a0b9414f41a580d2069452192dd256627d45159575135b09844ea496981d204ba0d2d575034a275216dc0e902dd06961c18369153e4b8c51541a3853a0b6c4c58969137a068c52181a5153e019c034836d145655bc4fa8083136506969718a2b2b26532c0d24969853a25a216dc067053a26f401380150346290c16d92b892d3019c4de8027002a4ae216dd2f5260a28acac9810b025e03a40d2c36b12d1068e4d6806b00ce009c00a80692b3e085414f82db13ea068c4c583ad0336042cad041a3810628040d281ab034629ec49e4a0180d601a478d49bd935a01ac013801500d2084cac98a01137a4a9c4c549bd93aa01ac03389bd14da396a4dec9d5137a09d461e81ab034629ee543896901d24b12500c9d525fa00540138213251a564c52182ed140229ec4c581a904ea30f60338a9b84ee3a1253dc06b00d24dc2500c9d5002a009c109806700d229b47398e2901422802536c06914ae024c13e8f5694af09f484c429d853a2a6cac6864314ad0a7614e8a871036507ca4a84e3127a135c53d84dd14da043caa98a0f13aa30f41bd8a42a83f019c150881b053a2a1c0138015283e2a6cac7821527ee1c1c35d957cab1f093cac6c41714ad507e40d9495004e005427184d709ba24f453d8a6d021e554c17382149547138c54bc6f7283d28060338e8f04ee3b7214ed595053a071c4c5881b05b6563c4fa429dab2a068452195a513ea0e64168829d135a563419c949514021e8c35d87d90fa61f241e28a9b153e2a8c430885f0de21d0448292f10e5a1e343108a57152e10542018a7b0a96136c4c581c5127928064d68a012b4e020c4c581c52b41569e03380691c7e02a47c54a019486569c54f87b30f522a6c55193f71096280450755a7a5c628ac1b589692b4714ac3bf558f8106568a14ec06705ce0a74100958eab4b)))) (q (q (ReplayFast.packedGroup 6 0x2d428a86070026012ca0f949d207244149dd965d206d4416134903f2c2e406a303d03d016a467c995965f2656467c81e80b50a2a1124a489035206e4e842c4886b111e1214234846522a9145622484830a2a004c0258049283e527492782a5220a40d42be8fa9221e53d443784bb097a20fc30395fd2201145628a915722d6198c8b754f58242582a8b5d32b22ce13b42bb846729e9455e8cf90388a2b4cac2249491082245ac8b793a109321624436886b247a223c8ab926f085e245428a5157889212c467385a90a2b121421084650a2a1d848ab516fa656467c81b516ba33e40d281ec449016a45ac81e8013009252747ef947922dd40f68cf903ca83f004c00b818302ba507a882d5ff2209598e32887f6acc312542b994b52a990746044801f01e60d0c0e8565fa06e40e4b2ec663206944de97f9136a9eb11241f194f4acb70774b2cc5d104e648aab2bc8df0909521e2b99486acab1c94390856aaca3022ca71848305ea0d0c9ee55b38ba209acad94ead8a9e02d4756846508ce3a84a488ea89d5b02d47528ead0a9e594475496550cc63a9ab2ac0b51d4a153c75696511d5211246888449111a21a48878e4711e23972b28c4492ca23a9c2c494b5274159460c68481262e169c27984bb0ada1e14b288eaf2caa44b4a488ea0acab21ec479938f2ca70a94ac95651831a12042d384f30ada4c5c25d84492ca23ac42ca8485111621cc8968ea10d4646e2b28c18d10b9198e24c858908920f8c688888d0cc614eaa62c4672989593e3e182c0ac8f060c88354a1911e34429b9c9f506161c3429a5369844a095a962c3ab07ad153e2a792c526e645842299369220648ec2eb886f11ca52848ad828b0ece194433754a1a2c2440ca509032a9e300ec08e82ff0296591c91b54a182ca13e422f923b10de20fc328827703ba099c1ac94f0a6d34dcc85194a122ba593c8ad84ed02a24da2b27c04b2c9d52869b990a322c259448ad94a11fb24b8c8195369a6d24562a50c48108a64f940a6903310ce065427f887315d6453c3b39641083215cca50912caca3012c9b9964fa8ce40cab25c45307e6578e931866ea6e74dcc05890d908a6578c86c845321aa4344b2590d309da4e8424c857510da48f4b26c7670a29286e0298a1aac97012ca33900aac930f0486e5647801a036aaf1d5f921214dce05893732bc64b8c80555e3a1a2114c01d8fbd0242443c24e8871056e578c84885d7050208ec915800900c9578e8688fbd024204b480581952bc612c456d8aeb08215916091811d1fd558fe327846f109d58be22893a0ac43511c43355d58fba0f6aa77c4bd098e2942962c54f2ba9454602693588a9f58bc05a854f22a211a405990aea2a302d4b1f854f0076454405990af211622ce32788b2a2a302d4b1f854f08920f8c8a880b321525934853857709da53d28a8c44922a202cc85790a70c9e4b1424285732c422374433954d0a1e53bab10c48110e640140ca84ff15d615a485084bb22594b16b23888ca2a3012c05996489167175cb10454fac7e02d4b25915101665914854846700b6120c1f1804b0ca24294303857d09764fa457582b902f2045c0ce9467214e14ec459854ea2a311248a880b3214242a4962908b247621ac447964f298a429ab27d08b247621bc41f96050906493c0099648a58b1124328964d214e4b1443393a1214959360259648ac9758fc05a964b2c995916b22908aac9b120c059908b247621bc41f96052c9a0232b25c0b52c9602cc575964d832a4012b25c04b016a112405990a1214a1194b2490a72c8e16244468484ac93117c03c81652009591e43493e51f724b8c8025645a47621bc41f960527d1588e25e9622ac8705445b35641a7ca127c0a6950baa1621b2b1fc0b5016642b2303c409081a181c20b563d893e127486f563ba1d24f947e25639882e102ab1bc0c30339170e0f085c2ac6b12ec45056338c0e1032454c64f0cd9198e213886911520fbc3318514ac63117c0b68538a86f0584a1b562f816a02cc73a562d91a22422466c8e9119a244ab15c573090958a61f3840eac4f0774b0d5625832a2baab11c11f2c15588614587f6ac3f12bc07c519d864a4672b0ec86f11ca19a2b0dc5d7245558661d683d4a12f175c2e69096ac2f175cafb5615a49251a2b09c0470bae0a043fb561185ea0be410a515188ca119c8a8560f8b2245b2a9fc2012a7d58364398a1aac17011424e88a0a37b11a423291bcac1310b403d560786460672b02c2a52bf9580e085832cac0321cc99a55ffa47621bc41f95fd8ca209dc9db546b8b9a1944138946b000a1fdaafdd389266157e691d85d72bd621baafbc64f0fed51e668892ff1a1d51aea3c933f28d557d61d882bca6b301a40b19331018603ec0c8819326b1571623e95c4abe7065404655eb91ca57aaaf8c28526c1566e24081952b36051aaf7c7630cd957b69868030abd709c491455e98ca207c4af3c82f0cdd57961548696a97b193ca5e485b90b6239aaf1c04b28cd578696288a72a9d08461248210abbf117caeec1652bb713e429c55d991ca19ba990d54f0ece4c82aebc14d093e4f5aaeace7b01623a8aaacc4ff2ab1524e575949327d14e6e22f939aa87313e4a1c5431841a50c29c8c0172721574e1268303003157460a7815921a5573e0bb955902e5573691f8070832f) (ReplayFast.packedGroup 6 0x53ae0549068a93f16ac9cb534b906e50ba931c39d0e9922960ad961c8317062c054827d114a061402096692436060c83148a583161e8c33086bc8f770cfca9e418b8d62062c452926308221d8428387a30cc21eec2d6967f0af21dfc67c47bb831609f43dd8761030a0104a7a85c52c09498e0c28aeb27d2060c15a95c2914b062c020949e910b498cb3b47bb831606143dd88850d622292543c5d72c9522963b095bb2cf922163b0804108aa0f8c32795f71152175c89a88dd11ca052454388932cf2530444b901e8f77062c14687bb015244623ddc761008211542c5849928ba01bca85418b8d6209f40209663030a062c2e294f504fa1154ab688650f7659fc44296870ca21d8c9a58874910b1154b40888d0ec619449a547bb830a062c127827d0b8a1e8ca7a956d0822219402084550c9e02a43b19595226a19b446e88e3110a2294b3687870d2617ec325872727ee53ac3dd837d193959b68e58fef11e24182adcd66d2d0155b60c2804108fa571457593e903060b74adc956d2b8702a4833556d8c9e02a4aca8faca9eb093ca4e959305ba4dba0c5c6b103154bfeade92ff221d062e13e818508aa062ca7a96892b8553d63d1818500821154afb85d72d1255b4b3c80a92236446488a857f2cf612f447894f51f9d5a260c2968385ba4fa20c5c27d03165a0aae1d67d0bae48ec437886710d6239441f8873111e570cb3f96870b0659c2b43d1ab1436471ab41c65100821fdc2eb967cacff02a48ec418b84fa1e8c0c280412bee17142eb818b2d0655b6ab6967ead0710443d196792d061e1c62b94eb0f321e7c32586e12d0b0c8c30c418b808257dc2eb864f0f46061422a949115d64fa40c582a50f3e59e43c3939318ae23ac171864325f2311c63987b311515a0e3d182eb034a30fc62987ad0f66315c9668c54ad03160c242556d8b4e55b2b3fc0a9223559f60549122acf702a480f567981524472ab6d49d262e063427984812b26015c265856d056655b289cc5d70b9a44e2b39c475109d51163b088a8a50f23dc10a524381223df2914c86d102a038a7d0c8e511512c9617f8b249e2f1c44a224af381223e12214c429247a14720c2c04108aa09f40c285cd07e621bc47285cd08aa48a20c2c27d030a2bcc92180411e2e4a1c04b965f23853c5e7d08f170ca25652943c0971fe10616048827d008259a4579827d24863e840c286510ec601040a49134830b2bccb39827d24863e843288763009a0104943913511c20564794886b1f2a030ca1c878328ba061424a88c101ea07148cf56778c9e199ab39c0912ce559d62eb85cd1fa559ce579804108aa19847aa83f310de239413e9228ace319ac2118484ac3b030c9a85615ac2a2372af7d3f7042956ee2eb961d247556563b1815322692bce13e809115e535ae3b1964a95e72bcc02080a91e9a175cafb86b11f112bce0488af30082115405495bb1efd2bce04880a92486010422a8f7f1f16194457986b11f1235ac7be87630cda3c8c46e92a710e6286c7c14af38ca22bca9d5c4f9018e4eaa6b5cd6b1ad2049ca4f8f811e464eae0b4804d00d613e49d580c32b292bce9218f8b08aa2bcc43788e52bdd2bce026804128ba12545798f22acdf56f4b36c88d25f259ae3b188a8acd31734b315665acca0762921c09124855686ad083f2accb042c0ea524384fa1accb3280a92486193c7c45243808211542e683f310de239492156678c9e4e7ab32c0a90d763e12b13c28d2c4d58de2808146ab7756ec78856058ca2592aa4fc159293d568643888012b411436020845510e22004038886707c6193cb1f850d2c95576e02d84089f7f3efc24c8fc0aa03058caed4211ac6e0844b02916084230844b1b950101524562a80d5012c0b02a410855c3ac0a564aa80d63704221154ae18fd9221e02944338871214621cc400966504fa5402b32c47d0902453c50d915cab8758dc10880a52146599402d914f2b8645749539032accb52748ae95c3229e2bac0c19032ab87286c43a88692c5e570ab2fc455008256eab2ec15300e158de0538210ac2743642eb9090a6e315ec9b8560b8b4e4cdaafcc1632659570e8ad88f1206554069b59500aa07193c9215501a2b6567c819541fab6e3f629e6c49f09da5402060c0c12c6d467e0b48534a2df057c27c95c2a2d7029486b515587d6078401848bb8e1217da40cc78d11761672253c1251032129a303c3430659153e2e8922a8a2b4fa41189492842314542a782110c0e455c832905d2066419c229864f2c26407c025932b20be57c4470886b2741181e10885150a9e309c76e8ea31cc63b7c3278ed504e20aa48aa8ed72742193c303515591e2057c27c8e4d2b86443c1ac8915aa0621ba108c5150a9e45548ab906520ba40cc22982112bf2407a108c08b0906538c8ab8d8d1b1e4f7418c804b04224cac21384eb20be09c42769061122a41a4b1792632765455ea0f919ea2ab14542a78edd1d46398c0c18ed522aa3b5cb17886710e621bc472865104e24ecc77089191db2286c762805b285945560c19647003e50b2882c29b2775106624c94fd2c5d0846045932b20be36346c784530ca209c43b384191f5a059c9a88303005600ec9e6964b20c61714108821488330f8c9f28157083254ba81ec481031a023a756c64f27ca181e93195f08a2b153c756803b207a)) (q (ReplayFast.packedGroup 6 0x5acc230829500f6012401c90b51fc2047415686b723015ace56990b4ac7f0654aac556589d6566a55bcab72aca58fc22983e521220994747925d22361d9c0a88ad9223a4b8c80f567783ba193c472882d107e19bc0fa83732d4d58feb4b9565aaca42d2b09c3e509da51cc50d5565aaca2adaa22c457288955961f280a51d6a49748be845702a21d9c56c917f25c6411297ed24510b74f4cad648118ec259da3f8c45f00d2519c27c816525f9189e2fe82410b9e175631395648b9342ecb59808c855b014c12087f1266908e642d866884330bfc0ee8043102e2044416883f0fc207d40f795fd2aea02f405d85c90baa08e411f82ad04312b4e0528eb4956f2adc56990b4a9e30cfc122537182ae2b9e3b3851e95a7114c33090912c262b9a55bd6b515a62adc9b8541da47621b440a85d708a60a2ca78537188a65a6488c4ab7956e114cb4c8fce95cf48ec437827728392ade1fc841108a604b41f2811f008a443c24e886710da2b6c439963f102a12c4275856902962adc071816505fe407a2b4c3f92c46398cad78481112e065425d85270ad12b4e8bd812d07f22b4a56cd447114e4dc256bc70d06192b4e8858fe10822047c17f8ad3061a0c1c1a186d50e1a0c5456c836115ce0db456b56b5814a099485a56b3832a401ab58c27b0cd55abe0aa936b247e53faa06c437028d00fe01f940cac57224cb1556ad88b6113475a56abaaf2402aa50c87729415aa613b827d1d1933be4df81eb13ad036e021814b05fe036a087c10f099923fe67d88ff19dd5a9e0ee9574a43f054c17f921f00e15a9613d8c5aad4707742289658906301a41598830ad4309ecafb569faaf205c20cbc481032d5a7687890eb0aee127c2768516ad3709dcaca5699a47621bc41f864f0bae011c0ee8277226248dc1b9964aac2f011cb0b5697808e22ca696cd2d1a560cb2b4ac2ff03e95a4e73d8e4d1db2519476b56918892114476b56879c86443c73e5623ac4639ea92cce871c86496473e56239c9a3b1476c8ed50b02588a92cd2ff1d1131a623484671df92f466348bd10c4231aa70fc72924b119e63b787770cf24d3a70ece1d1c3e0cb2981d68726064e62291c5230d1558f61e985ab03b13ebe0ac8fae9f7f0fc4b1e8fbead1f23cc349556785fe559a9a5d34b05e55146a289574ad1b156426455a78b22569ab45c59323955a2686990d5288e436aaebd1db1fee575c8e952978dba4a5ab43c43708564e649998536acff0a84176567d828e05d2062c4ab018a03d2b3dc61b182217cc07e5679829e40529d5c1692755520ea4181449fff127424c8ffe849b127c24e91ea848f0934123832cab830fcc1f885c5092a5702b36d0d304ea56dab34c09701263ef2b31c831045e0cb2b13c121093a2b6aae1c3172b85587604b809321ad570e18a82c4aaa71c043be54eb8186056c0a2549f8122527aa0cc45d283614e43b79418a93f53aca4f553d89e605a4aa9550188aa01040ac95cd0eca4d22a75c6b71867024461954bb84ea4262a4fc0a91f0930ce1328c32a8931e1c2a6543ba7ee1ce43818214a6b70bd417c820ea6b309040f84c35a45a1ce43828538922b0134b08802100ae4d6a303d331287252eca80450d85ea181a132c265248a21bc472827d289109960548265019245aa132c0a50152032422a8265046e093cb13909084cb1ac461a80a90192436c13280c904fa53ac064866100d2010422a806d07c6402c998846321a653ec86a84812865099605480c904ca3ef413e80c926b1099605480c9122a30d413e949f21b6010422a82650a1a17141f9886f283b2394a0e450da93e02a40648915186a09f46d68db1008211541f1850d21aa53ec80590d309f2030c0b19429028a508ca1d94f58d764372a1dc7630f0e1044685450d809a1204927802100b20854181943a84cb032486d864f218a010422a82a529ea17141f9886f0a1a20fc869826506b250e480554f5856236b46d8900b27120b74ae9549f81520324a4f86b121b5527e22a80a9019209f4848923b10de23943309613283924560548c350192016c48a925521b5245657593e9054a032413e949f21aa2454a75cfbd26b3597c868491581921154020827d26b242443278dad1b620f8c02694fb20162454869549f832a402a9acd23b10de4fa441f82a5285d24569ac9439092a0d6448a945ca40b1d8c1e18392986b03240c5c06d012226ca0c2c2ed07a61af2064c0c90d6606140c5827d0ca2570a0c2c6b1019301040c5827d019230d40c28651240a02a48ef8e0b1c1a1734b2590670ece527c8e8520594f6481261ac0c903161aec05491e6819353ac61a827d030a564c020959508aa0f8ca7a8183011a10ac06480a92a7953d602095952c3953ae61a827d0d7606140c594eb03060234215843701924fc4a7a95b701523fdab02c15920bd56563278a7aaa7b4754a7d91cc986b062c13e953d2c0a0f4c0c2959503ca0ac432781a1058e010416e82e10fee17142e6936f293a598c30b841318a22f3c61f821f0e9a0e5c1ce8c3527c6315ab31c18515d6060cb0ec0a920c5581632795c380821fdc2e680a923c1565632780412cea1fdaa9ec27d0d7606140c586610082115403683e329d654f405491db29f6474cab6d56d2b3d53eea23815929f555b621580c8aa7b01a424094332b3e118aa7ac0a923a5) (q (ReplayFast.packedGroup 6 0xfb411f88fd08be4994068856921d642fc69fd5570d7643f22b4c0d107da08fc2b48d3f04f6176435d90c29a7f23f42238ae3a7ca241e43788e511031d9c13d88a88ad3034401b83ed047e23f422f93cb02e223f422f90b9049e0a44932827b2bee17149b7957921ce1aec87789070efe16cc2c18c64847f02cc068c23f110203445718569047e047401b882b1a7e446c408911e81a32b8c08e803707da117c2b4823f10562adc068829500fa059480f8d3f80220ab47004ae3847e23be8488db100210e4e0f79227072522066bf80111f9d15a611f856910575acc8854569847e2adc35b80d1847e0fb48908e0901a108fe1f69265279623f42158447085e117c2b4882b047e42d486b885ba5fa4362415cfe11fe24bf47f9423f847e46048c1917d0bfa193c69f9323054a57cc822423f847e473c8ee881190b64f9211fd2fd239a4f94a32886720c64754439823f11dd15a61f688fd08be111c93285690b8a220441590b521a643649f2886f11ca2044a7a48818ad217141f688fd08be111c9328fe11fda3fcc01d83f310de239440886bb1fed20ae12783ed11fa117c22393cb02920a44932804b006e047457191cf23062204a3282fd20ca475c415820e95c715a42e283ed11fa117c217844708564f2c571917d1a7e1aec8c3881111ba21ccad784bb11de411269fc14907ca45fc3b38ad895c700dc2b489258b8a5a82477c1951112566a2b4c3ed0522093c47e845f088e4f2c0a4926507ca4dbc35d85691fee3ef47f68ff30ec22b64b4f8fee8ad30fb447e842b049e0a449b7808908be111c1f2868d0ad242d486993e510ce402c0ca96888ad30fb4127804b05224dbc35d821303b6006417e83ed11fa117c22393cb0292499401b811d0ad222068e79183093e20322b4c3ed11fa117c22393cb02920f94327856922fa461c3b08ad92d3e45fa2b4c8fd0856493c152845f088e4f2cb4f81490ad1203691483f08ad309ec131883d10ae48f490295d687db0fb440685691db6393473d811d0bfa0fe4346812d082a3b5457186110dce1b5c75a84b52c4d15a61f6880d11021adc75a8c271d6a39341fc812d2c46104476a84f3221e589c43388730ad1226e1a393729113508c2b8488187da203475a96931cc605dc44b487f84f23142420c195011d203642083ed101a45acad6887510d2029422a8fbd221e4342420c80d07da099435b96b690570084abc480d814a42d41f6c3ed0152203405984491d0656b443a88692d0d203605983ed01521a34224880c87db02cc1f64827814a3512406c6bb24b11f960528e8e8ebf112ca6045d9889a530446f94448bab528450d45cb91e623ba260c0b31ced12860fa90b507db02a473b41f5814a02cc75a40bd88de12f450d878710f222d42a64011956e5acc05e801101a20124a2980dba39e114413990650ca611bc1f292e3018605848eb926d09da10bc444814510820d64b5340d180220f9434680d121b23ef48698461052a11449f2807b10ce004cb55968881a300440688461052a01f40a4804701b611447f6811d055a1adc8e640db80a64f3c2e58047023a0bfc06d886d102a1adc071849f2399036e9f2910f237d03460238ff301a2473a008c45f0022436414a807d02ca402a008c45f24ba004414a807d02ca011c7d6811d055a1282008c0db24ba014c02383e51c0638147038ff3023a052c17f81dd04e60ab400891dd0172419427c816507da05140fa8359104e4924b5340db88be014c1f293cf01b60a5403e81650981172e35b8ff08983014c9e784a18d6e418a06dc45f24ba011c7018e051c0e3fcc8ee811d02960bfc0ee8273002248dc05c85d90b96419427c81650f06036c0a283b3107623044098539092a038a05ed6b3017a12842ea80bf9dae5a4473d80cd04e6203443380be892f222442096a6817f011c1f8849707e6172c2ec93a103ba194c6a18d3f08de0f9473180bf107621fcb5384eb09da3b641ac959a817f054402983e510ee1f8cad781050fca02fc44d888109821d7c56c480d8ca609cc76b846f07ca4924a23884f2d4e3b642758e6306b20654ae7932c8bab0294144846f08aa574401f87f90ffe20fc1f2868d2d12194cb53884f20160d64ab244a1817a5acc1adcab706b50d762e885fd048217521adc0472d6e11741ad8e7b0512402c27c943902c60d64a1489252d4d0d6e02380a50d6e3b6c15681231da90aae27c816328524cc40b195f902f214dc76c857307fa3b5211fc4bb2b5d02f6b5980bd047e3ef4b368e7a847f011c0528e4d1dae034608e814b05fe127c91493e4817b5acc029804708de0f9405e8fbd1b5a36ac6d78e7b02a611549e7803f22d61ffc3fc87fb107e21cc43583ff07e60fc42ff85d90ca64f2442780d1201613ac06d40bd80a6011c23783e503ba09cc0528e4d1a7e350c6a0811d02960bfc1568edb0022398c27c823f07da07d4413882b249221cc40a96a7285e0ffc071835906b60d7415585ff094202f21f6c2ff008e17642e583ed01b64fac071423f814a39341f2804700a6077408e80111cc613e41568edb05fe35046a18d3f04e648dc2ec85cb01b620ec435910f1da9036e17f82732d4e50bc1ac835b06ba0aac05e40118022036a05ec0b9017a02ec0a388e90322064c406824b065e08fc183812b15795ade86c96b5814a3b72b59cab72306) (ReplayFast.packedGroup 6 0x214e0249452906302cc6cf482b82ca202a413c4ff2b3518de31b840c901713e4ad447e585ee0bd43f2880b198e0d9c64f480b85ee0bd41b6837f191d1f9617b82f5192632841b98ce28d2703d41a380fa8c4f09e4a7d462588b211548be45c180b611f41f380692bb655acaf64181816600442e080a51d6a3b5428481811dae58bc2c6849910da48f41c9c15115cd06060528eb50076398c75a8509072650e41ac80c31a82016cae283e700d21894747804d22a200c424a81db07e221bc13d81808c4b175c91d828b2cee21ba2dec5bd0c250fb68e9857b23b50e4e059801107260fb40528e4d1d6a3b6c08e85cd1d6a393423e812d082e3b5457096272bb61c3c94045c1814a3b121f6c3ed014a3a3c75a85092d3115a62588aca8a13114cb5643ed84f60fb456982651cc50fb6052801107262bac0c9805b2af211f4ae2824f0c9e1a347268d411d6a3b6408e95a5006e1fdc2e296830d760064770879f068e1e1c56843939d8a09948b9435ba01a02ee2c4848480230d6c05d804928a64974008846f07ca0fe41c983ed082615a487b90bf21d656b4224865310ea21dc4348853111e553428484848ad34974327844d1a8615a42e087671152199c1459097211915a602483f90d1a4f2c148816101a2404c2fe827b18a10fb61c9835b01760124a29801107ca0fb42b4909904e6077480a865324ba43ac97180c302c243c493694d9085e20fca28456986b602ec024945300224f2c0b0901487db0e4c1ad80bb24ba004422683ed0ad222042e0d25d0ad211344728893298a170497190032d2e401a2e0d0952d2e42ea2b4d0b92d2e424a1f6c27b017600441ad925d07264f2c0b0900f0bb22b8a1c9c35b017600441c993cb02c2402a1adc01101760fe41ad83ed082602a423783f90d1a3a0c73b85fd2b5a4bf422488d910f621dc7428e7311e61fa4447804d05260344ad886530d721a4c74486250f5634121f6c3ed06b60044054853b8d6e3a121f6c27b00220d6c054844d1cfa59bc35d8e8886b7004405d83f90d1a39ec85a826521b20e4c026829306b6435c20980d10bfa21fa1c9c01111dd0d6e00890b51cf6099435b90d8820b04144054001ab2a540c000960111b9034612f95630be6084a008c0b301a202ec008882b2796058482240d181660342155c273276d08feb47887a81b710dc29c40d180222b4a05fc4552d210046059801101760124a2980bf0176497455b80db224102fe329803b07ca49949e588fd052205240b08447085a02fc83292fd04f61d9cb258ad91b1a363c83185c520c2093c0cb80d0817f4f2c0b0925d20bd004605d8011047e02cc05280bf1d1d08fe05980a50176004423796911dae08fc155835b1db2398c240819509fe5564a118571097644b443a886927423b521adc3e509da4fec43a86b72b5a3b6a155ced702a25a44026865300760f9434680691dba118c97e827b0ece3b6c56c964b1cc6093c76c85c5032a13fc24082132ab200bc2e08444847f3b5c0a8969107ca01a41498edd08c61d9c56c8ed9090250cc731401181660042068c481009a574c109936f2722077c418943c8023004405280bb06b63a3a008c0bb0022106c22384550556398a008c0d1002202ec05283f91dba104476a81230d6e00ec029868d1db656b443a887d10d20adc1f980650b8a08dc00c95d3060a560cb3d4011816608fcb5a82930fca209c008423f8cc20a8405980d188a6099401d80530176398c6a08d45009a030c99881632bf2064476c80d10c0e03ec21583032b9257ea068c49507e23b54b068866817702ec11f856901a20fb41c9853b1f8e3eec2248053279e1adc7e2453b87da03442b4823f01760e4c1f28627120e42fc230807b0026194c42b9007217255e4225853b2175241e06883ed047e02ec2b4839304e603441f6823f017615a41c982ff120e034422483ed0ad208fc05d839300a64f3c31383f91a7e104c8748c2b093e0c343898c489a7f1adc69f90ea920f0fb40688569047e02ec1c980530c4e117c03e816508924f3c80a86b72025189e01c8295202a241c85f84490c4e43ac0ab969c920f01a4240889700ea50ca313c45f02ca519c27c8017028205141d993c087270f947db909908c20a5403d807d00264234224900302ca55e484990952c424f9205dc0d1047e15a41f680bb0726189cb4b90bc87270fb40688569047e241a05dc9072d2e3eec4839697072609dc05d885788be01f40b290068727241cb4b82691afe02eeb4b803900a60f940ee844d1b46369c85c82ff02ae17643b388a911ba238447192490fc220a442b95fd01760e4a6bfc45f04d211342378d7f00f2401c00b84f9028a1e0c1ac83b32d4e230441f962b0a6d35fe1348165089a4034b378ae38d764062483cfb7211a11346bf890715c6424a483c45f120e01f26bfc44d04d235fc84993e50ece3e844374d7f889a11bc22f890700f2005c6bf90029b570b749274d7f89f205143c183b3118214e4b308536920f05948014811889614ee29d888d298917262e895668ad303441f6926511fa10ac223845f047e15a42e48fbb1f8e4bf47e245c98b9243ac85f881121ed17266a1864f07ca241c85e85fd2b5a4c8c43a82a50a761722483d2fd120e58ea6a1d0e925fa42e22b4c23f07da03442b492651f8e23f422f8fc104f6176435d8fca8ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x306aa61cc71166a0de461d54c1972a187c58f548396aa2d6c3d58b5e99a7334c1bb838d1622188c5ad4cd399a60dd459086231731334e669861f17f951e61748bd1199f2cc41c68375199d49aea41813e96632e445ab8377166108b6116926aa8830bac1f3861b0826510452c405d868e0bd41f3805d278949ae11993c4a46b028476d518d9de230cc8c64c1b963a2f4c1c68c1a8a070ea491a926b0a0548d691a93069b6b36d469881511a9536d60ac814f1b694b3e753809b1c69140ea3c83a90a064b3c93d4503886e10ec2178502a9674f1421a843b01124b3c5c0c0911e492bfe57f8b8116fa152c5c54b818a9215145c04aff96022bfc2a18b08a94301641588086a8f30d1c1d4830b246b1b541b04d1ba8f248d40578d1aa8f33a7c8a080971eb551ce02c8086a8c3115c22d8eb8a8b3100c26554558ece055c24f8b78a8a32cbc59b850f16594ffea189504a78b03b49e24bbf844e4ffa2a0c541177d110e0ee844303e1512e22b9460a88f1a8c15e543d8cba1112915c5d1048248aaa1ac49f0a2d50ce0a4807ca67b4ca499e93baa85308046bb540786a2191c170825ca7ff088c01847518ea21e629fdc3e308a2511a9f5c0412b414f2611282c2a47301a42419238a78f16ac3ba8534a6b310c4a594fcb855e3f2a9a7cc9f06ce338a99fc559289d141637386e10a094c5601c93588cdf19440ee866f267e099a543c047150d11b62369612a51f1b9c36b84aea5174a2c84c85d1217d4a2e2e685cf211916fe11685bf03c5484e0f58fd28a0749ec1b080c30a064d6a8c5c323062a095220cc45108314596329918aa1631dbc33a8777269d41061d683d69edb286c9ff94fe9d6345947b6921321624594758915720813ac60548eb0a42702cc8b252038572484a8f5c6512a5d3db604e8f6ca337114cb0d51398e1e12dc37392749aef0d142b74c97a40644e48cd4c8b85ea0d14196462f8c5e4f82633c7630eca47aa62fc38906ee322a62ec4bd192d2ebe29e93151aed2ea6947928a974f2e9c62e8ba90a96319a5d3cc5f174e150c5d74c5f8a8a152462f4c9186d20e0c1bd8c90a78308ec1218fd29c031eb47004da388ba368a9dcc4592d5d22a622688a8a743112ca62539b837e586287ac06b273516462c890f49aeb57146ba52ef8b4e4bba8cbc26b232d2d1e1a78b4695a3030ca2a48cda4ca2b4237fc6ff119918962278624a6e7004ca3353698902572a9aec45126b936b61318dac9c0b0bec702535b80d650d22a8c4730aa110fe21f945890f7194ca3995ac8b9756b42fe85cb10f54cb63a8844491ff12f447f42ad80720ab2678c4bd19e14bbe27994dea50305e4a5544e58aea139292cc4832453022ca7193dca383059c9e5519582ce4ee211ec23d08a256ca8c5c5fd05524c8a8b5c2692b2918b634f862ca2a319eca25511f83a607541a68130a2131b543ce509780de2d927fec2f5068a4c427edc159007d3f2e6f9930f0bfa193c23786949f8b1a8c1dc879a9f6f0a3c8844fa18ab60af2143c2870d313a5e74b8eb90936392274bc49d09323942703c2e126c9380e1d583b703ad38063d287ab19c536fe8f6918b093e3ff26dcd14322ce127c7ed4daf86421bac26442df85be0d2c9624da59d660154716428d9b4a3a5a143c28d050e43fa6d4c6991d3e0a047464da79b4a1a642e78e8c9b4b17342e88e988d4b0b849b445bd8d4a08c42de4da38eea501a6cfd5cf26353676abc8195104e0164afa808c9b33193c22b95f0969f061c8834b49832a15b2254c45d09512d1e3ed86390e6d233619a80d706010a2638d85b911990a0e141828921fd2c9e0a98f08870f2c9c1c38b4f168e0da45a44b4f86f60dbc5a74d93889251e2086c10b021a02226bbcd7723da15dc8e44d778af2160c8df485da62a47cc8e0858f23d1044619494f281cf044409b80e7278d1e4e279879325de21722add24f076e02222aac55b0aaa11126bac47d2b8d044e24881130195355602594c29a8f1c1439c4d2f87521d6a17dc0a905f534a621a924e985b016c23e840a95b332a4130932285f735dc6168d55013a34946bf82fb019a1b6c18986eb06420bd46a384b50262589c20b84111a5e013c56c42fb985a027469282631a520bec6954d7180264952616c09d0dd61b6c1318d891ae2366425b8d77016a364c6ba92651859364e131915702ba503c6b24c2d85ea36146c18d93052a09cc17f849f1859366613194a7105602d46c24d7184c635c48ab8d989b13012492e81671a7d0bee17b82fb0306056c09f4d7f816a34d26bbc263013a02a46b38d391a87455c6c44d3f8db61bac17a82fb095e03ea697c293049e17a400c4c2b847a56ca573c46124dd2b8e17c82f500960a5c1074ad980d20be417d83e723292b4e0af880a956f195422e94c6920f1854353483186fa2f82131c0b504c60274483426390620c4c19082f515a62adc0598db924ca514c14a8d9d002600cc02481dd24aa35dc0958dbf0022194c6d493e9054a09cc17f8263158620ec031882903dd2b4e05980a91a5d2ade3308831156e2b440598d9c95a31ba436d82f905ea0a44025887f0bde085a55bc0b31b4a00e413b81dd0ca211342eb923b2c9623be91b886f107e23ba483c0b31ab923be1b9913090ff0a44025887e91b307740219694910309dc699487f849e4d6a42bc45d2821) (ReplayFast.packedGroup 6 0x3b40728235039e0f1c29a84110e1a15bc3bd8a2b252d08d60a482e91702140c125819b0c761aec5368c6114c21adc17189f52a6a0ebc1e7853527321c343bd808d0dc613dc2b68253046a255413d8ba71cd131ae0a7900698470d1c6114c61948604fc9c88a5297034f2c03b80ed14a529861a385030d7629b45309379078e1434a508b811c4a02747314b8182b22e0261cc1df042529860a486d306120c2c9e58a4313e327c40ac8d9493e30cac1938d2c939f0f4c09949c1885a10ec2994955acf239b2125c2e90292140c4fa834705ea093c6bb8a530612306c07686d30a6a01dc665824a929f4f2c9368a5280bb0ba40a4850300ba0d1c4fa819b088210cc035806718360524299937907a61dfc4a5c6b7082d066e0cd89f10a0627044aa82e905c6252c130894e9383066c4f884410866140c4fa82e905c627040e783d30a6630e44e78a2693830ba40cd89f100d6019c00a8503068e298402e89c10add30e6a4a8c3900d6019c73185891ccd30e6035806902b22ca42ca907a8f7708743dd4a8d843a53c419f86f52a75066e1a3819b026527069e582e30d6e1ac44e0818b015202949f490c50022436a4e0c60927d225cc05986092d6a060476f49739d0e004473c4609936615ae04e80991cf5066e1a3819b0616140c17482e306124c1c9e582eb002a27d40e783c70386290c2b58609151a39ac4b98279165525ce0ac90748c130c2407e936f03be021c2868d6f0122354a2b5c3d327ee0f1c18482eb05d215ac07e864b03be1c8c286456b8d6e0f4c2e2856b1ce254ac06480a9230d15ae35886b7078e0b8c174856b0c121a646138041293e0fcca39886b0a1a38744478e152b7a3822304c0c9015241122b5ce631cda34b4a5094f904f61654626419b8da61c3438387111872032c07682e901d201dc07286d50db20bac281834705ea25cc665850d03364de463081cf03860f4c358864b0c121e6c11695330ad64df45d78ba706ea28a20cdca43028a070c4e0819a98c31b4c3868c390196005428180e901da0ba403b8973199614349bc81c32942318261cc347187227d4386834701d231aa642d6a90d3131be5968b5306ee2de2635cc1b0a6923d62a588f498c70a3475e4c61a0c602747944c39a422308e44d81cf025d2986735814f202528d63b28763231d277e5b28b6f0a1e2d9a4edd2af29e1005630d95830029270621b95c892e72dbc5a883771655066e1d6819a802b186c20b80148f1747b4776827928a101764e089df146a0dd44b9401d87a6505a00ac0150e224c1c28182e913b60bac3c58bab003a27d430d83cf002a16ec39183470e220c2c983820d03fe0ba4281813307a6298402e8c8701a1298630d8433088214cc95289c114c12eae1e395308f171e2c5d5837516d72c543108b6a975732a43108bf28f172f3c3108c508be714e42db449389261d6c37643cf839e505a00ac503003a0b8c17489db05d600544fa82f526de032c07680e904264f2c0ef8c2518c60f3c0e787dd2a6254d21e7c2e918c21eac2f98b57196230e41e784dd00de3bb22f9c7ab0c361d1c5d58b1b16822dd419f86210dea13743978b8d120217cc978868d0f152eae17483cf14da021c521837518462eac0418f2e879f0f4c1e787d50a6a36d2630cc61198209846424c63991233441308c6e984b1c841d7850c975b101c03092090c2d276e17189da94ff0eac39182310a19276e00a801d0c36140c4fa8347141e4f2c1748a7f0e22276c61d8b5b00de2d6c65a8c1b151a3314288838d04f6335433d8ef293b70d1c281801d002a283c1748a7f0e220c2c07293cb0c3627d463589db166a316461289dd2862306c5468c630a22332c6668059175a070c0cdd26b03352eb65218bad01063c92666c71106162cd4665850d252e36d4a6183d32551332e1d683c714864de2643c6ad0bdd31ae507826106ea2d0a546ca8d0a69306e0e78132951b1f54954867b2ae129fe6668c8704c231aa538c1c912d100561758014941f03a490842358ad630ccb3c823504fa2e9a11ac14f2175005600a94168347068c95f8e408347054c7d74015803a0f1c00a85c5068e0ba40d182350261268e4d18b1116420ddc58549a38ad64df45d3838d06ea2ff2309cb150c462db211ad36f0c3603b410981df0a1a1c94391840d28f1068e00e82e926de0f1c30d843501964f1420b81df0a1a1c8c60840cb868e04c2013c30b0db2032a00ac5c5003a005401382e9042500764fa834705ea294ca8283092af624f407486d30c26007401384330882068c29c89a305d6306c50782e3078e08d492349a393ea24f4309843314a603a42208539068e54140d183090db255ec17580e913ea306c50781cf292a268c3118a8d14e22974268945914fd306e4b78623128d184e1a383090dae1b4c52980e901da24f4abd95050c36140ca20850d0756306c134928b1996184c356807704f2369c6674ccb99a65314665837517195316a62862117f209845ed54c5999a0984643528b868e186c12d4c1b868e186c12d8a5301d20eb41e383ab068e0c2436b893d2af6541430d8c1b0c2a184c8dc83e701d203b417486ad00ee16fc9e28407189e186c6d3928b01263d5260dc2e918362f42a3cc4151821510652980ed01d20d1ca82957b01ca140c49e9441177e08b4174947919a6306ea61861d0c46)) (q (ReplayFast.packedGroup 6 0x309428189f5160e04cca418257161200745c34b078de61bf45bb43cb8e56245c4808b5d25e2565a099caf9079e04ca12bcb9d16f233445c48917173104ce4ef81df002a0d1c09983cb1d62095c0538eec84af077c1a38133079629c44ef82db13ea14d421983ad0336309400a850312ca2cbc583825717312cbe53889df05b627d429a843303be0eb40cd8c25002a140c1a3813307962c1c26e825717112c8e29e810f15fd2be61a381df064e0bd43838ccd0e711e2e53889df05b610cc0cd80150a061e2c64189f518de2cd429a89cf15f2143c81b4af996ba098459b478b8a06066c2198a7113be0b6c59a82cb0f15245e26e87ab18c11e2e3c589f50a0610cc53889df05b60054612819b18de1bf40ef83ad072a2be4591894f122e320c5974917966e2ce43d2854909ba245a591c34716460b3c585864504b91e2e53889df05b610cc0ef8c250a0627d41a38b3118de1c441859417039e0f2c8cf89cf27ee253c26e8cd3174e1e2a59acb3b168a0ddc5914a0f8dea1bec5cc4917966e2ce459a9597122e1caa16dc1c905b5277e50789df08be49746544b3d867e4f424efc34713be532c2b794130faa1dfa4efc43303be0eb4193819b184a005428189f5068e333c1ed81cf0392277c9fb8965160e095c5cc84dd1711095e9fb8b3d17162cfc5c387a516ce3ac41bb82cf165e095c58c4b3d89ba143c5828b9b19961e9c2a48f9b2b2647e2583cb73167a2de45bd87a71d622d9463782cf162e095e100864704ad277e1ed81c9039e06844fa8347160e2d4c57e8b73167a2de45bd87a70a92262c758891f18de0b3c45f8b170b3a080412b864713bd2c1e1ed81c9039e2c1c9fb8d2d17322e745a28b8919a21eac04191f32b263e42696d3f719a62e2c59f8b8701061e947c88dbf2ca24f9c3614cd38a1e47b4584c7b10f4e2e6a583cb09160e2c043d3850f23d933465c48b070a922e72667c34705ea077c1938ccda63a04ca5b5cb6b16d9332e5828083168532a65298bab809601e2538c1df075a140c1a38bab085e29c40a14bab868e29c45d54c898af615dc8514c878c3618546084c83839e5752630c72b122e5612309c61316d1306e5c38b830c462c625d5c19b0a06077c1d68143086e04fc00f808f002e00545c0c07924cd10ce1a38c1b0865036e21580da860b0c1407280ed05ea4f148aa843b087a4c9424944338866505a44dcbab259d01fe0a4889b14a64c6c2318027034601fc0fe8031086a10ec2b6443383be0eb40cd80150a060f2c21981491136294c5c0804b00f210ac217808d0286308e611903726fe028c82f4c23975e4dfc05181571f512ebe0ab8fac9703052444d89f5046a04fc0a1931b003e10dc9f98c2302b22e045d781571c452ebe0ab8e491c9e395c24c858b175d308e5d58e511dde3b8c7538ef71d7238d424e857f175f0a9c6414bab975602540a98fdc9757054c78a4b8182ae391a596cfdd02a63a9a219c1df02920eb40cd80150a060d1c521843310ba2cb481b80a7016a3b5a596d271085602344afc95f13e3026c05a8f8092bf3d8c04e915a90bb2174938842b011a252c819809d1e3d252e04d80b51e45217642e8159016a398a42ec1591cb9143626e87b123d9118e215842f0ad910ce0a489f527320234125d25d24cd077e1a3801507aa1434369830b0a06070c0e48a431b0e02d46c7419b984a005428189f5068e0eac96283d50a1a073c0e181c90e4a1b4cb2a830b14860aec0cd81df15fe365a0efc9f127ce08446c5419b8faa14d20b8c2bb285a0af200ac19b02e200541e781df13ea0d1c17482eb1702105c125863b0a6a4dbc2b741df8196066c1e78015085a10cc0b889f5068e4f1423183092796077c125853508ba1f543bd9297078e04ca231c17108c60ba45c0446382e20f3c4fa870d0a6a00540cd824b9296118a013c34701ca009a097cbaf10b9005600a824a80bb25bc4af9494802b05c400a893d13ea0d1c281805d05d21aec60d86b106121b54abd812f02660f1c3cd89cf165a253e5ad894f17312cb659687b1174f1eac5ce4b2d98de137483849cf96aa2e241bb8b2e803b1e945c5401593ea140c02e8171002a00749fb83cf12ca0ba417189cf165e098459f49cf85c60ba44e784dd165a098459e49cf990e2cd24b2cb5316b613745aa495f92be13744b2494f86ee2cd20fdc24f082500564e781e502e2253c02e819b002a0b1c4fa834703f651bc10382e318c218ec13c8ee683f7525406580ed025e066c00a834705ea0ba45d381fb1756308a630cb0b165a2a345914c239872364428641fb849e07ecb1493c4974f4dbc09983c718c1273e0658305068e2e9c4e78738974f525406580e502e201740cd80150a060d1c4b89417039e0f1c0e18b87160a308ca3793ff166a3224612850d173659542a48ba699132d6c1178c8784c22d0a611c2f5002a01740b880cb282e0f1c63080ed129e0ba46118b3498c3093c7098246984730e428682791a912e9e31d91ee82e304bc0e480e902e205bc52984f788be23f2097c503068e04bc0749269148504be1a384f7025d29864aa961d246925567a0961d1d0513de1a3830b0e221b4c529850305ea0f1c0e181c9048e0ba4630405d80ba092e20b819a846b052444d81a280bb0ba402e81490336140c4fa834704961adc31d86bb14da2e046308a611846) (q (ReplayFast.packedGroup 6 0x140c00a801d06460f540e781c30392009c03f813113ea14d411294730446089c1a380cd01da039452180cb00ba217409f881b006104fe216926d005252cc967405d80ba2efc9928961128a25d44b3897112c6283c28784dd020e509a065d57b0492560a03fc01d068e005403f4027868e005400e802700ff0c8c030c7d507ad009e1a38015003a0c8c1eb87db068e005400e832307aa07240e789f50a6a009c1eb87a3038606842818061019601fc6638cd517722ff428884dd167a0834480890b250622fc500859d0b4614f42a4817c80ff009c1a38015003a0c8c1eb87a307aa07240e181cf0342140c289813f198a28cc5188bb717f6083416982cf187631e43e5822f0456335c9e2822d14a60c2c26882090db232f403f8252827f009c2898347002a007419183d70f460f540e181cf0342140c09f8bf71742137411687cb17fd08b63a08549074e206209fc513068e005400e832307ae1e8c1ea81c90386073c0d0821b0a0604fc1168a29144e083416982cf186e31dca3787cb14fe08bc1158cc11992330c9e2862313aa0e9c529830b1202082436c88cb25e201fc302959707f2152c2678cba845b140c00a8347003a0c8c1eb83d50342073c0e18513027e1e8c26e8b3d1202242c94188bf1402168c2ce853d0a92459c1a38015003a0c8c1eb83d50386140c0bec0a30f9632fc0878aeb1f1904fe3d18bb509ba2cf448588bf0b46167429e87cb1776150c5d9810f22ce2bac0518f8c8197009c1bc82f100c20d1c00a801d06460f5c3d183d50386073c0d0821b027e348c60c8a93178a2a4438b86f5067e0e7c06580ed01ca08b46908621137a240448488cb103e213441981071a3a08cc18481e5145653c4087809b0a7a05f2119c6d90e22132c68f83f90c0904fe01380610a0600541a3801d06460f540e181c9039e27d429a8511041a04fc52180b520bd04fe2818015068e007419183d5038607240e789f50a6a1444529813f046a49948248211184504fe288813f0286005c00f8437085e022403c889a841b40dc521813f02862cb400b81df885e01e2030c027068e005400e832307ae1e8c1ea81c3039e140c4fa80611a26345c65b8bc3182e0dd462d946f1a2a275448092f113161f2c68c4061868e005400e832307aa073c4fa80270a0601841bc8cae80c3009c28189f500c20de465a4061804e0d1c00a801d06460f5c1ea850313ea01840ef86230c420de44fa8347144628846588cb30e2208b418541df8de21e8c0e189bd12024bc41bc8bb10f9632e4099c549074e565a030c37917e9009e1a38015003a0c8c1eb87a307aa07240e181cf0a0627d4013806103be04cc5a98afd16e62ddc58b86f1137a2404978898b0f962dea099c347002a007419183d50392073c0ef8061004e0f5c0e1832b0a061f2c09941ff917a1672099c75d141e1e8c4fa813315f62d7c5aa896516b60e9c1e541338eba283c0d089f5068e1d0c0ff8b01170e2e2c58c839f137a240446592f10f1a2bfc4e7946f02662c8c1fc9551170a100c5b341ff8e860bc43ae8a0f13ea14d41a3850f03fe2c145cd8b1f0e3215244c5891b123a247c46288cf113a22fc3b48a010b3e253c5bf946f16da04cc10684630466132c24386d9091e23a4185856d0b8e49b42408d1a84670fe42019551172908368b6810f01462bac7c941ff8a1e1d7450789f50a6a0bd426e872b121622fc2ce853d15fe094c36c86e7092258dc83541df80c2009c1a38015003a0c8c1ea81c90386073c1eb850313ea1f545ae8b79141e1f2c12b4061868e005400e83230fb60f5a013c61b2b06009c1a38015003a0c8c1ea81c90386073c1eb89f500c229fca3987d5183614d42028401161a2c8457b8b170a1e13740418f8c804f186c1a38015003a0c8c1eb83d50392073c195850313ea1c44a8281ff041a0c2c072958300ba28ac3e587d5060a08cc20a8b6a803b007430d9583003a005439c80268337256c4ae8030804f0f3c00e861b14e2277c16d843303be0eb4193819b002a27d417a8c830a6a009c60d861300c22eb4043840508022c345908af7162e1ec4287808303563e6c98e8f3c8803188c5c88b4116062dd42878083080110165bb8b991686332c58f850f08030b3c7b1406180c253045c7406180c22c6c30e8b1c80c318843118b8c804f29c44ef82db079e27d400a8c830a6a007430d80270866077c1d6832703363094281834728de1e2c20384930d3610040468061080a253c4d1862116b22e5c1bb8b3288031004209469b868e1c44185950503fe27d4182449392de25b44a34441886a45e2203c71105ea4a7c2dd93e107ce101c201869b27fe1104249478b802a007430d8a7113be0b6c21981df075a066c5b5929f2372499a39cc61b24e50f3e00a801d0c3629c44ef82db08661f541e7867b0d8d0f3e30d834704ba105c309401d803a1f541a38015003a1c3439c878b14e2277c16d843303be0eb40cd8c2513ea0f6c1e78af9170d1ce63e88738960f2c1c05380a921452c1e73a80b51cf52be64fa8b7324ce564c8dc8b23021e2df4269906c8f17073c3eb83da879f499cac9808d273204ba00eca7113be0b6c21981df075a309428189f5068e1e2ca3783cf15f2007409943cb8a920f2a099cb5716062e4c5ba8b8f170615245078916803b2be41e78a7113be0b6c21981df075a) (ReplayFast.packedGroup 6 0xb6412a84930d3600443678d430c111b3e00880c92c2e34cc8ab8d828d373784b0b8dc6892708b416c84930d764fa417182dd0cc21b9436d82f705ea1dec618461388fa016ca9b86330819168e116825505b2124c17a887f049e168c309869b27d20b7400c862d0c7630b234dc609019234ea309c22d092621fc284825505b2168c12786bb0c9e0bd423786090192350401d87f70b8a00646ac82dd2b2656e46a646098c123792249c6610a6a1af416c822d0d360b749f486df04aa1ba437286db063a17bc249841304c6184cac982910f42167c6818cfd0d2231f234dc661045a095429a86e50db60bdc17a86bd0926184c13193bb07a61e0461846138c9e1824132939f1aa118260548d388927124c6f245a3830236b22a3c61f24250b6616c929505b2095411685470d6e21fc6b48de51c0a37243278453275d151e6f285350dbe08b437486db063e0c4c24987370a8e0794202825b0b460a546ff85d117a1168e24985350d79151e24985350d7a140e9328dc88927095411686b91bfe599c70242d984aa08b430488cd05b202746b342d985f6193c24985d705b1124e01d87f705f50b6604e8d6084ab14d470582550152355a12ac5351c16098c12a8d7322ae366a12ac535013a382a11ac7a5149908b611a8dd905b208b411a831f0626095425192650a050c8634187a5149508d617d8661046a08446b24235816a374a116c22d016a08d2116c235045a08ec6e48de505b20844571849285b3026c6b44235846a35ec6ec82fb0cc2098c6e982111b12546a11acdd905f6198437286db0dd6033411a82d91bba1e046e984b728a90b664058d84846b14d46ec8ddf04c608d46ee8ad31b0908d617d82630ece22a4473880126d634d40ae8d84845b14d41168dd905f61984360861b0c261b9436d83210d3608d46ee87810ece151a11acdd905f61984131816b053d08b630987a30a6a1b9436d82f5046a098c17d81a10cc21b0430d85a305b2079434d82a302d6059c3c087390a8e1cec3b387cb0fb61f740e481bf1b020bfc5f78beb17ce2af45cf84e30459151e39c85470ed2301a34dc2f705ea2f2c5e4836706e62f342a3876885b30bec33082d91bea08440518d7285b30bec330844d04c6193c05782a905b2028c36742d98cc21b9436d816b0f021ce416c884325f257c43358dcb0b8a1a6a367cd25042234e22d1c61b06430bdc17a878b16261f6c3b4832106e60de4587432185ee0bd45f0838b162108d629a8e0b0d9e381432782350642168c395878b85ee0bd43c5836b10611e2e17b82f5161e0d9c588472b9c0a1b9436d81490e721e040b4816b1a8235f401e91348b4708d41df8dac86431cac11ac5350d9e1b047028613046a0c842a3c7db0f9a301a190c6130d9e381429a86c1046a186c70587a30dca1b6c18e832105ee0bd43b48b1317c62fc44ce8c07180a1f4c3c087bf0dee343460185070a5a3024480890b24ee300497888bf122e262c2d1853d0a7e151c5d181a1297a067422d882b1a811da63d1831d06260bdc17a87cb0faa1f741ea8c1f17fa2fb460e8c1906e234345908901037e4bc44c58ba4846b186c3d1831d06260bdc17a87670e761f6c3ee83d5046a18ec5f2837317e508d60d082f705ea1da45f48be117ce2fac1bc8235161e138c0e48abc8ed306841b9838b17f22fdc5fd8b11046a07242718abe8e770bdc17a8be306e62fc2367c5351c16184c35a86cf1bfd1ce617b82f5269a1cae17b82f506da0dfc5f046cf8a6a1ad436f86db063e0c7418982a9057a2f1c5ee867f17b6187439d8bde8c2714d418f831d06261b0c33082fb1c16376470782bd05520f5c1e08bd68c0b0bec6ec459facea2bbc6f745358b3e1acc35585348b3f181416384a306260c7c2cf8605058e0974309869b27821b3c05882fb058e0c7418982f507ae1cac7078dad1b922b9c1e08d7d05fe2f8a395c313063a0f5c37286db05ee0bd43bd872a8d9f1b3c302472b853630c2367c59f058e19843634613858e0c4c18f825d0c261ba436d8ae30be9184e36d86e90bdd181630286131bb11a6e02596108c2718142cf86ad1bfe3814328939f1bc918162cf826305f6198436386050c12486c0c180a91a55182604e80a91a4918162cf82fb0cc21b1c466860505f602746b692b31ac1181617d86610db61b9436382630ef61ba4466831f063a5224241925524360ad43ce801300b61854353843100f601e417481c10fca0bec30292b31c36160c70b46059b9a160c6e8459f8d621aa429ac5350acb37646b282111ba514d605a809b1ad2140e1088de48947128c69a80a91bb1128e24980af1afd124e0538d40890f15941dd81170f3a1b8c26742238746040442640e584460392231d0a91912429a219c4331c8659a478544338866388c0508e4c886759a40568f10880f1d6c9824405a7b217da201d00304ee4052200c3af0f390f3e0c586088797120400e43758422499a111c2231b4202bc6d840b7816e3ad2182c5d71ce50b6e04e8f6284af240c3984235a9d222f42d142339212240c46392cb0bbe1b3c251422f80da02945834227814e02a48ad4223815602b46ed420d953639ca0bec271175104fe1378ba881db022493340e59a6234dc05b8d4481970cacae4407f9d560904745405d9ca23fb40578fdc804f10b421e868a803b01640444015868e)))) (q (q (ReplayFast.packedGroup 6 0x29c713400584d2171479a82971e8619443fb8269052e3d0c3658f3307823d1c4488f351abe357400293050bd623147a040059e6a011478580051e86114c2e2843b07d61b542f78f3b119a20ec43583ef092a1264b188f3c919b48bc3578f4491233cd432885c508760fac1f48d5f1aba1d74384964b0dda01143a78f0b286e0d6a365c293052208d471341fb9352389c36581fb11212316168946a915310b400d807a83f700bc00d83e7052227240fd82128d9726a4713842d00361b2a44cc01b13525824713423598663cd201fc03f1e8608d433c88919e6602d479c467991223cd211ac03f1e8610b400d88a9138900fe01f89c5046a09b47994235846a1adc7a042358d5a186c1f38f3707d608d47a2403f8cf200fa11ac611046919e621d842d07d200a421a8d5f1aba19e479e8899147a22d638584ae91333cd424c8f3a8ed71dac3b89304871f1ad47a0403f807e0f9c79b83eb0d561ad47a286111e8208d62fe8a46807f3d1c44c87630eca3d0c79e803f1e660f6c1e088b5046a0e2c4ac838f052e05b479882ff1e150e3e71380a71e6508d67a388990ec63d0c3b28f3d116a00fc79983c107b608d450e837912b223146ae8d5f140a0e3c21d802d05323c6c10582012872051c522899f06be29243d8862314823d043549524918b059478d438f887a10ec3ad8a4d260a1e943838a48846b3d1c01f8f3307820f6c50288b504d222643b28f3d0ec63d0c79a843b085a0fac1f48359117a389c0208455071e05240a985391e1612b49fb9291046922f614b957b284608d245acf47007e3ccc1e083db11321d9479e89c504de0e341c483771c4e25645028a1d02ca52bc1af9217046b08d4524403f9e8e22643b18f431e6a0f9c79b83eb007e1ab435b8f450c223d042fe89d907060e241bb8a47142628bc44dc3a9248100fe13482950526389c7988455293e0bcc0ee85d110e248dc400838b007d226679a843b07d6226444d826911223d0c14a82931c4e3cc40208455293e0bcc0ee861b0ba221c490f8aa127d6200478585f51e7a00fc0a4941a913710b400d89e111363d0c454c28f113b01ec713489b87ce3cdc1f586ad0d6e3d147a086110bfa2aa244ccf471e660f6c1e08a4a9123099471382690522140c798488589da1d84a0a488188c251c243fc74b26652176191831504b921362e881f08ac7158c926484384421a4447c483181d2294a415c21d059a091240cd6470306007c043480b89da11cca5147e588961e2e2bb84ed27611da63b38d148e6f05040d1472b960e08bc0598ea2841b1cac1064667858e42fc33382111e85199e05190d88c1f156c0ce440b854e51aa02fc05f0c1e102a285c4530ece58bc24c950a86b70d6c80280b520150d6e1ad90068807194413d936086b71e2c80a835b2006100c281435b8f1640543b48e590ca2402c01d844907c623f422f900f06b60fcc437886710d62394447850b202e1acc33387612031142e234850b256d0d6e3b48e5911fa117c807878b202a402c22485cd20261ac480b84690e6e22341ad473790d21cda3c5c7691cb21e2c3f287691cb2402c04e8f1b28a6004c02492551f4e405c008900927d20a94a17883b10d6343c80647e58ed23964139878ba4ca400a3b4c0a92015001e24e81210072443c406886d10e2079c40a82b701ba001c032473b80a64f3a39cc45128691cdeb17900c8e5709f4a5d46e9a96a4912253c4d5020616d42d681a10a0e129a294c52927391b7e37a84d311ea226439746cf869e1cda34dc6f5091223a2347c3b72c0503f61a4870701fa55ea33ac7052899152e2a583a711ea565c44f891e86bf1c1cabf413982720d7a08cc1192a3118163b388a88be309ccb53459f802e0502211c4bd084e1074211857d0b3e22d42a6868f1a22523c1fd459f883a224468840bd8afe02f22b2c46b08d238f229ac525095d142613d850383ba175c3288453247623bc5434493855e57fa17cc45505ef09d4ada42d98306486a135cdd905f619842b2425b838e0222116c22d04d609bc17b825b0cc21812135c2f704d6198417d85031a8109ae12d822d0a12198417d826b1bb1096e116825b05b2198417d82731b910b6612d822d1c0a0be429a84930db61ba42f88e0504d21b9437582632776167c16c8d89096e1e0413b8d791b961d9c24f8d148a6b096c702822d0a1209f46994509845a09dc70242f99c0a096c11682f90d761ac4702825b045a09a4284826327760b646c4828b1b9e37446bc95571b951426702825b045a124e13b8dc885f30a3c44042d98516370a12dc22d04d20be417a825b0d621aec35b887f049e381410780190066171428482d91aae34e46ac83f30ec6221216cc26505b1096e17b86ad0dbe096a17bce0504f608b216cc27d1a71096e11681e505ee198435682fb1c1637fc2818d4104b637dc20b8c2d2525096e32983f90bfa104c56c425580b611f4b1c422d8cea1a6c29a831f0dd2186412d822d09260bec12a8e050d6e0a4c6ff84132449096e29a86e9063e19d430c869b045a124c17d82d904aa0c7c1898e051b92004435b86b91bfe096c70782410b9617f46fe8bd305ba564a33ac49305b201a411686e50db60bdc17a83e708fa4fa417182dd18620e1c70286b90cea1a049a9877c8d37124c304c2fb1bed168e24085a7031a4cda249c5a3045a) (ReplayFast.packedGroup 6 0x6c1f38a210f7a4ca403d88fd28a61dfc1348a2b082604d45318a590ece325c2e8913a8f7b1ef401184351462027471f8089030639c2518c0a90f7928ae8fd8503225d28863de842d1456006c03c815d144202747974a2b8c36283c75887bd1442527c04e8e3e944f1c4c25a4a21941e08b4758842d005e006c01184350112493c0c482a514420b74170807b144e4e54515958f04260d1c31d893500c62682515d027019257fc74e4a279c4209946ad4a21941e1adc75847bda3921ef477083e7235a0fa40118a270c36103c0488a211f15289e1f391ad0f7a3b845078eb107d2008ca4f841114435274a7791da8f7b0684216801b00da1ef2507c1a1085a006c05380b51dc21ef603c87bd20d128061b38a3693eb4fdc07c49df94d629cc4e7c3e907ce138c26b89372a6629a24d4c7090bdd268e26984e1127126764ac8a1d06f2292a4b7c48100d213f4a1e496d84ee57a2282c48329c6022c046959303064dec282890690af01ac27c885692d3061c98d49658a6203c429b495bab5a3b2a4a7c0a91d85251e2339680928b3fdc2bc8fee925f1144aa3491f88a25902259c4b3029e05440a58e509237029c8ad4917814e4502488c45129fa4d723e8c7d10d9d23d61bd8cd891d3162467348e789f618a2462c49d1fd920ce8a6881f854e3dea3f5c0170a4314ac29095068fbf55ec07c47bda1ba057477046cd8d061f343bf468f88de4cba343c3510d1d18b63a487010f7a1dea2ddc7d50686143617192c4896756fc72181571cfd122e3a78780862b2b3426f84e318b108264fe87b313f507f63df82c0836f13fc2408b48834f042c1dd855f033a4a74a1c85b282f70eb41d5808c825713540818cfe824b045cb4640e9835a338468480e91a1604945b8836b06fa32b464e874f0e1a1f4c95541259a1233840d680e91a1614ac3e992bc82131a1c9c641018f464af2074c33d0f660e141bf836d16e2327465680e915d2042460a83452a7e0804078830919da1b544d6836312162f043f5810082130cf40848d030e22082c18680f119da26b4485890d0fd6218c0958c8109662f04080c101034e0492084c33d13aa2404486881f10c6042418b8315025632042598bc1073604040d383c502f60b1c04082ba82570e6416683c5034e04e45e0410993aa2434431890b0fd624244198623067a04246408399059a20ac1e281e5034e0c245e086d506c5042619e84b307622f041b08101034e1b5428640e994ce29940e5834701d220c410481fd021204aa0d6cd0919c20cf40d68c9d0916242441981b7068e16ec62b946f1a0618b4685838506da2dc465680e9260e54fc41886d5182a0794311882b28863202316c34728de340c19e94cb285215bc5b88c1503ca0dac31188c48b7706dc0d68c9d19c20e0c1c08d0b29962dc20dbc1b7182a018c57444b3a7de04e4685838516e106de67d8ce115d206dc68481ad193a122c48587eb068a12cc1008c57067a0e0c1c088e71a162dc45e0870d02021436092830a896706b464e834519f6338457481b71a12138c3db8307061215bc3898d0b0fbe33b4287850d233e4392245cce119f61edc19e93d119da12cc57484e3036e1cbc37886f31a16340c2458c15068a081c2b7448b867a1cbc3798d030de2342c399861b0d9a1c4c17a87170c42341c391862d0b7632048a892270416040c62b8cf50916098447486ec8967338419e8cfb0f6e4f444fa8cec835b34246708cfb0f6e0cf41be837f06ce2dc46858cad27de54346408bc1035a12cc4868863119923be296927889672a8c9e88a9715d233b426b80eb0a5a1c2c25948e78706239c6854125819a03c409284e119d923a63a78cac91cf0da41c08cad2a1a2dc2467c4d7152d2336168839907890b961a582e507ad12ce259848b19e923164158cad27de320244ec703168d2266a15808e9123036406a892e909b3eac0a98e5e84471c6c11141ff83fe1cba111c2210445180eb16860290030d0c1eb4127824e00523fbc63b081d12ae25584ad26bd1b26029812100c91786023865104ee29ea2eec5dd0d9217823d0c047109905f60be813f827e244474c438f81063d5211ac38f04691b2e052835a8d1f089434746798f421f7a11fc5fd047e56b2335c6e30daa1d649de43ef868e25a21c7c38f188a1e94621438f8f5a1ea4638423598ea311c3d98c7283f70e3c7a1842d003607ec11a8679113907ee1c78f431e660a1400283db087600b43358f3303f60e3c7a180051e6a0f9c79b843d07d610d418b831505760fbc7a2800105523d0431d89ea87df1abc30a87cb0d4d07ee1c78f43000a1b2c0fd8f3107de0a2c4eb86791e660f541a5823b135d0fbe002843b005a0fba365c38f1e86001479a843b005e006c01685d71e621fdc10982150d960d0c33547f79e6a0e3c7a185cd1e82175c7988005087600b41a5824f0cd70f541f7c3a9075a051c78d438f9366001479a88a9052a0a5c79983db1e623ce42248c2b071d00160028f3883e3194413b866a800b3cd40028f3103e214247a141f183e23ccc00d83ef28a6389a1f7c0051e6207741f78f35008e11241f98871100200fc13a807106fa48da0f8cf35007e0fbc0028f31008e11241f982d710de20b413f81f087df3cd40028f31007e175c2e88f431e821ad435b8f4707823cca002c03f03f622643658f33000a)) (q (ReplayFast.packedGroup 6 0x2b625aacaaf0f522ab25a9c223160a027c57b8b2f8c8626823cfc223160a1a2c04f8023086a1e7c4cf899716aa26dc59787b513561aa4a928b5296ab027c3458b0504461e7c4cf8b55005e1a0c33d899501fa0dec4cc4b55932e267c011843515ee26d43db87ad135626e43e086a916a7023c4194b498e3e10f421683eb005210d43a793812aa50c86524832114992d1e3d987ad0d062ac25a2c3bb05812d0e04f8a4b14921e943d88a4d2a4a29023cfc223160a1a2c04f879f0d521914515881f10652cee011843513d2493c419c833055e0aa47ad48c1887600b40b281408f3f1a2c3cf8b3b2316230259dc79f04462cea5a0c68300f52cee6bb868316752cf60418f5a96772cec5108a1d06f6280a59dca2113851e7e345842d00361e7c14b807a96730f041e1909e8f3f207c9334223960a1a2c21e843b085a0fa4111834b0f3e0f5c9628327063a0ebc1d4881f0eb6178c8c592f524cd2cce31e80268f3f088c1a5868b07ae1a2c011843507560eb40478683059310b400d827f80f6499a111cb050d160fac017801b07ce088c13f86a90d0619ec4ca89af042624f44cc81ed21fe0f5c1918619059109fe111868b068610b400d8683132a563c13f4223960a0a0c345809f07d60f9c4db86a9166626d43d287b1137226ac1d7879b0f3e54943aa855712f2266c4d382f125f60c5c197834d0686186449589991362136ca6e890104460af44cb4b33960a1a2c3548631069e26c41eb92c50f8e0b244cb89b90d224532598c7b114812c8e3d987b5151d2c16141868b229202d48c0481f804634a2352c9fd13fe1e944fd42c99362008c21a83ab075e0eb44cb89b90882023c348881e85071a2c30d828316462c14341867b0d4a0fac017801b07ce2a9c54e89dd0c2208a434f89b5042627ec0f482c921fd1a96582867b0d0608b4141861b0d1610f421683eb005e006c014843507ce2cc431186a50e421d249c092a3042e2ccc59ac69d0c212cce216801b04fe2762352c67b0d06027c59a87ad16662ce44d886a508821b12352c34b005e006c2dd82170d492ce61f583e70c2a2cde18b925e966b0fac1f38aab045226e2599c3eb07ce291c114899e966319ec04f83eb07ce2a6430886150d3a0c5c1918aa507ae1eb45224b0587ce186c1f5828316462cc459986110d3a2c1404f4b3387ce2a9c3118a990fee296a598cb230506186c04f8b31154e2bbc55489b10f4a4b4c5554b3187d60f9c30883eb07ce08a434e89b5136e1e944dc4b238c360fac1f38b230c2a0c5c39e4b2f936e1ea44dc4b2d87820dfc87f8aa103d626da591c61b11ee0a0c5098b230d061c044ec87d106f6291a591c61b0506027c5548b2315561ea492d8a4696470a0c554861b0d162c8c3e38a46964723dc1bf8a129643155c2634b1f8e422c763a49304962f292430e8a4485070a0c30d83e7162e103c5814b1b86fe281a58cc2df25a6110258bc1a50506186c1f38b170c3e2c2258bc61b161b58a44d042838c361a2c04f842d0036008c21a867f0cf60a0c574807b161a26dc4da87a513721b1468d8b138d46493a586c61b07ce103c5714b0181ae3f32571c62114bd0a0e1418ae30c8219ec3458023086a499458086a316192c468a08b0f81523a7a586c61b013e0f9c582c41315f10a0e3458ae30c8219ec33f85fb013e10f4216801b086a2c1435382df046a09fe03d82831d3e09fc7464b05885a006c01184350d4601ec580d24f1a352be652f8a630f4a299a571c61b0d161b12515c20913d11a2e35b868b0cf62b8c345867b0cfe1adc356809f15d22be45158b01160a27143d989e0960b0fac1f48b0d146e292c1bd87ad142e2c145584b0d87d60fa41c483830f4a281450e8a4d160b1c449484b019602277257bcaf7136d2c06556838314912be633f83e707d6184400d8023086a0b8ca29924f157e2be457d4ae987d600bc00d94ed0e0617d2345c3e70d6e0fac356861115d21a2c1f38afd881e296a57cc27915f12ba600d9453157f3af48c083e704f22ba4532841313911a2e356843d085a2c0455f868b14ca2bf255fc6b716021a0c5828abe9613103c52c4b05805e006c1f3821308264a64581ca590c3a297a580c01b28a52afe58089d704f22afa580c3e70c3a187c2098a5f25aa268257fc0911d692bf61f38af915fa17f48b980971edd2bf68c280971ef52bbe5778aa895f30f9c7598ec115f238b257dc9dd13b218844ca4af99b4a194c15785fd0d1d2bde4cf87b313692bbe55387b3148d2ba604b8f7695c7027c1f3864105d6104c56cca3b14be1ecc5314acd813a38b255fc2731d1928c621d802d037a59f23deca0d0f5e2862281c4592b9a146a04fc09f0f7a28c42814abd8e1a0852532c023086a36aa518c0a901663a22281c09f0f7a3b8405290dc813f28c455e91e514ca10b400d807b04d2027c47e85032249027e5188abd0f7a43745328eb10422027c7c54abd94621ef486e801b28a602c47584aa38036514c1ed4a9b8e260c32548c373143929fe2938a7181d612c2532d1871463006c05a8eb128a602d475887bd085a006c03d88fd04d228c405990fd0a064272518c0b3218528ae515836906da2782515c9c506ee292a510ca0f138a0dbc5024a0f86d20d9c4df494f92660da449647bd8f7a461c4a787bd085a006c03c815d20a51ef65078eb1085a) (q (ReplayFast.packedGroup 6 0x249c2928961005a006c07a843b085a0fa41f38c3527ee0c644a984cb01ae258c26a8fe2903f027c21d842d00360fa401689750a721ecc4b8867527ee1c143e3c0f309691e5e013809f0efe28d44ba475b9cbe024479046c38e160fa425a46a5805e006c3848abc8d17018c4a0464b82c2058c1ec95810752573a2f5c42d003601e2114c22905be08a42eec5dd07b517a635186c28bbb008c21a82e30757493c1e742df885a006c03d828785d20f6a114c229004e0a1c1a7863105be0ba43e392c508821b0a16fc229050e190c01388a904b62722143c5dd1152009c04f85e9103e082c17183ab05be4b141a1958f050e27744e987ab0bd61a8c4f145e98bba22a41148027013e17a417586b1078e096c4ee89950bd6274c0e78063125917ae3d587b113c607f44f045e98bba22a468d45dd804e006c17485dd0efe4ca414f45e780f20a7a2eec2e9045a08a4013809f085a00bc00d83e90d8617741118721075e4b4c1eb880106320d3414f926f26520a6c10a85eb260a12dc3cb951d025e319c54945dd885a006c0e6820b00f2346a190c55f25390a1e1438da88453009c04f842d00361a6419082e900f6096c114834f25b61d8c4f04229864210b400d82e900f60b8c0118435249e009c12d92e90452277457d85dd13c6178e1f583e716691776013822906420ba4216801b00f6096c4ca809f08760fac01687a50f5627844e995a32a0e413431189a913ad121e1ed809f085a006c03c932915ea1dfc1114321804e1b1a114c3eb07ce08a458c82eb0d7d096e13d9188804f009c58242238446096c54a87a51525096e3d587b11561088e5568aaf0f4e2a3a105c023086a096a013c20b06421aa4013868b013e088c1a183d7258a0ebc40f88330d49088e3458027166e082c354822d044618ec24385dd058620cc4f545dd887a10ec1f48327075e0ea43ad85e2890f1a2c0138b370d521772111c223046e17a4354868b004e2cdc2f384870bbb551440f4487857e20cc4fb89e503d6442c0518f4a84171aa411680270bce088c11b868b013e10ec2168029086a1a0c33d820b127a079c6e2910b222642c41ed8b37221a163c011826d0552274c4dd81c7075605c2190c6a9004e179c345834f06421a0c962881f106609b44dd4321804e0d3c1118237003600bc116871f090e4c14a1d8707113a1aa4345843b005a0f5c96283ad0752207c0a3883313ee0c844f24487804e1a2c1a7843d08761f1c69783d68513035c24d8731127d0a0e16989c4841700bc00d947a804f009c2f3820b04da2712105c68b05120a6401385e70446082c16789e884170a0c0f28661004e121c1058a450bba230c46582230d161d0c52389130d1a1b14243820b044608dc1f393f70822192a3a1c3eb07ce1a7c9064487844608dc017801b090e19fc10a448785121a2c14c432183d64072144c297004e088c141868b013e10ec01686831496121c502957b117a0a2452483210f6229048229437028e0c341dd855f2211121e33f8a450d06292c14b843503d63f4c3548b3b06e60e2c15f8a1d12b257d409c801c8513009c3418a4b0cfe291437c829704460a0c345809f07ce55ec45e8a49064228743d882f10e86290446083bb0abe2d0c24394d10d1a1aa451f8a47051245dc25f91929183008c21a808928bd179e013822305061a2c04f91490bce2cb43549141168e07945a48a4b148a07ac502957b0eca2d0c8a28b531d3e23048174b53804610d45bd4b498d1610ec0168b49075a0ea45be4b498bce1a2c1419149168e088c354880107ae0c5c15e881f106627dc0f589e4968f1a2c2f3842d165a10f487f92f516212cb62f3868b004e088c5968683148a08dc017801b042627140f490fe965b179c11182370d1600bc00d8683042643fc49e81e799de079c0f48a108bcf19ec34582832292179c04f83eb07d22cb453186390cfe2be44e4929106ee287a596c68b050618ec8a4402785061a2c04f83bd16922d4c8a480270f6b18ec31c8ad8804f1a2c5a98b49087a10b48a0802725ea2c3a013cb530d16027c5a48027050645243548223046e10ec0168b2d0f6a2dd4abd8b79155a2a4c5a3952528462df60a3902e96f7025c0448f5a96f3027c3d9836d16aa2ddea118a3296eb027c50b87a906da2dce50c942314051ed63da8b5d2af6285a5aec7b50f6e2ab2591cb23155a1edc5494b5385ae088a5a4c2830d16027c5a483c122912d26345809f16ba2d2417a870d16a64c143a4874f16e60da451987ad14712dce5b9868313b92dce3d68b4713c52d4e1e08dd496931a2c04f8b49044608dc2f48b5d0d16027c21e842d07d600a421a8b390782375487f9381228a0fa48a1858b16a622d400d83e9005a0f9c07c80fb2a66072c54789df16e3134c53c4b53a28645142588b531fad2d7611182370d16027c21e842d07d6006c1f48029086a00b438f8701245a4fdc97b83130bd24e0425780f9078245148a18fd721fe2d4e24d82ff141117a6017801b0bd208523cfc79f13552d261e08dd28f3f1ebca6a89b884472d4c3cf8223245a4fdc189835313322d241b3899a8f3f2d4c3cf94d516b92dae5198b6786ce28525aec09f160a088c5ae89b50c8e297a5afc3190add2d763d689b916b7191c533422384462c144cf8b598c8e28ea29ac70b0a692d4e1118b05013e2d4c3228b578c8e) (ReplayFast.packedGroup 6 0x149407a8a41029210b4936875b18d6397a3adc023086a0714044875a91870bd43868b1f11771eb41b58a388d8f042c0a48229013e006c01683e70d8e03ec079870b2afa1e5c29288bb106623063908749117b08b498248bb947e290426b87ab1bd637b458e8a4c8f2f042c0a4801b005a03ec38ac70b07d212ba363c229004e11c450286698efe16c604f8229021608b40a4842d003616c452687ab1482149451e80d91f5619a47dd814f00f23922334c02d087605041f483e7038a031c26589a31fc516c63a48721029210ec216802d260a1c2c29987c102820dc490b8a1c88e3027c1f487ad08e21c2c25a4471804e1dfc0858149013e10ec216853308e20f0c1be836b1f76286450185a7253911c60a4843b005a08cc3e08141242e0dac50180d9144508ce53b80d9143108161be8a14834b0dac519419f8e1a4c2a085c229004e027c21d802f00361e5c0cf82330216069438a820508e214ac29688330e421d24116930525521a9410b824f117511c6017801b16ae1ed410a42058e2a0694119802707d61b1c2f78709040a28541bf8aac841309845bb4205804e027c0d282290d8e0fac2f787090d3208cc59186d50dde49d42e2810b03ca0f9c3d987ad0b6229d45588269040a178c7e2866915ee2bd4577820911ba0b5c31087bb10e645dc7bb84d308e122ee59c94df053d1b1e085801b0e2a00bc10a8217004e0b9c36348b987d6558238ac027013e06941148797033e08cc166830187ce104456c41a5834a042a161d5ef05130fac461410b821655ec0858233033e1e5c013809f085a006c14487b3059a280416142cd859a027a144c10b0466067c3cb8027013e0a24166c52b0e1a4ac44194289813e009c14486988217009c04f8301059a1a641448301021617141668797033e027c1198b230a4e1c541f583e90f661eb450b88c115610b3604f823306021e5c0cf852b0a5a042c01382cd0f6e285445c81eb03da207c4ee82e7054605ac59c48b9906610b41e18367211a28cca5b9216859b08b404f88330e421d2498286ef29aa28345358a8f13e622e44d581eb0c460b343dd84e109a624ec9928a7891730f9ca908a54906720cc54a87ad151d20ce3db87af155d207e4d587b713691dee4d587af13710c0618087010f2e067c2958233004e027c40f86e50ef5207e380871f260a18b43a787bd06ce28a43f6c7af14710c0618086fd894a298a085c233033e1e5c1148027013e1bf408587ed117a1a2a3f6caf70fda2a843d98a9c8fdb18f409a46fd87d614ac37e88bb15121edc54e46fd917a2a243d7862d1549042e119809f02162a843d98a9d0d172964252c3e70c86103a085c027013e22f434c810b05131d8c556410b813e009c11988bd046e1e5c3d98a1702160dec4f042338452009c04f83eb051208cc2fb81350e121ed2119c289033e141c3cb822907d60f9c5228301149614ac2968a41147a1bf43f6899f25ca4b545238a49162e13743458a0529ba240c11992cb05fe12923f6c229148a08a43cb819f0602292c2968a3d0dfa14ac52082890a0e1a2c50281eb0fda292426e8623103d1fb614482290602292c3cb819f0a5629043458a0503d6009c380877b0e9e2874510801b0542519c80e468b8452009c04f870d2af61dec52487490f562932144c229004e027c345828914951a2e345819f0a0e1e5c114852b0a5a290451e8229148a0794017801b0fda20cc5249299250d20ce37e8229004e027c3d584dd149a1d242f1877b148e1c3430e8a05103f08cca6e47ed8452291437e81e5004e027c30d87df14921eac26e8a4d04661d24a6e877b0e1a28123efc64314751a2e0cf87970452009c04f83eb0d1614ac384877b148217bc3a48a4d0f5618e4524468b8452292c180c027013e0a263b18698833f08a4013819f10661dfc525419f804e027c51a819e834f0fa41f38b20833f009c3bf87df0f2e08a404f843b005a2d745568a930f5a2ac40cf85b105120c0459c8291157a05cc0bb94231282069c0a3430196ba2a4c0e5868a85130794556833d16ba2a4c1f583e70402081497282e7142e2a8457786f70c3a16e42ef88c911721fb4481830116720f0406681cb228a12c41448a748b63009c34c827b13c1067e013842d0036067c161c81f13c1067e04f8aad0f5a2ac45ae8a93004610d408582e7033e0ee435182252a4a0224161419f813e042c1738aad0f5a2ac45ae8a93004610d4104819f0382493c4c882d11679067e1148af5000a26442af85b08217027c55687ad15622d745498229004e2af44a081cb15ea2bec104800513220eec085855f033d2bee16e85e895eb008c21a8089249e1a8ca924abd80c626da500c83114021a2e34589b6940310b4a9f82e7054649bc59c47df913a0694abd81a50fbe192453147df942e009c45e8aa1136e07ac3ef83550e7a26a63218a628fbf0fa43ef89758e0a12ba3efc941003600b453a87df160122f61f588bc834b009c1f581a511871c0c31c85ee91834a4450041a5805e006c9fb81a5042922f638185f6913b009c3bf481f80f632123cbc81f0f2d20ce0138a35013d00160d480830009207e1148959013e10ec016881f106625c43db87ad12ce25dc39087c10e9208b40a09305242e1c344ab836712a520ce1148959103e009c04f883312ce1ebc3168976906708a44ac881f0f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25452081cb038a14dc9fb81c6838b086c07e8209038a1f7c47b41c58436082407e80951482072c50281c5038d072e1aa8a3b0c861cf20e3ca05003600b449981c7147a03e428784df01ae3fe20e3c5b11475071610d80fd025629340af921715210256095821b01fa29341048385034e28f451f86fb012a072c49981c50b4e4fdc502833501ae129a0e2c1cb070a006c01689f5070a28f40e5893309aa027c9fb8a0501ae1d947fc409581fa086c1048385147a04ac52681a7147e009c21d842d0036008c21a802d12b214e428981c727ee494c0e28a0501f6186c044807901b23c547288095293e3f720e3c959147a006c016893301ea035426a8ff881fb0824095843b085a03f41c281cd0a720734016801b039e03d421680790876071c0a081a306be25dc4a9921706e6255a07ec209025603f418e83af0752091451c870706e6286207ec0fd04120d3c1eb40fd84120d3c095843b085a00bc00d802d0a4a0ba417588a901fa088c18081bf06ee508c0a38d4701f214c40ba437793c60e2450c430186ee508c4f1838d12ed088e17483c70386072421d802d0bd5082604f82090f62101c18085e3078e10ec01682e9044607342f5c14124f60dde1bb894d06f2270a1bbc38d06ee255a111c22313a6508c1bb8a288bc7071c0df896705d20e344e943018602027a203c09f0602027c10487b10876008c21a802d0bc6101c2f5822312ce06fc4c48089028e4ad44f980831e3e0b3c96989aa8bd710b400d81cd00f2151a203c12b087600b42f581c7039a050420389768bd7027ca1182228bc7027c10487b10bc618c42f5838b141917ae0e385ea8c630ea440045eb829200b421d81412541178e095837914720ebc400838b1405151e1059266874f020c5938e24841304ac10d8a49155e0ebc1d3834307ae086c524812b155e0ba417189dd041227ea1d3c21b149228541d3821b149204ac55783af25a60f5c4da834d0a1b018c49f4407875e48521d3c2e907122772199c9dd04c228ca122c43d08760c9c1d48406825704ac04f878507ce104457c412b84524b0453185250d1608a4960809f0f4e04ac52a8385149d04ae04f87a704520d3c38c83e907ce295492d861b0c62191452d89a1043e4fdc50382ef066607ac0958a5109964c9499f80ff126a261437f83a7108904ae0f58333043e027c3d38a550a1a20d40958245126a0b1c641450d91a6210c28689ea825720741c4812b1392068414342298436129451d421b813e086c3c287a90dfa240a10dc3bd013e08a45588547155a17ac550821b0c3618742f18aee843708a4558809f0a8e2c8c1de8aad067a17ac5508ad9034e2a0c37983e907ce086c351863f1456234c465883512021cc426d84d3081e250453a8647121e2bdc50b81eb1055086e1148ab1013e151c59183bd155a0cf42f58aa115b2069c54186f30e2e0fa4a9283b5132228dc1cd82f1020e086c42a890d0e62136c269894114ea243c1b38a168437027c1f583e7043618e430c8af715de191c11086c505c228aa31fc68d0d461a745158aef044223e22f5c09f077a151c2f58ad88c73087c10e8aef0e8628aa2f5c3e70fed151e114854714c618fcb14438580360fa401686750e0a351c1c283490f8d151e11489a904522ac42f58aa911ee298c3248a17154200bc00d89b7042a151a2f5c6310bc516c632192dc8a4b11c4320863915d111c633f8288870b0fa4293897484532de42528a67094a508c102c36d143d06961f583e714b64b944d0419f87764ae2085c713096d034e4488a0901a624da013c09f004e042c0a4819f070a069423885b10a4a1a641028ab10ec23f942588232840b027c2d88229021606943d482048453042c0a4819f0b6211c429281a50452009c04f8a4b140a1a643b08fe501a603644998675147916c644e819f0e0211c438f810b029210ec216801b005a30d403c8313260a1d3c4614471834a067c0858149003600b42384385834a067c0858149003600b41c2847181f619d40794385845211c41c28a4b033e042c0a48027013e149451a4471833e042c0a48027087610b43808749163e1de41898c34870b0e142384525887610b41f485390e0a12d21c2c385021511c608581a5040b0df450b41a5a7ee067e085819f0b6206942d882050bd6149423882f50e1a2c7a2f5c5b1013e1ecc2d8810b033e268a2d8c10b0292067c114899d04522924102822d163e1c3436345258eb61b1a102c02d0216052421d819f028a08a404f8205149229343d28a4b0bd619a429287971099149611482050cd22814524809f149a1e94525841f0216052400d802d0a4a03ec2d84669813e08a410285eb149229343d28a4b0eb623222f5c5eb0215081604f810b033e22ec08581a5033f042c0a48229004e027c00d802d1402107c33489030e9e067ca9380fb08e20812334c09f0452280420f810b0292009c00d802d149229343d28a4b0e9e067ca938a0501f619a220fc833083d2806114809f07d60fa49488a01157a2c8c5248b3114952af60858149004e10ec216870b0a661dfa500c10b02920c8490b49a386d628da190c43b005a0514190814092072d543d987ad156117ae0a485ea919300b408581490876009c0cf88c3828a21323adc027033e042c114809f0efe0bd43868b1f005a052421d81450036230c52687ab1482) (ReplayFast.packedGroup 6 0xf9c0da821b881e299a0dac0a107ce103c96b80950f8a1e8c0508237021610b400d9267034a28ec4f58a5f00f60b441cc9383160619920d9c10b004610d492782250256158c533412b814258a2074c0e9036606d452040e9926606e449d40a18142086c07480950f962d6a074c0a1043604ac323834b0c8a042c07480950f961f7493383a907aa02543d1843b085a006c1f4843507ce01e4937932902ba4e6c0e494db0ada1b5425b84c715ba152a074c21b012a1ad408580e88437191c531412b8c8e298c09586b50436191c085829b0402287c1b98a068257028404a812b25a62ac210dc10b16660b24074c023086a493c2ad93650d5e084401340a18c7a191430d810b085a006c011843504361e8c35a86af0492028403d817d13ae27744e286f3067a1cb4486886301d208947d082be81d3006c216807b004610d492789bb1a3654542eb86308143086c357810b004610d4050924f0ab64d92050c0a116b2042c168821b0d5e191c32040a18bbe2d64124821b0d5e1ad43d1863d0c8a191c30d8237021606945318a5f14b21c6c2f9833d0b721cb4480890d10c60e540dc81a9035e06cc52a898512ba24d43e48a7f0cd2190c0748a4f014229443a084891ac61fba334d1410bae45821cac33d0cca23341ca93c913d5199619e83c510c2241439686f10de62a82324d2bb0789190e1f483e726c5177e124821b0d6a191c08586430bbe28ea321c211221602d487f45df8bbe092410d86af0d6a1e8c32286470216297c32285f30c360cf4396890d10c6191c3188641857e27aa2efc24904361abc35a87a30c7a191430d83eb07ce4b940858aa9155a2a842dc833d0de61cb4484890d118e218c2ef82110c620afc4fe463185a2233488180a11e91092610d86af0f4618f4322861b07d60f9c972810b0492190410086310c8619243328aa9155a285c686836712020afc51b88cb13fa508c4218ab08ccb1be41bf8a13142a0cf439682bf120227941b688cb10862dca324c21b0f46042c5258a49148e2814686837312020afc50e88cb13d2508c4218a4c8c87042c01184351f42493a320c1e504361ad431e86450c8e186c1f583e725ca042c216801b00f6499c108869914b2086c3d1864113b227744f089c50b721bc419e91990bbd19063328a628217042c175821b0d76042c17582e707ce104c4e48a3b0706298a31fc3e70826272452c8c8518660a3210dc21b012a292a31cc09502562ac2318caa1148a0dfc5084627813a3dea056ca6112aa3e140568e388be70fac37786f90de217dc54e454b94a2293c2a589848bc70f9c20881c4874b49541e7410b8b62025435d810a86170f9c102c4111341042e58685b1012a1ae4185810b03ca04d42d88095085a006c1f38a6505d20b742098a59147627ac2f58f55010626141a48079027208121a4c3e7082604d452c834918c659d4973430b8216079409a81e987ce104c52c81e91391042e21685f311fa16c404a83eb0d72042c45c92752b1e299418583490ece0e9475c917d012e3dca1d2cc3325910d2634c8c331c76027476e430b887610b41a4853082170c2c1f383eb0b62025435986110be61e8c163802f0036084c16e810b074a2a6454e86f10bc50e962d880950be600bc00d821314ca085435c842d11fa10ec1f485eb157e189c3b3918d069214c44b28a26869316ac1e7430b87ce0fac2d880950d66184435c842d0be623f421d802f00361f643ed87c50512085410983490e0e299416e830b12ca0e942f58abf231a1d9c313cc331e010e9604a87a3151229145528a9913ee06e419c83a5119a1a4497945f38b6202541f38fd30bd61ae409a8b088bd7187c1f583e70d66184457e45e38c42276c4de45b187ce16962088a62863b055c18e45638772511a2afc7c915e9155e26e89ce8a4f115c442440388ae100a28bc46125e9144e1c18c5e82671e9c099450f88a65182269c225280d129e3eb95a2887f1c043e84407891e158a02fc47b00bd0f1e1d7964e812b1d7404a421984ee08621d5c44d2ce1074609481d087470114406439388a2145a1c2c4590c4d0dde226966e866b016448a431d88ae4f32180c4571d590bbe22b932084af10c421f42458b4a1e4a114c457072506060d0818084472b4c9d541e788924bfa0cfcad3272d03f6514819f13a5025607e8095004610d410481e6843b0f9c208420985c60b7c1d541e781fa02541ed41c785c60f6a0e2c0631269069e0f389af133207b44ca419f84c227ca085c21d043e27e207ec229013e086c04a8a490f6229042da821b013e29243d88a4101fa281419b82ef0256293429e85570abe28fc4c18a91020e086c5248717013e04ac52683eb07d21d5494883b51f8a1a3434e8a2b15de0e8c110880f0622234444f94e7299e29143878a3c81fb04ac10d8a4d013e0fac1f493f714921bc43d88a4101fa042c948899c8217086c04a93f714921bc404f87b1148203f421d842d0e2617ca07ec21b013e04ac52683e701fa28f456c81a7147e042c36a8711033e29144c18107081e086c52484d3013e04ac526861b0c8e2bdc19f87311246240429e88cb0c7e1e62085ca4915b2069c51f84d30e2e0bd439083eb07d24c14948873f143a0bc4b14861b0f6a191c3198a4515ee2bbc2dc833f0d36095a07ec3e901e2149c0854095843610ec216820901fa)) (q (ReplayFast.packedGroup 6 0xbc02e849f01a6070e95e820f067e253413c8e9281a7017400d8495005a073c07d8173138210b403c843b01a6070c39b405d8036125401681cf01f605cc4e0842d00f209fc04a8023086a01744b3820b0112060c0d1405d812a006c24a802d039e03ec0b989c1085a01e413f820b012a1f5404f8023086a493ca4e82e300ba163c4a241cf812a1f540118435039e08241ed41cf812a10b400d81bf039e01ec99492bc839f10d4011808904fe08dc00d8095005e073a105c237005e006c0e7d26705d2083c19f925082e7125404a843b003600b43eb81cf039a14ac253830f154605cc9c2864a839f125404a801b005a073c961830b01ea0c9400a41cf885a006c03c827f092a025401680fb039e082c19f83e084171f5c143820b05d2499a0e7c0950fae0d340e792de87c3006c24a802d01f610b403c83e100c6249a1f0c237005e006c10780d31c8a018c037892c867f08dc017801b041e0fac0d3c1a70e120cce33d85f6861f02543eb81cd0a56129c551817686174b0c3eb801b005a533492081cf01e90a6e19989fa84ff0a6c185830f045a025458f92d505d60d2c3d1842d0036008c21a92c5249e09fc19f8094861f025496a82eb0f4600bc00d87090e1a4b4c1878217067f1a0c243829e861f0bac3d1834b23160f5a0e3c023086a071c92742d3894a268214dc0950faa027a11cc2d30a9225e2102ca89151e283437982c883630b5c0dc90a682672a743108a98821706f404440a181063d9204ac0a10216081414d8133012a18e44db82cf0bd227f2099c20501420f9c099861b161a104c16b82cf147627ac3ed874315c6296a099c0a1026606c44d880a1161a18cc4d041b1814204cc4db829b040a042c00d81b10b4a499c3b389f1016202d404d93290bb642d20d8c4350046022408580a1040a0a6c09989b70362169458682110d5e0c3c11c899f0f9626e4169833f293a0e4605a84e2867f02d48bf42d38a7a150c12489a6847326dc3d1823905a50c3e0508b2e85a706e44db89b50c861bc419e89a70e5a135c48588bf0ece167211cc53d0492269c2a189b927c60db44cd41b18f460fa41f389ab0fb21f743e489b5133e26e437882d1067a1d041ce872d132e2404978958929ae14f434682bf233a133c4d38211016a1c6c1f391731bc617fc25f87ee8267081416b82cf036204cc11c8743148e1f74545423993e61f744f44133840a0b3c0d8823905a60b5c3d1829b004610d4187924f13d21f2c3ed85b113fe27ec37889bd12024bc409980b512fa0cfc29e8543049227ba19fc2cf0f460f9c3c4864f01364c8c7be430f8f46042c216801b0e86291c4ec87cb0fb62aac55386f1137a24049788133131a0c3cac28a2f0272179a187c53d0a86092453e423993fa1d0c55441b1840a0b5c2fa8a4b0f961f743ed8aad047202d40d842399526135c19b8a82836317d410282d714961f2c55887dd15260e443ed8aad067e16c416987a307c21ccc480890b25e222fc2cd81b1061e08e21c8c53d0a92150c4c88249150506c6ac285a103620e42187c45725e2232c38d85b90de65544489846f297a1d1429f84ef0f1a0c3c3f7461587ce104c51d45f58b621d9c102829b0216006c05880a7016a026c2ed8eb522fa3dc499590b48bb70dd41088f39265227c22d8c29b040a042c2d2c69908e308442a5429b840a028408583eb07ce198423887a30d6a1aac58684130c220b5c1698a5b14c628ec4e487cb0fba1f6c33f8a6714aa297c6088a590de227542dc890112124bc446381330bb626140f281eb0bea281a102c3e7040a02542d24205814208142d8810b07d60f9c35a86ab0826184452d829b22be453c2fe9162853707141f383eb0c22296c0118435016602a404e861501120a6c120861f22024994750429b885a006c855829b1d55187e1f383eb0c22296c30f8ae30bfa296438185571d5d18567b38f5d0bfa3daa2d8c9b7161a1ad404a4205840a11c604a85b0840b02841f382050c62186c085842d07d6006c1f385df0826298c32082110b9a499c52c807b08e222e42f78ae3140e1b5452d83730c2a287c19183608c63042c31886af043a1904108863d22c60afc27089ea8c8310b400d8023086a4504a2f81c5015202cc0448e9f0536427a31ec42d0036042c9338079013a02cc0fd815d1e3d18c68a4915f042202747b345f5875a006c016834306120c1c1ea939b0e26049c07a45f38166429a2efd14b22c2084404e8f688ac72a3c3dd89f2800b27ec5248005131d155e1f585f524ca17ba2a5c0b501363e1a271c0b12169138615782a91ebd136604c8f5e825702747ae40a182560284531448986320ca412e4399948227cc0028988872b277c1ca84e109be2a3a1cac93b0aae24fa0d9c395127206cc49b4395872a06cc26c8a6a872b29e426f8a68836b0e540da8a7909c62a021cac93b127e135c49c433788760fa421a83e7098e132c08b856c85930cdc4238a9684930fa41f38117099d06d626d84d9151d06ce26a84d11275028605083e7081e06cc124810b014228ec3c281b5068a2c6a14dc1bd00f1092608580a103661e141a581b484372c0c52d41b587d60f9c972843d004610d412c825d044a493c353926724ca1b020d9c09501420f9c0d987cb043506ce04a80a1036606d43e49629147606e452a41b587ce086a0d9c1b30142) (q (ReplayFast.packedGroup 6 0x39d43b5828f215908261378d310ed60a1433341a38e4e068a102c095004e005407480eb0e4e03d4a6587a3040a06e451e8a0503561bd44c1950d143a05dc06682c903ca0a645104205812a005407494cb148228340d481cf9312543406ac367145102ae0138015012a1bbc38587090e021c3406a80e9039a03d405587a30ee205dc06681cf03722a24506820503ca07b415189d2839f291450282c903ca07b415189c4839b005452481b9151d02ae04f80d5012a1c2c380801501d203d40e6859322ce02ac77141cd802a0f0c52040d5812a1c0438580d5039a073c0fdc39501eb277c99280f4839f025438080d5039a005404f841f039e2904a6a89f305a242920e7c09f012a1c343848015004610d43db8a45140a535492789e903f6020c4c18b450d1a1a74523861d04425374b1694e6839b005404f841f012a292454794d513f60b4485380d98b16429206ac0950e1a1c043858027003600b40bb80f901b203544ef932501ea043654784d1150103d626e8b7081b302543b8870d0e120054017801b140a03d410b89bf05aa3edc73a40d5a16e02540bb87710e1a1c043848015005e006c06c8a49153a035407a821713ba0b5484540f58ee20a7a06cc0cd012a1dc43d187090dde005416481e5054603544eb837b148903562eb90e2804f005404a801b005a009c07481d901aa1e8c06c86ef0e161c24380870d28161dc41ca84b3124e25844b5897112a6035c7dd8fc70bae0b2206cc10d002a009c07481d91b5a025458f80d5087600b406c8977039a1dac24580f4839b10ec21a8725264e36dc2a1896281b3035400a802701d207646d6809501ca0fac1f480d8821b035400a802701d207646d6809507d60fa44b38db501b3043437640d5802a009c07481d91b5a025421d83eb07d200b404f812701aa0364376874f01eb05141ad40d992ce00540ec801b005a502c25940d5813e005401381d901d2025400d802d01aa028407a81cd0e021c3406c841e839b1ebc6d6809503462c7c1af897714ee08cc0e640d5802a009c0ec80e9012a1c544998959003600b407a8a3d0a2203547e041cd8a223f0206cc01b005a03ec3db94d514e625c450a89fb0a2203641688fdc838f1bcc30e872c831f005404a809f031e4bdc04a41a3802a02540c7c8c1083d049e38f8721083d009e013802d012a10eca834027802a009c9bc895912ce06e45834027812a00540ea94090876006c21a802d004e068c69f93250e2a03ec3868b1f0ace4df40938a29144a150c51c4127802a049c1b58a40824f00541b580fd947e150c52640b7847226e2030c0950efa1e043558208804f025400a81d52cca25644b38061004e0b5c16882d5129225444a68351044a1a0c1169297065a1b4c3c04061876e063c1dd8951049225dc16889630a8640e2013c26b012a006c011802d264a1c544b1896109a236e475280fb01221c347b08b1f293a45a44bb4015802a009c01184350ab603f40e7401581fa10b400d802700f2025400a87d70a8e0f6a00ac0fd085a006c0138079012a00541ea83db024e0c4c3b5872b045e2c1c1ba80b6802b03f400a8095038e29ac0e68a7700c20f441a7809f0f5629ca0e6c027038e270400a896101fa025401187c329920f5c9ba949d030e073461141c7838e025407e8027039a0182104c76b06560af20e7c42d00362e020e6c01b005a4e2a0e3c6c30129049e18d832707a9043621d802d0e9e1db40a2937881fb02543ea8095045a04343858b1f05d20b8ca8880fd13c627fc1308a3881fb03f404a809f0f560a7404a82e905c6544414d40fd812a0ba41719511024e03f20b9c09507d214d2093c09507d214d4086c09505d20b8ca8880151446272c13089ec81431c5404a4027812a006c1f4802d004e043411680a10a56129c1878aa304125334a9a88b501f1028608680a1004e025400a8a6b0a5a1dfc55185dc821b028404a801507d21f5c0868a6a8143009c04a80a10faa0f6a050c1cd012a009c0b9822d039e08240508127038e0f62104c43d087610b41f58029086a0c9c1d483ad2702573a0e7c0a1012a005410481cf07920ebc3bf852d14ed08260508127038f0d2c0e341cf8142009c04a801507d20f643e1810d14ed028604a83e9021a025400a81cd0142027a0e6c7d50129049e0138095002a03ac09387d514ee15cc21d8435005a29b4a9a856d130e0ea40d58549028e4042093c7c32a7103ae0758126838f008c0b98027012a070c3e183c7074a0f6a0e1c94300c626e20b9c027012a1f5416f41278e160172086c70b0a5a12ba013c0950faa027c0e481cd002a009c385870114d624dc53987ab14ee4b4c069c0631349009e04a87d5013e08b40e68015163e009c02e8a6b14ee02863d5829d14e501761f4852d096d009e1168095163e1f5421a8023037e02240e481cd002a006c1f4802d02d24af43bf867b2c3e10ec21a856d005e006c078893d0b7629ac4c38a771396084c4f6854905d60b2c050401584fe009c04a80152996178a00ac095004e4b0c24a842d003610d4016807901ea0054093810d079d009e0b9827f092a0254216801b005a073c03c89c101f6017406984b30faa009c24f8237005e006c0e140d380ba006c24a802d039e03ec2168079012a1f540e3843280bb02543ea8027092a05cc0e789c1085a006c03c827f046e) (ReplayFast.packedGroup 6 0x140ae927e80c3025438086ef085a006c013807901d606e419e81fb0e5e240448692f110c62334030817d078a0b5c05686db0da603b61b38999143227944c5868712fd02b64f3899b09a6287a030c33d03720254216801b004e01e407581fb0e5e243443188cd07d60f9ca8693ef040a25f4972920f05ae265a013c027012a0fac1f3806101da1c2438080f1013e1acc35d87bf015903c611b8015012a1e8c20f94d5257a0bb2076c061045a009c04a8b1f01da03c400a809f0e6a107a076c22d012a2c7c1f583e70d661ae435d87cd0bde02b630880ad0bd604ca056c3e707d61acc35d861101da02b410f8afc81db08dc017801b14ca084c0f48fd2815b1aec35c87a3058e00541f380ad03421854209834914ce07949314061845a009c00a809500c22c7c09f899f0ef603b209fc22d012a2c7c00a83eb004610d41f382e125aa4b94927841f013e1ae435d85ef08820f9c209821b14ce06944f592e9293e1a447814061804e005404a83eb005e006c1f387090e021c340308a45133e281417392e5138a085c52381ed162e3f4c35d80f18d6e1dfa030c0950e02009c030881f01db027c35d8b0c80c3018404a870d0e02009c17380ed0362027a076c02f004e0b9c17084350046493c04a87090e1a006c10b86b90d7618fa072c37b1385018600a80951482018407280e9035e259ca8694cb1452283400a83671481039600a8a41004e02540728a0d01b21bbc38587090e022a2454781fb01e226ac0f580ec81e30b9c1bd89d281db2a3c163862306f6158c16e89d281b30054520822d012a0fac1f48b1f152a0e7406c86ed01ab1d3c06a40e5845a009c00a80950e1a2c7c07286b90d6e027c47b841e81cb025438680151482009c3bf822d163e2a541ce82c707d60f9c3d186b30d761f342f78611151e2a241308a8a81b3290416383eb0e461c7c0938a8b151e027c19e86b90d760f142f78861151224140e34061802a009c04a8023086a022403080d927de0e6206cc0950e9e00545208989086a008c044802f003607540eb94cb141a0dec4e982e705ba4af43418109042a27cc35d838f15110186016843b028e01849bc95cf12cd01865148015148202540ea806103ad02ae19b8715144a134451140a19276018c4d54061a9960d9c506402781ca027c0558027012a0fac1f3822d0f9a1efc09f827f01424b9403080d901da05f40c781a1067a0f14430890501fe1c541ca80f081ff03ac07a80f1952e1cbc37a8a0881db005404a843b07d210d4a8681d70ada03ac12980f106f6285450c8a0912fe03b450540d9802a025421d83e9086a0364a8681d70ada03ac12982d501e1036616a80d880c3068400a80950e1a532c1a28d7700ba075caae82072a1a03340be81a701fe0b5416883270dba01844dd41a7834e28cc5168a2f04c30cf432481c6834f0da44a789dd13960cec32489ac82fb0e741cb8a3881ff068416a82d113ba272c49689bb0682089470180ff0659028613f813f01ca027c04a87cd01560684013802f0036028438694cb00ba0e540be82130cf60dd48a18eb7015e45ea0bec0950e1a027c3df87cd045a0fac1f4830904c20c6c197876b0dda05f439f89dd132a278c4e989d704662752050c27f012a0fac017801b041e069c05040f193ba278c4e5897b139a03b619e86de8143009c072827f014203c4017801b041e027c04a87cd004610d4135874f06c603b2135c02702ea02ac21d802d1462051c1ca81831e9e024474840f18156009c00d802d01e203e2130c3eb066503c60118435037a03b202ec0f100b908ce1ce8901121a4bc4431878d016f0f1416b80b6840b10d41f4843b0ada094c19e80f50e5e240448692f110c6082410288cd13fd081619e839d0a8608143c78a6f0d2227b2104c8cd13dd08162a186df0f1e2634348897c827f0254956801501ca027c04a83eb027e081433d85ef0c7628ea102c01501ca027c10286b50c290816072809f027e00544e280ab004e0254017801b09161e0450e86dd02fa084c10b8261299627a40eb8e03044a3ff415d413f802a271404a802f00361c243868771148a281410b813f1f6e07b41428e8a81cb005404a802f00361e8c072841f0e924a8c95e94d525b2085c0818a45138a28144f481ed059609e47454103820606c63db818f942a0dec4ee410393a60dec50640e5812a4b5404a87a301ca082495e810281cb0254380826b163e0392081c0150506267a072c0950e02005409387a301ca267c0c7810281cb1c041f583e904d61bb43a787a3050e4af4abd87bd06f6036650789c28157005404a80ab01ca1e8c1168b1f083e036497b80e881b302543d18015045a2c7c20f828725aa08143bd85250466082406c81b084670254544820904650a1e96a802f00364af4a764233a11607acabd8a0c84130b4416b879f132d081604a92d5002a072e0e581cd933e040e031893281cb027c0728095045a1f340e68209255a2772072c0ab012a068c04f82051b5a082407292ad13a5039601380ab0346027c1028dad012a2c7c11983eb07d2082413f810313861d3c07286ec8207278c1ce8177019a0cf404a843b06b21d1cae78a0f299603c449689cb06824f440818901139a4bc4124853d0f1909fe9568094847309245124233812a027c00a8209255a2712105c53d049203f2104c2091b42)))) (q (q (ReplayFast.packedGroup 6 0x86c2d68029002a0cf429e8a4f14a219c44c2405d812a0fac1f3869d2d0a07f201fca5f0f5a299a00ac3e70822005451d402982e60012013c0950fa6001600a8095004e00a404f87cd149200540138029013e0254002876d0ee6290421d83eb07d210d411687bf0dda1c949938a3f01fa02b2014c029002a009c04a87a3045a00fc20f8a490e922c7ca6a92a90e161c344f48a45147a07ec5028a3b00ba01844cf862303d62a32030c027002a1e8c04a822d007e107c58f870b07d61d249548a4514761c345028a4903f653544f4802907ce4b943238a47162e0884a6e89011196539c34686bc80bb291452483eb07ce0b1c167899f25ca191c52386bf162e16e4110868d0c06537201fc0950e02005401381a314921e8c04a92d5039500a60028015012a10f421683eb005210d43ba809f024e08b49c04027800a005404a843d087610b41f5801b07d200a421a80270f46049c1169381007e01e4299870b163e1bb420f874f27ee0e1c030829e807f0014013801b007e4ca40b283c306b500fe01483eb087a001400a8027024e10d42168095078208b49c087a3005e006c01f805d01420b3420f874925525642050c005012a00bc00d92d5051208541af81690e55017601f802907d610f40028015004e049c21a842d012a08b49c087a307d20a8c02e810314421c0431686ed0f7a1d3c072403f80520fac21e8005002a009c0938435085a025411693810f4600fc02e8061083e0284173818f1442508c3db8a2881430254a6a80152cfd018601483eb087a001400a8027024e10d42168095078608b49c083e90e0218b437687bd0e9e0d9c3f680d880bb55ec166403f80520fac21e8005002a009c0938435085a025411693810f4600bc00d803f0d4a2c7c161841e807f00a41f5843d000a00540138127086a10b404a822d27021e8c017801b046e0b9c96a813f059a1c2410b4027800a02541f583e9013e1dcc3b68027045a2c7c376803f0a5a017421d8435264e1c7c392850700c202ac1be8a0b142a0284056c4d71c2102ae4b8895312ee258c19e86f70a86135c0ff40a19432150c5054061941a0df44b3405d835e06e44b3403f800a270404f803f004e0254392871f0e4201740308a0d14d62a5453c8a8f06621b7c0e74061813e1c8438f8725007e009c0028507012a06e4030833d01fe242c48688bf10c616740508a85041229441ce84d3016d02860dc88cd0a8615144ff8a671326134ca8689b902fa0b5c1e24061887610d499387210e3e0c9c392802d155e2a045b585432a1a51fc8838db680bb1c7c39280f5021a277a01fc03f00ba1c9438f88fb007e00540748005085a36cca5b8d9080bb0254002876d0ee622f201fc027000a02543b9801b07d200b429687c6804f0254002876d0ee600541f583e905ea1bb4392831b0e3e557401380e9036a00fc29681d91b6500fe38f8725036a27040b48db2804f10ec21694cb25a1001604a842d0036009c03c807b000a0bd438694cb28522c7c0e18005012a006c216802700f601e4a6594290142025400d842d004e01ec03c80050e1a018401f80ab05ea2c7c245817d29960054074942900ba035405680d281ab24c449582d706720f1442f92f113165614494853d0a86092449c40ad812a006c216802700f601e4002870d00c200fc05587810e7e0bd458f94cb002a03a4a14833b04664f440318095000a10b400d802700f650a436689b4807f0254002842d0036009c03c94cb002a01eca1481cc800b00540028095007e293405587bf0efd00fe00d842d004e01ec04a86830f0a0054002803f143a281452080950efe1e8c056891d120a0cdc51f80eb119e2922056c74707421e144c5878d0416260a01fc0151482025400d842d004e01e401184350e9e54349f78089130627a40d58083007e05741b24005812a006c216802700f601e40028a0d0662018405586cd151e1bdc05688ef03f61cbc486886306ce28a4a8693ef131227cc0d488cc815b001404a80d51419018604a801b085a009c080807a800b025400d842d004e01ec0808095013e1efc0138095000a018436a873f0e9e05f406b80eb15aa2dac056890125e203b41b38a190f1a262c29e854312fe092450540ed94721e3429e85490a8608e44c040eb812a006c21680270d9a01ea06bc3370e2a06ca056c72f152e1ccc379861b0aae2842030c0050156025400d842d004e01ec03c88ef02121e04377870100c22b541ca81b9015a4fbc0be83c510c224143978b6a815b2b5400d802d01f203b44308849120a03ac39780ad14e6285454e893f05ce035c37f8fd70bae3f7a076c3c5119a0e744ff40eb95aa2414397850c815b265c4cc89b50fce2332030c0b5000a027c055842d0036009c03c809511de1e043808395005a03e48e280610d5e3fac8e391bf060245ea030c0270156025400d842d00f601e400288ef0f021c041ca82d702120fac1f38b0d08264b9452d8b03238500160558061000902ae04a801b085a2d040134061812a006c216802700f601e4366806116ce1d3c0be86e50dba06e419e80ff120224349788863119a0f1416b80ec80c3025400d842d004e01ec366874f02fa1cfc1f48a33140602ac51c8a9712024bc43c6853d0a86094c5124005812a006c216802700f2005401184350f021c040308a1506ce28cca8693ef0112) (ReplayFast.packedGroup 6 0x7ec14342898136440a143c09b20650a1604d8fd8850758bc9e98a1a84ff117418687130eee14e202ec18300b909be137823484d701ac061803084c751947c181731e450986228854e836706ccb2490a284a74f048af8241220509460be800511cd09361368f5e84930ad440c423984d2522a119c18f11310886256943e843f246471f421d8892112c75c41cb8cb2072a10dc6570b85085e77281e71ca5082e32995e4841338cca448eea840f11342258ef2840b3d8424c8f6283ff193408241fda652005c22f81fb89f24f0a0fcc15d279507ce284905083db4ca400992551e3a142479040d78ca209dc06b40f58bfa03d20f4c46111f905b62d3816c839f0574a0041cd8a123d4a0e5c4fd0209071e2848f58838b120442041c3ac7e13fc0ca888883730f2cafa416d88fe13cc993845f00ce049c32e816d09564d620dad37324a906ce1df83c31d6106c622f8067035f13cc240810483570a2c30241a98e361c741fd410d95a204320d2c2ff093606920d3c2ff0005069608f800281fb015407e4005800a25ba0d1c00510fd066e0028528822b001408a418f800a598a08cc005023105f6002923882e70014918415b800a15520a3c005156d04fe0029386826700143a54127800a531a086c00526b504260029232820b00142224103800a07e2018c0050061040604a88df080503fe2c890ee81fb0abc329868e81eb09b4154865311d903c641f80eb84e64e9a072c499226e025206cc16106b5035e226921c8157194413980aa819f1d9c14595ba81771d641b2409789da15dc28d4095889602ea03cc4ed0aee1ce2030c061160e0f3c0548973012e02540548e77160e194413d8a7b0d623a0a030c09700c201e2055d5e711b1027e4558813000501e604e80b51e6601e422f88fd015501e604e8f35013e01e2055c0d91e61027e01d809d016a3ccc328827b0d6229ec7a04079813a3cf47a280792d2e3cc203cc09d1e8a193c05a8f332796052413d80ab0b123cea030c0d7013e01e404b8061019e4acc28486b12179035e04f8079012e018406792550026035ca33835a81af027c03c809700c2033c32880d704d20a44846803b14f6038e3588fd281af01e404b809f00c2033c358841301ae198413d876718aa1acc3bf40d78d62119422690b921d21ba435990ef0b2a437a067c0cf2136142486040cf8ca237046de844d08ca23f4148804b0856117c86090ed007609ec0678a7b049e43e2067c03b0ca2014c1f2876704f6592c2e285d30b8e4dbc109924f03b60a94a3493ad107613c4277886b10ee1f8c36893e5020a44b204fc0970cc202d4108909e812f02a404b8b07079e3a143568972812f039404e80b500f2014c1f280971e663d0c7a0926528a63cc401980491e6a0904785844905e61744437886710e220b415b806503ba1f8406781f2812f025c06b809701ca01e407192550026514c875809f01d643dc84c824103ba596485f40eba4aa004ca298dbb00ae008490d82b50906119413188fd052210c485f86b3007643f42c78485111a222c434887307e654a42e285fb04261a9c1dd824681c7039405a807900a60f9485680df215617cc230844b213e090401c82f310de219c438882d056e01942e881dd0f4207cc3f08269019e01ec0248fb8812f0394075806121f2038c12081dd04e6025c86040eb81ca02d403c90af01be42ac1ae909e81cb02a4072853b160d039604e80e51e8603ac3548f4481d7027405a8f3308c20a5403e80eb01db05941ad40eb813a02d4799945300923c2c79a8f3d2aae1ad47a340e5816a039435886a92159039603c80e500c21adc87d40e5816a42b4072925d08c20d6c0b284f928ce005c3c19507294a064c074c66b06c1039605a90af08ca0f942f980e52152194c3f240e5890236741ad40e3a136499487d40dfa15a499484540d98a123cd206bc48301ab1fc41ad40d384e6236205bc6512d61028627994b0813f112c22690ea812b00d401d8e7680f3027c86480a1012a01e4847809d01523cdc73c925500264acca2990ca815b056412840ab8ece113433693392cad028604a90cd00c2027479b407980f242cc04f90c9012a4994865924510de239447e845f0806431a04fc095013a3cdc03086b12199025605a90a080f302a473c4061802201e404a865300c2432404f908f24ca42cc9cf90ca813f004403090c900f2077412090b3012f11242a74061802242cc03c8095002200ec0308291052a423cb0b90ca80c3018400886b7219657dcb0b85c5211e23f4127842b26de493a03cc095002201e204ac68d015225ca030c0110ca60a94859803b00f20184847926511fa432c22f8a7b218e43242ec86bb219d01e603c8273211d01e6932827b2195018685984492c2e4d2c86586b7219101760ad8a42807f451c1088f64807b36e401e9145093a3f7201ec49909363f5a001c0e30006037a017c45d0c0d00b600283b5156e4a72014c0050772598a013c00526f64cb43ce4023807a597200dc0971eb900561268fff1ff5001604a8005002a12943e792d5038a0b4a00ac015004e027c10e803f00520874013842d00360254002805d0a5601e4116802f004600b43e094d50abe2c7c190870d01f626144f583a70335017610e8a5f043a0054013809f0f5a299c02e821d004e02543a492d9045a2c7c00294d30f82)) (q (ReplayFast.packedGroup 6 0xe341c08cde8083010497542998b06163c77780a722d90a16356926708f6016c19e924e84c73ac405a906884c309849a78cc684c309841bf837319410986647836d192508f604593dc843b39c40ac907a836706cc76b81571c9906ce0ac81531fd904eeb028e628257113c10e40df81be30c42898c9506de328a089cb6f16560e0c5b040ff81fe044c64f837b19c5044e1c48383192503fe6178c6506fe310206fc3bd192230c2039d5a701fd017e06f807f00be01cc7be86ad15c901ce06f807f00be415406f807f00be0a14356914f22ae4d1a02fc6a901be0a1409586ad0caa43d402f903301363c8a02fc0df050a04ac32a90f5203e0a1403384612822195409590f50176037c356825304b2017c3558273179601cc1b5837106f22f345e4893d17a901ce585816b03660f6c5e6405f850a195409590f501be363411e828500ce1184a088655025643d405d80df0d5a094c12c805f082e04ea02fc2850256195487a80df0d5a094c12c841700b6019c02f860b2a6e2c540f1811300e600c211ec12b24ba0a1209dd5c508f6118403386550c162fcc9c08379182504ae35480df0d5a0a140959103051202c47a6909122ae407a095c12b01be1ab4129905f03ba09cc1309063047a4112095c13b01be1ab414284610256057403e82692a260a3c131845101360774915915e84c73e147af823d1f0104ae06f828511020a6c095413b850a019c230941101be1ab48ab805b04a611ec044813b00fa09a40ee8261016242d486b823d21a504ae06f828508c23dc47c08f1104c63ce206fc07f05320a1406f829f067e02d4095429f850a037c14c833f016a037c14f829900fe40c219fd4a705850a6635482850caa037c87a82990d5a02d480d4299850a037c356865521ea02d414c42f78eb20d8206fc2f70d5a037c19cc0b5013a3d2206fc28505ee1ab433080b50166037c8ab901a85ef01fc19c82f7016a02743568f5c85ef0a14356833900fe0bdc05a903086731ab419c833f013a02d478f434185fe3c3a19fd3e90d520cf634f8254867701240b08a5686730a140338461282213fc35684eb013a02d4a3882f728be3d947b18f0f0aee0c860ab829c85ef02d423094710166455c2f9909f1f72112c176c1dd05af09cc03140978896025a142c321050a3a3c16b80a722050b5e142925106420a1403f8c0f22290a16190807f050a3b1435680a7229d0a16354832105ae0a1475a42d785ae0c84142891685af0a141908c0f05ad0a1619082ed10ae398c1768321050a215c6078b2885db0c8417b82ec866f0bcc437882d0ba24c5217bc2f706420a1612980a705090bde05f833704820bda19bc321181e2bca199c0a915990cc60539152864302a4190432789761532190c32105be016c92a80b501662c1c57581831cb90c86054807f0d5a0c4e05a8ea0861f02a404e8e2e8617183c0444309815e44fa17dcedb1daa1ca477042f58b7e1032169c49f1221090e3598e3e8147055c9da401b80364d548a7401b803638bc0518ea0803702bc00d407f80fe090c93286ad0551090e169807f0d52090c35682a908c20bd414f90330162402a17ac2a905ea02c4129910322be456c8a0803903ba1144029826105e609a4438807b056e0124032811d1fb10986881915f22b609848a042f5a122435c86990a3047a42d2176ce8f1db63b5c75a82e784825a8a121c07f04850b4e03f82430d5a0a8e14d82bb1ebd090e1fc82c280ff01fc93282a305ce1ab4121829f1cc60b2e14f82ca8487090c173848300fe499435684a30116538c14393dd06320a8c16488a50597029c81942c9814e0b24165914084870a8c03f92651d6a1aa476d82e70d5a3a8c24184a30116538c14393dd0632090c4528e62848700ec1218ed71c9a4f9443882b705a50bae13c802285af2bfc7b842a381520b9c03f92650d5a0a8c14f82d6854701fc93282e70d5a0a1c93286ad0906198417d808b29c64f7418c82a3114a0b5e05a8e5c8547499435682e9043a119415186ab016a0b5c75342e9816a3a7a173c07f05c3499416fc6ad24cd0b5eaaa8eb0853b127c0228392850b4504751910305f2457a03fc6ad050a1aa41fc8259082601fc8ab8ae7053a094c822901f20c63eb42e882ff181a500c5f2429d816a455c80d9157053309cc0ee902f089248ac81d407f8d520fe42098259053201fc1298bcf04f209b4751407f816a0a6405482591d1601fc1398bce850f0a7405a828685a71b2476a429d9a8a029c6ed4287815234da142c6a907ca1ab4933846124de0b7c12982851ee23e147a68f23049a014c01c85d1053a0b5c22142858d5a1aa4933846124de0fe416f8253082609641448287050a09cc1478157162a057416942dfa8be112404e80b51ece3d24120965a85af02e40fd42d588ba07ee0af81fa85a70b4c0519037089640ec7d4901b0b9240ba169d05f2066411422890631856407a168ca9f098e13d429c42cd8e5212f467942cb814e09e4a0f42c992363b5a099c1332545018e01c82ff00c50b0e0598060857702c479c42a9960e02c4395407982ae01e214ecf4d1ebe3c447c08f710476077417f829d27c90a8e05a82a280c7055c24f8062854702a4723429f88ba13e40be429daa3e21ba14dc09b0132428a031d3e5074621bc031951e851f27c48ad428788c249bc0b59329002e) (q (ReplayFast.packedGroup 6 0x1d4c0824203813a3cca100c47d00b61e1c2338583111607f42a88883054a17ec8dc950f081907f623e805b0b0611cc3c388931116154447988830bf64e4c2068427064d07de04d8f82838702747b241c1813a3d2a0d6c09d1c79066e12082f882fb13b40b9417b81ca38ca0b9c47703ba194c1578273275904ae1578e30817f189405f812b1d6905c617b927b00d60412002c6a90009056e0ae81fc815b115c056414788de08fa09ec4490dd1032e23780ca8217005c0854137a4960d8a020c455008104ce24081c2804f0c7c0134119889e081a016c84b0059044e2f2821a81ff08b485840f9808e07da065c3e510f5023e13b866e80ff11349df405f806e1b22013c32901950016355800480370c3c07f400580be4994330807f050a18240138005087e1ab408c867b0d06104c930813d18a6313c3118bce800b017c93280f90cc201fc1428609004e00140a386ad0232103c34189c6800b1ab407c847f011e198403f82850c12009c02f86550826006c034800506621a0c34081cb020a13ec089848910ba04cc09b86ed0b86183494d8c8b29ca493a09bc6830dae4b9408c8c4f18a61874628413386360cac12e4113882630449b782a9253640f2002c8f725321c0400c877d0d12001207cc05f24ca198403f82850c12009c34186ad0cc201fc1428609004e03e408981192532104c42e8c53187e53243d68c5681ff490c76240f980be499402f82df090601a4047866100fe0a1430480270d06006447b86ad0caa046409981130336104c6268c530f6e30fa047c66100fe0a14304867b004f1aac07c8027050a017c03f865524b6105404781730d5a03fc28b926107b6080cac9926681ff023c356802702b604da047c05f050a105407c925b004e01fc230867d02e21ab434282a90d5a063404780fe82e3118416f415b850a017c03f817081f31aac142841500be19540bd85170d5a03e4154412f80c2431207cc6ad035a217402f865502f6009c09b8069028e11fc09786850402056c10e80f882b700140b9937702fa0634034814708fe0a1403f86550e421a8c0ad856111320d4c1a88add04c246bc8d8858f234104be013818d0d5a217423f86552b324da40e0812f068a1a8c44c41c180be5394a4e41ad8d5a017c32a817b0a2e0aa4013813702f607043428173050a01fc0d688f72b26080e94d8c1120b106b609b802702f606b402f41c18d5a017c32a851708fe0a1403f801926de23dc927929b0d46304476691bb04de454a0dfc18d2b1906b6a10949c82f7017c0138137050a01fc356867d02e309446eb80b51bf104de170805e804f1aac013411984da09e4750410b89220462013c07f050a009c356810b003604dc05482ca827b469c0548ecc822746b476980af1d61042e932805e804f0a1420a802682073b2c2c18ec4804f0a6402f865502e2145c356828500fe009c08583af08021b84081826905ca2cdc64382b92375040e02f86550a2e0a1403f81030035042e013829900be19540b88517050a1ab403f801b01fe120c0bd82e510020f6c09e9421011206fc14f40ff8caa10e407f834b0686006207fc17b044a0f7411e8723182237ea047c3af0e42120c351808f11320d2c9b7402780be19540b885170d5a03fc93380690906040c15494e30d0a009a081c08b09061a8c92794e525c24dba07fc05f053219540b88517050a1ab403f80ff01f2006c14382a9026e120c9148303035903e602f82690caa145c142807f00360a1c1548483011604f4914829f0292042c10192730206007c09b8113092a03e40d6c0a9059104de1898ec482271894020830922e5040e154881b0206022409b81c1035a098a085d42102160d5a07fc07f050a1ab402f81710532195428b843901fe04bc9b7801b050e0aa404492290306044a15ccecd236646dca809176825f0d1411240ff8b5a04bc07f4299850a105447b805f0caa05c428b82850d5a01fc14c801b0906022c984942116250a6602f88f70caa05c428b82850d5a01fc14c834f24c20f5ca1083ad2406006a14cc05f11ee19540b88517050a1ab403f801b0552120c1b1821d027a5084044829f03060704131826106920a649a1421d86a6089209ec68502fa1d6409e836110ba5084901417180be49940b841ad835a0c8c7008cdc82e31ab402f85ed0bca19f433f821d0572017c14284130bda179403f865500360a1c154848302fa05ec045823d2ca21414280834b053e06fc0ba8171009a4db215cc6ad050a01fc32a801b050e05f428082b8843b19f435683670d421a8c9338069043a02321b3c67f0cfa01fc14286ad00be0d9c20985ed0bca195400d82870552120c0be94e30a0208f415c80df0227044c1818174864733ec67c87a519ed0ae6241929d0eb24ddc19182b9120d0cc61988ecc86cf017c93286ad0cfe19f402f85ed0e3e0a142f2807f003605f428080bb06cd046608c84ce86cf23dc36780de850b1aa414243658a622594ac3436391ee495c00c407380e60d8c1b2968b21a901ce03983ed21b90d962c3857921a50d8e2cc85910b06439a112c85d0912097490c82250d4d0d261a485790b1e45721a4d16d0b06456a19ec4630b0a583a142c05f24ca0a12099c6830d0204cc00c429f853e32ac646837919350a7e5b78b5106e62d2a0e9c1d32082076210ec3bb004d044e089821d046a) (ReplayFast.packedGroup 6 0x28204bc097063602bc184431b812e517a184c097161d042612a8417021254da17bc15f0b4e061c98d93012a2207520ffc39b0e9904fe329831e812f025c09f82f7000a0ccc0ff918f016602740308f791ae24ca20ffc30903fe117c059809d11fa01840ad81ec861349740ffc31b03fd0bde09f809705ee0ccc1a983090586529c8ab904e86a70c241618ac122ae1134821904b0baa411a184d19122ea0c24008433385ee04fc04b831b08fa1fc4059835b27d20b749dd431b816642e4184d15720910bde09f809703fe497404e831b02b63c820ffc09d1ee505be059809d1e7904fe054813f159a13040028ebf089a303ca448eb31d76175475b4119800a046460794891d920d4c777413f812e08b419980a903fd042622e847d00d213cc26181050cae16f48dc81950ab204fc084822102dd096e20b837083ff3ae42608ec104b63af41b98ebf08ba07fc75d8eb7082e0bdc20d83711d6602f418443719aea30b4a9b8319062e4fe20ffc069090213cc0ff837086e73af4226864f06e23aec17bceb70baa0bda1b8d4910b463acc3c2814684b71adc7608ebf1d6e096c1bb86bb1d850dbe088922086cf3bac2ea8efc855b048415643639a9e17546a440878306021a1a9c5d51dc50d3e194960686973b9c2be8ef8827f13cc2618559027e0d263bb8530868b47d42be91fc86633ba42be8efa8373564c0dc882684a300140044097812e0cc41a280af84a202ba1a2c097161d0cc604b945e86573abc1008ea8864f467423e805b2b8a01a415e831704621034986818e85bf11ac16f405d83064fc49d2805c8647564c15981be863f0abc9c9400b8c9e0abc13b81dd275a002c911417186c21d5c0b8410d89fe043204ad5fd107e224c04a8e6485f3194c1f2844b0a0e0be4187881126310be677c846d1dcd06fe0c69477003e065c24084ff104e52a4a1186e3037d021e32993b72d4e0a941ac8087011a007ca0642c98b120c3a080ced108ca040477542438ec2090a0e0cf2d000a3caa0d5cf43000a3d1204fc14d013e08a204bc1c105f2025c0d5865305920c748ab904f203a0a54a07945304e6004ca4e904b0aee20441f289d12ab6410a18ed2650d310b260d5915708d2100c4728893059106ae18e815d281e557c0ae81f9013a3d2c0d588dd11ca4924449809d0be20d644b493a11ee9025e0e082f9012e02cc1ad409788d2112c2838097063602cc03090bf00b64fa414a92650ca655e4152908d217607742bb84ed04e64eb44e886b90b65025e18d8097016601849f481dd04ee06ac1529614812f02cc84680612796016c3b38403029255e4471809721750c4e2179436838308b417c83130c4e0be41168313000a557c17c81c1045a0c4c04e86b125663dda0e0c22d05f20c4c18d831303820c7604e8f20863702cc04e8f34838307e40e043138636455c189831d20a20014827431da2ae414435892b320990c4e189831b8166430460780608627455c80e9157052223f4215843120a2522c15a9516861f56b4a4795b086131ae476142f981522b340598e7706123b04329830f0d6e0be475e430f86123b042348ebf02023ada184c44b000a303ca448ebf1d663aec32883e508ca1e2a17cc2f905ef0bdc75942f987ca014c2fe88110d1e594c75d42f7aa82397a174c76708a2175c1fb82e910de109caec42e988a253f41fb42e587520eb4aac42e189fe367a16fc4691ed50b6e987939285a70c34abd830706861b5433c42cb9dfe395c6c98eec8593025482342a79e260a9c9f242b9893223a2153c86f11ca100a14cc46b08ce38da147c421125d0a262268465296a48ea140c281118a46fa142c5cd05a5008e13e802285030a0424d849f22f50a067f584991fc109be1f184990851098e2bb84ed0539098621183e5102108fe9fd886683bf15dc070c4ed064100fe9e98df2801300242ef803f00120384004803f03be080e059820283bf136485140e184224504057c0b3213d00fe01f8009015e038411f81df267a45120efc0e1047e08440ef809d009644147b1423f847e517c128d157205d08fe276844d08ce0f8c108809d1ec247acb1741dfa6520b6a0a1c4ed28e903868a091590076114c0a1915b08be05ac92e93bb17563f641349103221e127417f81210cd200364369237102a0034070414389da050a07cc375161d02be00483751621002605a80f909c6002499e80f9047e0ba4057823e81f302d4108854b04220a8c004821124ce4eec134816b08be2eac92e845301363c447a682ff0bae08ec07c4009801237c42388009816a00220e1c47b2c65002612880090386138c8ab90448387544c004c211051e0844151803f09da0844004803b1efe050e24c85750ece24ba004c2510386012c01f845304220f8c23a84ed0ca209c4a3682a710a220149d6883f00122bc4042835902f2252c0ae81df0285097618e88ad27c9070e10881c31e9a08ec14081dd2335070e01f84ed08ea0a242eb845307c6070a128c23f015e0dd4174423f86ea029c75a4097a47a025a085d3a126ce025a07dd30d021603ea11ec4ed08ae15d4b2641f782962ad20e1c6512bd62142085d27d01e500ae015810a807f07dc11e803f038508f605a81f6807f020401f41f7a2ba45fc10881f6844b02d40548eae843b00749ee41ad815206b210dc0a901663a1a103c7510f32))))) (q (q (q (ReplayFast.packedGroup 6 0x43b4932909304e64d2c35b90e88197303c00a83e30196041c87986511021041e01d83e308d2193c072881121c1032e9f482a5002a439caff9093279603647e08d9321bd00a660780b3002a455c01481070196421a083c10708920f8c329881122ae05bc0bdd26520fd05be83f90250d6e077483e8273245504668ab8ae720fd041e607915720ee032e35b825a8053455c60780b3002a0f8c01480cb0ca2204484040cba2ae00a4327803b07c6204413d95950bb2420c35d907c8053455c607802920f102de7e88d93224d00a6ae2847d00b6156c9f491570052303c8fb8aeb03120a940b7804b27960a4412381bd04f6193c01d844907c657dc2e2801904260d7c0ed9469275a20ec41f883910d6224c47583f1090a4e3c24a83150a7e47a2014d195238209a4b0b9022802b0054607948900c100560cb853d0102019c08c806122ae0634ac9949d016e0acc20884b1003e004ca29927b019600548de954d194a2ef482d886710d60e7c439888f225a54a40d4810702fe208c410892120ee421c178875f0c0256141888ced065e1c8401440cbab260acc8ab927b016e12c40c6848102f606ac06588fd052210bc9b48fb5043a127c1e68cd9194a0da462441aba93a564c1599157032e00ec23480e52d2e408447e8291085e4da4123892526dd05ee8da95930566455ca4e801300420a9405b818d032e120401d844902de23f4148842f26d2087412383cd26de083c2e28f1707e6075c435948682df57fc8114119a922042e02d8260819f4fa4158847d00b657140338049019e042cad24115a2ae499483b410b80b601240b080c30d2609ac06bd28f03c5033e02d847d15d60c2c08b82f50229032e0f9902a816f5274009959305660634240926f02ce10bc0e89369043902be04a8097089202bc34680050166027405b8f9703561ac47cf80cb1e32127c0e081f91eaa04d40a140b7813a02cc22486b1019e3d042e6924510de239405b40cf8d62033c04e800501ae042c10f81188287105c2588ce88233112401d80051eaa0fcc43383e3039a119c0a1410b807611241f191c11eaa07341f9846709da47aa06bc6b1019e027400280d7023207e408582a68233001409a8f55023224643b3877f082e340206bc09d007611248ca91c104d23d541f9886f10d62394447816f1f1e035c7a7416f8b120eaa08cc10b0a123d3a085d37f0b12142a067c09d0076194413d8a7b0d623e52065d195238209a419b8f56815f025404b80af016602740658f4502323e8c79681f9019e3d62065c09d0166032c085816f1e1605ec79f416f81660274065810b041205bc10fc1f927963c9c0a4857709da0a74784416f82de3e7478c817b847e4f920b7c16f27ca21ac44793a12d2e3d4a0b7d6971e19042e024945302de3d0c79f87672d2e042ca408f3082df11a422483e324de46548e0842f04d205bca75835902f63e747ab84ed0ca6125a0bdc1cd2c2e198c7a740cb813a02cc224817b019649941048f0b05da3cc2104c461052a01f4932809d0892057478482ed1e39032e059809d02f611a401d80cb01ca3cea065c2091e32555c7d283d30b52032c795420988d200ec07282a682f70124a29817b1e865a5c79881ff81b24f2a0bdd19523824a9c134816f9e56585c78e4119a81e057479640cb82ba5262057c095012e05bc04e8f99015e3e5ca07815d1e4902beb4b8f5103f23c9204ac0a9012e025400280af056a120c0598c0f011a01840c181191cda120c15a808d031a060c065924510d6223c9d08e6881971ac424182b5011a060c73540af879e025404b809d258e02bc14c8e37000a38ec276844907c651d4433962f1c6502be002809d1c764b1c34682430412001471d803b0b121264b17892f10d610844478e2500fe087a04ac097045a025405780a9016605ec065821b1dea07fc77e831f1da20a0c77541ffa922564c15981bf1cdd032e05980a907c607fc35b80cb00c2016c32988111d020986abc835a81970f8c13080cb2a82194c17c88111d95032e224825b1cd2398473584ed0195098622494912b260acc0df8e611cd60b247324257906e0aaa0ffc4491cfe1adc77881ff1dde399caa081831d92104ca50830f0bfa032c30b854083ff5244ac98ec9054a17f4888417b9de63a147828e6d2a823b3c0c7817b1df5063eaa0832282f709847744101882e3b1ca488370815f025c05480ae812b025c132809504ae05ec059810100c2025c234864f03fe063a184c8e110d64f920ffc03b01ca09941f188111dca564c15981bf1cc9063e04b82651d924bf4778824f045a01846a5864f00d2079422484111dc61754777818d293a065cac9801f00260a94159818f26460f3430083091ca212c474b81e7181633640ff8bbc8613352c01d89250669095e04b826504ae02cc184821b063f5504737430984ca00ec1f184690c9e0c240728e7d29222044772430984ca0c2218dce652a8239f2184ce7f2a82399a12bc09702f70994057c03b0aca02740bd92c6812b025c1328095015e04060808ef4815f099401d84692d2e3a4c0728e90812b025c13280af01664fa415280952bfe3a6a04ad3e9054a09941f1864f012a57fc74988111d29025623493e9054a016ca4895791cfe025473940af812e4944b4b81ac8143117c03381270cb611ec0b592ef0b4e4c0412b81a30986) (ReplayFast.packedGroup 6 0x5534435888f10ca11242088111026212d41a883550dce18642fb86bb182212147e995bb068902be0458ac10585022e22f8069181e016c23e93e915d6156c3f882b1015e0a54a53807d0116067408b920b2a6e18bc35b85bd0a460412045d3e903621adc04540af8166303c23e87f1015e03b402d855b15d6032c30d93e9054a11f43f88c0f24ba117c47e80e30202421c050c03b08920284435888f128e033a080d2070a1244f2071c44901f6038c8129697018103ee8449697205903b6560835a815f11f43f8805b0ab62bac60780af0d76032e12d8417033a045ca9b40afa7d206c435d808b8b7a0952014c01b002a025c1168029016602a40458005015e112406583671da1032e002808b015e018435b86b90196112416582170b06040c18781011b26392a065c0050892219435b86b9007623c40b780cb07e212540768573090a222c43980fb020656b473041039d9a175477340fb92b63be2076c16929ee4e649ef40cb90ce21ac439888f090a0d2cad681031da502be054808b0d6e001422486b901963a047438e890402251a045c0b309e61174002808b00c24c5c2d185a72b26065c9768531056612a4160408bab8a524435b81088053006c00a8097045a02bc0598029011603b40548ecf1caa3bec01d84491dd20cc407d40ed80520184076810704ca05ec12481191cc9041e132803b1df23b2c6a792fd1dfa19442f08a7b04723a52076c10704ca1124ab680ec820f099408340fb893a30f2045c02900c2022c05488f11cd9022e014806102d21124132810b01f604540bd92550116538c00f805702de4d420bdc44902f63b442ea8eea82f7046476392fd1dcd046623384490afa175408c416f86c634f208acef91d96353c97e8efd24aa022ca71801f00ae4d4207dc26511e20a3407d8114823304f47664115889200ec1f9886710e621bc3f48e951df23b2c772824108ca44b431584d70511042e13288f1089203b4083c6b11dfa3b9413d83770d763bfa07dc44901db39942ea8e60818303b48ff4029818200a406580a91d09030601480c081db40048f881e72401030622480a91df6303c35d93e91dd23c1478382a503fa3442014c44907c6099401480c101963a047418467248a04f460793e910de219c10d82a511e651d429f938e8197303c12d40c184ca030406595411d02390c6c9831a81974fa41528c0f018209940768e6e8183099423e805b00d211240268c0f15d6156c0658e81018200c41ad8e8703b650e418d835904f6344444a957481970134127847d00b635d40b48129079a0c0c07d83570c6e54da014c26508fa032c0148c0f2b3e39bc12d93e9054a03b635d84490596085c071c1fd128d032e132847d089200a4607959f1aea05a40948c69079a07642b98485111a21a491d8e5a815f02cc00d8015045a02bc065810b00c1032e0cb848109e6522498b818d2922168c2d393692b26527426594a10566004c01086d90dc61b9c9ee82470f36550c1a382150d7617ba057c01b090200542798097045a02a40cb802929124c5c0c694910b46169c9b4959f2b26132ca50841105661b6437186e7065a17dc3cd84b92a861aec2fc8c871cd500a601d80611d0a303c0148e87041a57da014c2650609006e00a801b005202cca53829508be03b403e4029813a006c00a80970166117c0658269052202bc937815b1e3a117c937815b1e56585c0f680288197117c47e93bb015f3d0c2848f3081430fc491d8fd5093a44a204ac45f02d64c0497785a709e6019c23f9327034602841224029838e3e8a00dc0a90052005404b809d079e38dc00d8e3b0d6e38e471980051c7a00ec224857d1a22364c44688931c4621a4458816905e638a414986b92b8238fc3ae87290f0e1ee200dce371c66349c22485d51b26344400d8e23111a21a491d8e2504464942014c0a90052005404e83cf1c76117417b8e24805300a404b8265013a025471c8651016d025635881ac805300a404b4089893a04841d1402984ca027401d827b2b2a38e471983770d7638fa00ac097045a025405780b3002a00a403091570112032c0838115023215dc27680e3000a0c847d940e3a10e038c7da4119a2ae4204002907e822b455c2248ae7232a4704134908720521ac40ee922b2109041e059806122ae11241f18653020e204408a817b204904560ee82d71f61041e8ab8ae702324fec433962f20dd038ea07814904c5032e059806107c61944408865122ae032c01d908101161ac413d850914f63f4c70c8106819f1424071913281970f8c32796971022032c20183091f61032e8e09024811302cc014806122ae005404480cb019e001483b410785225212067d15720f1032e05980150052018404491570892045483b905720461cec35b9074811302243289157007641e4358827b14f641d205bc27b273d0226330915700761a340659073016e012c47e82910856365482b92fd04f641d4afb824f0b8a4dbc61c8019249e0224988835f06861aecace877f046a41ea05bd697016d032e2249195238209a4b0b912b222e175489340298166005460793e9054a00a40658107019e43ec8798461052a514c2bb84ed00fa01240a4829d1f91033e00a80cb181e4fa415281070076112432980cf02de4fec4338fbe82df43c47e1926527ca095c84a40cf83fe033a083c44921d6)) (q (ReplayFast.packedGroup 6 0xfc16389f124ce0a8c00a82c70d1a4ca420b804b04b2094c15f84e117b100fe000803f002a456c76b90d30166503c0ae905e816700548be91cd0502473c2e68143026a07e482f403f802a00fc22f80eb21463ef479c90d711fa424405990d901ca0402059c01508be23f484885cf016503ae00a9329009603aca5381091fb23d7c8af80e5220503ae00a93bb04d203ac7c38f852cce3dc2075c015277609a4994804b0066056c06080eb1fc256547f940c1802a03048c040eb802a4eec1349329009600cc02a959501ca448202ac015208900fe00a868d1c9a3a8c73d8e311daa3b6c01f8121006e015476c82af01ea398c27c8da31dc20bec3c380eb04823a3c1498137082e31fcace8d0881d7014403280eb0fe9015600a845d05ee398a01fc0151cf63a8c346803f0b561af201fc0151db63b547268037024238c40288edd08ee39ec01f8ed900aa03d473184f9018e447c0bc808501fa127475a40fd8c9e202440388f30fe6221c9c7869500ca1884273854309d103d600a815f1cc5015600a812a807f005476d8037024238c40288edd0c9e39ec346847901da49149cf887110d209a415b803f00ca0a9411b8184807f11dc40288eb010a4e3c0bc87852c150006000803f13e20b1c1254001802a01548698055007e005476b91cd23462b9c8ca917d239e09a40004055807e005492e868d1d463b6c76285fd00aa3ad4207835d1d1e0a4c02686b901a20bec09b8d0480ab005492e8ec51db638c402a933510ea21a476e9245002a497475a403f807e03f423780f515bd03f600a9356807f005401f80fd234603f40839265002a46fc8e68fed055a446a07ec01501fa042c8a794a7025d042e00a8ec501fb005407e810b22be042c93280151fb2456415691028217005493294a721ae00547de90d1055a424207ec0151db600542fe80fd1c61042600a914102030054a5390b4807f005401f91a3002a00fc8e68101007e1a342fe80150962473c20782810b9a33a4ab18cea807f040400a803f021204bc8d38fe923524eec022916a82130054084915f25fa4582084c01508be23f408480c181824772084c01510b6005499493bb02b600cc134959520c900fe00a8e311c9a3b546138edb1d8a00fc8874107802a3b5a081c01522f9040607c80151ee246047e5918281f700548c340f9802a45ca076c0151d6903ae479813e81cb174405940d388be13e406940e38516127c0ab82e881c3126c9b840d584f631b2069c1650a6d032e192958a818314247e940bb808e565204fc49b05fe047c04f40b5905e07c2059c0eb27fa034a057c70d091502a602481670d2502762de8104812f059427c859f28cd005605a80148117117c0b28d5509f20a5498981412a0e52941d9836102e21b543708405087101fe23e87f080f313fc2408195104e065ca11808d15d615c415993a906c1018624c804184f20102014c45f24ba519c00b81fa8037118403384810396065441394430119005604b8015003602cc03c807f0052080c030821108fa016c57593e9000a156c8ce87f1033900a603c8015001201fc00d9329002e497404e801505aa3c7c00a807f00f20014014801b2652005c04b93bb24ba0b54009845f02d62eac01d844901161b1434180a90ae61214446886907e2125429c80db09ea02ec99d855b249e049415e8613062e1044183829e81534ca4009816b08be14dc21b933b0ab6493c0c482bd062e49c40e9408b800a1dd42d58da3086e02ec2ad924f05a60af4118829f0d6a0954209407f80f202740548015012e112471583751d52001403f8eb1128e222c19588731d42286c752407f802a02a404b8375003611740598e750eea16acab78e5c80f302cc00d801500f201fc101848101a901fe00d8079013a00545609329002e2d3c78f4079813a02cc054801b002a025c73a8e2b06ea12040c685a32b26001400e9340807b103431984088037005404b801b007a02cc10185f300c20844575846106b60654a38833d215203847dc403d807a006c00a809d1ec6455c81b403d8036005404b803b007a0274004846124de01e48ab8f6503be3c3a03ccfa900f240e201ec015012e00f42ef8211013a00ec1028f61011601fc75889191e3d01feaa6886b111e162401d807f0ec20a3a045c21105be039201ec015003611849379265000a025c258803d2a9a21ac447808b22ae524481f84110ebe3ac42d482b92069022e00a809d012e112419c83411e1e3d840ab808880370054154801500363ac404b80a91d4e3a94b17886b111e02743af8e2b1d5e0014108401b802a006c00280a9044a3a9c0458ea91d4a025c050c23f2c5d022e0548015050e499c1168481031a16a40cb94912a860f2c98e81d51d4e025c752841114e20ae2014c46908ce45c200dc0f9002b025c1168015003600a4045833f045a025c00a801b0052022c06582c3015e022c92e932922ae004c92a80a10182112482d85d520dd028604580af2652004c92a886501c64ca40099255277609a48ab816b24ba117c47e93030ae603b409e80a1020103b62248485111a4be4b3580fa81c74ca40098dab2775032e1168097002a006c014808b01960b0a067c45f2a11032e1168097002a006c01480af0116497422f88fd265205ac9dd85ab07a6004cb1e966504d249546d58437273214dc24a870b0eba) (q (ReplayFast.packedGroup 6 0x616b17886d102a126401b82010172073a03bc0810342020c03681f10432193c3b38077254e059c0ef93cb232a06fc0fe407781020684041806d03e21d9c10c845108ee0f8c327962f10ce213c275886d102a12640c2818702ba050400b80b9006e090c0fc8077027e06fe1348a86806f055c01b418581020684041806d03e20864228847707c6193cb178867109e13ac43882b70076014434681df066a0814044850b037e048417e858b009623f4148806503ce10ac11b86bb0f2a083c0c2822b0589086604d82df01060c5c34c819d001e4a9c02a400f8072193c15582a700a202040d0806d03e211dc144849b02ae048417f800f0006109410c431783f20152186c5cf007209044b640838102024404142e9acea1da20dfc49901ba07f20d2c3091fa6038c181400b88ee002a098d625037d00de01b949681ff055c0d240e188ae038206ec28b05d100ae929830c804f0c5c0134025804a00aa031c45100c5032e22b95e081671a0407f40838136020c05981250696141c23b80ed017e0f8c24c80512c5e21bc433886d11e6200c91e82af0ca60214427817909d60c3c953824b0d6e0c8c065857326e1032e23c856d0f0a1a5a059c34b0a0e1a34076841709320abc18792a7049612c4065962681070d2c3468411016603b424c8507049612c4b13830f030e2ef404180cb98f6570c0658130801f115c3b381570a3a229c455884f1026003c06e4363906e58ba0b9c4bd10f2228c272403f88b23f6a000c34b250a00fc00080ed017e0f8c0b984ed06bf0c3c95382b086bb48fc0d3403f8122000409e803f0695069e28f841b0a3100fe1258121093600fc0d981a6861b23dc96e80f68003141c04880008047116c01141f782ca0c340fb4357813207c2186c45f061a1c3438995dc86ab2b3c563836d15890d4e27b82a286a30684151434b83e20cfe0d083ce83e3000419f820d12be07c457391c105920d160b78509020507c6161824f05aa07c4164940f02ba07b216ac1f903d907c60b7810308a60b542eb886f11ca07c219fc1070003000418882a3001b0a3c01d820908be497447e8245025a05ec090849d05fe0cfc17982d508a60a2c2eb800c867f4974122845f11fa05ec17f8295067e2b0c1a0ca9b15950cfe139817a867b026c169403388be49bc0ad831a800300cc000405f80be286a019d25d006507ee9d3817e806700cc22f9329002e07ec10140338066026ca53845f2652005c0fd81de80674ca4019845f02d62eac0ad820100aa22cc0fe42d588a6443a02fc87d056e017a140d56f296e1ddc25a848d05a9005600a82808277005409d41b3802a06ca151c0150545093600a824c84a70054129429b802a0a6a19cc0152b550aee00a82ba866f00542704335802a2eba199c0152c890cc600a95d0865f00548f1432d802a477a195c0151dbd0c8e00a8edc863f005476a431b802a417218ac01521b50c4600a8e7a861f0054731430b802a3b82184c0151fe10c1600a8e0c860700548ee42fb802a448217cc01523510bde00a91d685eb00548f242f3802a4362178c0151fe50bb600a91c485bf00548a042d7802a458a169c01522b10b2e00a915a859300548e742c3802a46fa160c01523990ae600a91d2856700548e542b1802a3b62156c01521a90aae00a8de2854f00546f3429d802a45fa14cc01523010a3e00a90b4851b00547b84289802a3f82131c01522f5098600a8de484b700546f44257802a3fba12ac0151fe9093e00a8fec849700547264249802a3fda122c0151f79090e00a8fd8847f00547f54239802a4612118c015238d089600a91d8844700548e8421f802a479a10ec01522b9086e00a90a2842f00548314215802a4372106c01521a5082600a90d0840b00547d64203802a3c8a100c01520c907fe00a906683fb005480f41f3802a41820f6c01520bd079e00a906883c7005482a41df802a40ca0edc01522bd076600a91c283af00548ea41d3802a435a0e8c01523c1073600a91aa839700548d241c7802a3fa20e0c0151d8906f600a91a2836300548d041ad802a453a0d5c0151bf106a600a91ac8347005488c419d802a442a0c4c015223905fe00a910282f70054848416f802a446a09fc0151f9d04f600a8e8e826f0054891412b802a3722092c0151d45047e00a8eda823300546a24117802a3c4208ac0151f11044600a8f38821700547c14109802a3e12080c0151e9903f600a8f7e81eb00547c040f1802a35a2075c0151c61031e00a8f86817700547c54047802a3d7a000c001008e02cc93380bb018e005476c8ed51a8a1a342d58ee10f0e398c11193311d8a1044a27952501cb12f467a40c7802a3b6476a8d450d1a1aec77087870afe398c1118ec5082223fa05dc0151c621adc76e8e8f002a124c75a40b3802a4a9c7314047802a000476a8e4d006e499c71880471db21adc75a8edd093a517443788f30d7604fc7704047802a398c2d384f302be031c0c3911e807f03c440b4001802a00fc000804713e23b5c8e690d322b62b9c8e0919522fa473c88d82690175011e00a925d24ce39ec6a28e31008e3a3c1118e62808f005492e8ed51db63ad423b80470ba202cc22e86b91dc20bec02882410c56235c46a88db10d2220c15b82f307ea019420d849509aa137ca9e94491db102ce00a804724ba5a6c76e403f802a) (ReplayFast.packedGroup 6 0xfc3ff831b107e021a0fdc12d066600542b441bf837e0c7c0e7820901620b4a0e7d157063506fe05382d282db068c104925d047e04b419981f6813704fc1868308801b00041318001001a026600282ec801b02640368661001a03241ba400d8002003404cc09b013200040958453063e0b4c02491c124de4ca40d1842f05861d9c2eb808f06360d64a754143800a1a6204cc00501260264041402988a600a41f84099812205b4000831f03b2026c2e682d30132082401982c3002a050c09a82910ece09620b6c6b102d7000419e413781c60622095c00101320822093c265043504362c9891e816f0ae4055c65103f5024e0008262810700041764029915a512a006c09304110006000802901560954041800d15ce02da055c001005202ac11c40b781220caa055c0010052020c048832b0156088c228810d281e49940a4800f026d02ae000802901220cac041800d294e0432041c029000208e4086802900020cbc00680830052000405b91c1015502de05b800d010600a400081ff03f2088c12a80e3026d02de05b810d8052000404d82d6816f00a4000832f010600340b5845f1aaa00a400080ab8a1204da041c029001a0004040832f04720cac033c0c924cd00a600280290d3202dc006808100ce020c0df82f6810700a404182c9007612642768575125e04340e7406785e204842a582010bbe07e43588066810702dc014800d08be49bc0ad820080cf0bec34c81350606105c12085d115c20dbc60640298136003405b8029024e020c03392a7068a115c3b3828b033a0b7c18686b10531019e0b3845f2602019ca57816d0eba19341348261150e04aa041c127005202dc006809b045a025404180ab05bd020e14d808303fa038c1024083845a025425889190432020c3588242853708b404a82cb01571ac40554127813600a405b800d024e4a9c8e081de824f08b404a84b1024e1d9c14d82df048608640ef429b812a0a443588259882e1acc3bf827b18a9049e16a82ca80cf019c22f81268433057448c877f28a9061e3b384990ca2061a06ec01501b902ae0558344810712c400a808281571d9c22b82190ca202ac00a818681570a2414c82a7015508660ce813f2cea0114328827b2c9500a601486b104a103063b18767057102be1a284992c5e21b491e823d053500a601480c1015e00a405b82af001a470416a833503b701543b38339083102be01480b7001a02bc060c27b0ca2026c16f803b03b6086416540af82ba105c0fc813501820d14153876716d234043bf83d319b60dac1be8ca7015e3262014c417016e00340b5845f00520b145d58258858b117c006816b1aaa0aba153d675054d0abe145805484b304d412c8253181a0aaeb3a8299054f173c0ce429b8a120622145c50903f90436359810c84ef055424d835d26d502b691f80ac84331d9c2e6964a816f0244040926704320c8c32880b701d90866358811e801b0264000800d062903666258ac909b6314a006c08105461ac404c800505e6074c006821b08160a3a006c0990432003400282f3051e14240bd93cb082e0364035c28f096209140969626801b086404c800d053500be27c806b020a088401740c5898e043c062426f8b021634159421981020f3a0fdc27b1ad506162e782772629050698f944a821b1d9417a40a18b1a08a2042c58d02c249742308151167e16bca56855d02c2030c086400b8a0e116428783228003026c04c800b0002086a03bc5970b1a0ae2005c0910015014624d82888017026400540078242001c565400f85fe0222005c00b001e1184000805111fa05ea028c08103e2000414784510932002c0078461052a141c429828f025a12c41228121159650cc003400f80020c42005c001001e0264327800b00a2000423b808103e20a3c22b83e32c5e219c401884f09d60d6c03b94ab02f20abc0424077851e1264283812d0962091409080e302f60a4413d8aca801f0264179400b8ad60006048800b000249940509288800302840a0800b00ee06840408001001e086404d84ed0aea2b9c1908242814305040058077030a499415880a101d906160a0800b03420204000940f15ce05740bec1fb00a901be3948c5300de2db20a0c1a1010202440f84083826a141c0c2400b8106002c0be8141039f026c2ef41418102068403681f100ee08642ba845109320f8c0a0417d810605f404081a100da07c4005849900ee07e49e583390292073c17b857500760e4a11bc54b0bbd086604d821c839f114423b864f0ece09ba0bec0830102068403681f1001611441f18077039e0bdc0be82fa839f114424c83e30c9e1d9c0c381890aea202a0c3c5d707ee0a2caf1400b8016003e04d82de8017020c34c800b062e0672005c081034201b40f8845700ee0a74276800f24de10bc005928100a9020e040808324ce309c1f181a1010201dc61982b103e20c8c276962f0c9e59cc43341418c9e1d9c4054083812203b203bc09b01020684041806d03e2073c24c80772c5e2b9c436881503f6061c27f815d0282503c05c8037048507ee2288205066a022493282ff03f9073e04d807701062b9c04180770102068403681f10512126c02a818709fe05740a0940f282602e4989803704d2205c41f81fa830b1dfc17440778136086404081a1010601b40f88077030a0bc40dfd2a70401)))) (q (q (ReplayFast.packedGroup 6 0x5ac0fc806080c70a7409b825680c3000418d405182ce4f9c11b4015a8b613b47f3400d80020034118400f8046003c003803301ea0a34028811702ae005406380dd0202142c2c6820303f2044200ac15708a2022417f801480a30a3424c962f10da48f402880c7047a042c10192a701420442028c2950676080a013c15900c5008e00380eb0046062c00380f5022e12c4019800f02aa0a3424c8459293e0484044861b2b6e021c20b8b65039223d2011c023000e03ac4d98033000e03d408a92a7021611cc276828d0ca605d2011c007040500569328100801f003c003804701ea0454019828d0932005408b84b1004e04442c68051022e011c08a802302020a5c19b82bf049a3082013c203008e04540ae962f10de20fc0138301018d009ea09919702010056019800701ea0a3424c800f008e045400a81110b1a080c0138051818e08a498f8d98804f0cdc15f8084802b0a3407a962f10ce080c95393fb0215003e93380078066003c0038223004e00540de816d0021005601381ed2a82589410681030b5e09bc0918051025a12c400a8aec80a3040c024816128a64f2c05782c8804f088c083802703da06f4008805d049e063c1598a1b10ea21a40304027820e07b4aa0800b814a0832003c00f0066002c013806b000e455c02880b881af0cbc00882f880a30ccc09684b100a2104456d40078066003c005806b004e001c25880510822080413d8c4905220aba035c027000e01ac8ab92e302c202e420885af0b1a590a035c06b00ef078c00881fe80d749bc8e091950856111c100806b02f2063419c81f303fa15d40c383fd01f101ae16e808c804f01dc0d0858d004e0ccc096806b2c4a16bc0b9402788fa009c57595c500b608b4024806b01864e240b0826b0d264f2c06b406b80ee001c0a8858d00d6080203bc077025e04b4122849b02420d6cb1284b10b5e0ab42ba8aec825f016c0039157293a08040ed9157066901de003807705e60d6cb128161051e4f2c057407780b6001c8ab949d23820804057805480d7142c02a4007a8a601242588051000e104403b812d00d60ccc56d4077852a3124932915704e607f2003d45300920144258800703420ccc09680870d6a01da003c461052a01f40a49453009249940979541025a09140bd828f08a2001a097d453009205f2056c31106460604195400b801e00cc005812f015a002c099813b0622092c091858d09360534096805b02ee2aec55c85af07be06540e293a305c105ce258805115d904ce056800b02760c44195858d024604cc15884ed08e6194c05f817301d904ce05f80ed0266126401d963482770294056800b02760c520bac45902e70f8ca97962e827700d4b1282ad070a0f8c147412f8172029407fc32b00220702056c0ad061d02e618a8011025d02b600586ca80830104052812e808300440528314801703fc02080ad2a82063c0d9800b0172092c1588f6d038102e60d9800b006a09e403887ff0ff2239443980b908060bda07fc041036602b4aa0818f01fe092c0e082b1024205cc50d40ff84f21164aa0803500e21fe443980b9044a55040e595ad0d6e075a05cca1b2772071a056c04102ea0c3c056818d032e447c2b985a904f208140f3876504ed02b613c8205277207ca031c0ad2ad1010602e813b00aa1264020830e801f003c031820d01620b2a03bc0770b6e2bb2031c033001e018a051c14d0409021e20b8ada80c7018c10882df00c602c4108828e80c7018c10d8087045e0494932824302fe03fc40a886d2c5e0b7a043c06304360544091858d05be114424c803b1142518c25d821d0266077a028c01500a1008e01180fe80c702c41178311062a018c932824502f60bfc0ab849b0242000c011c023102d018e117831108c251c41ad403f809203b201bc0690465008e41f9196801f00cc0078211020600fc22c815900c6029c12185df0936008c13e87670ff61ff49dc8277102648f410e8573006e14740c681df017213aca1281b680c7029c00492a703bd00fe10880ed22ae0152007c033001e499401f810700c6092c08380ed2c5e21b4187923d0306028c0dc82b080c7499419580ed2c5e219c9fd835e807f00fc11340618c4a443c081403f82b2029c03082de801f003c16b80a70656455c0ff400f806600fc0df81b1010e003c8ab827303ba08140318054810f021c57381c101da0a0c1af4087810e06fe09e915703f9021e04381b1820e05b68ab81ec810f09cc329808722ae4fa415293b7107621acb178054810f04940768363232d003e12581b301da02fc007403f82da089c13c803f0ffe20fc8cb808703bd05b6053817e806703f411881bf0362073c17680330412060427b816c80670904019831e839f06c40df81cf03b2117447e823f063d076610480a5063e05b60b6831a839f06fc0d8956d063506c60df82310432068c0e78209002206c40ec82ed03024f2c47e829115d610bc1318209027209ec0fd94370635076610c81a3037e07640f4831e83b308fc0e7c1d9039e0c7a0ecc1bf03b20bb4120c0c904c5076613c81bf0d6e0764161823108b200d40ac80710ff221ccad681b12a820c6a10cc1bf0462086412082ed039e00440d893e9054a57f441d886b2476098a120d453052a012413181cf041209cc0fd4219863e086411fc0a504110866161823104ea) (q (ReplayFast.packedGroup 6 0x1400982c7001100de01d81088043042401080f1002603ac04f80050142015c436923d0a4e126405d402186a20cfc1e18151013e00143d185070efe06840508761004203f408e803700a2481417f80c705222b3ca968c4480a303f42c9809f000a028442c88af01c202ea01bc00504f60282010c1a1079e0f0c0a885930342027c00280a10ec21e8c28380490202030c0b08b8916c616cc27f82e5286e54d444d80f28027004c01b9267002600dc05180210a0e042406480a1000a008a01bc0130042014402580a101ea115c01b810112321ac40fc809301ba031c3b0830c80b3014405091c1018e175c04740378026011c01b8093002601440508651004209c49d988e110d6042402bd62f017500de009804b01ea24640804021802602e400980210146004c02880af0196025407a40218b4e004c01080a108ba040495382808043004c0368066803f00ec9ea401d91e6082a009d491011a021c00e93170026023424081972752022a00ec08d0b46021a009c22d00261204046808709e61e54046818d0902007406940138b520634240808d010e4cdc3c8933b09e6040c009965500d252441e9819f2936065caa184cb2afa485c41886e70952197c15081050a5e037a009c22d0026040ca48957d031a16a4b2a84812a85004e081818d0b5259540468481293a007c009802100b6016402b8087099613cc254933b266e1bac3ca8785263a00dc03082112b26091ca5c834705ba083a030c08d01f21a6411c80ed00c2029c14c86bb05bd040e2d4818d291a023404340d3857a564a048c0a701d9023600294890422538c098805481171e6c0cc808c80cf019c08440838aea02ea03fc0f50096499a021c043000a49740434043a4ca006c03f835b0086006c0fe40438106010c17f801b000a0204a5381df03fe0774139922f107620a411d81ee8107006c102407f803608140d08003000a000424e807f003602c40ef8295066607f40418273068101fe0d0812c80370204045816509f2006ca83801728cd006e03f801b00a101fe92e805122ae034c0b2941309f209fc23085b500fe104414f866b06c2462c04886b504a5024658a8c1307162f92046c3b9011901f602d851508190146025800501e9012e03e80470216012c050805124ca031a028c07d008e012c01c823b232e20ec414809105fe014407e407d809602842308295020601f40ae81008207012c050829508c251f402580a108c2040a065c0b900960284230806d001a06840f8400d81e24974006404b8d1a021c06580c700964ca41a94103801a03c2065c5090211027e2838086812309ccabb408383fa081408e82ff016209cc561829503bd01ee0a0944480eb57140d5406b84f209b4092406380d206ba014c14f02a2041a006c3cf001a02e401481e501fa047404f81008053031c05283530145003eb1293e905ee062415295fe801b003c001800d005203f2006c00d000601ac00280630142029405182a311fa14240634063800a084415a8483014a02340ca806328ca0ac2031c21111fa519403182f680d703d4052946500d60cac1128013112e01d403d406b81ea5194abc8224808b1634285400d8006003c006402984aa00141788211058e0994125850901050036283800d020208140ff8045093e0014100821100521acc0f3400380d6021c001819d024603b4147845f11fa0442035c14300060674147810904f61284088803f800a0a4447e8c0f0d62117c359841301821dfc62a400380d61254147839105be032c0818151007e0bfc08e8003102e204c41f88251156045413981dd02f2015408b829d0af64f5c0dd81a7083a0db4133403f851e032c081839105be0a2409180ed007e514c34c827303ba0244898883d247a553c02a8117053902461ac809100a9048e052828e81970a3c0fa81e5051e4974144811d00aa027e09681f680d70a3c088828f014a03b4035828f014a03b4065828902460a74097829505221a640ce8055013e040c94695df0fd6519a04fc57b013e098a097c28f014a03b408a810901960a240a5811d02460a7402a81910256040c2bd812f027204cc0ce92650d321944177413383ca0bfc0998ac315ae0c1c1a18354826753841f7834d185e037c3e985b2825f0a249e58ab3033a294c592412b88be52fa065c28f02220a3c052803f02460a74076825b04c2042408a945324ba1a640818651019603e402a847d00b6058406181910d264e52091c28f01620b7c08b805480d709ec139806a822b042490d8aeb0229045e08481952c4a486c08ac0f9002208e203ac4ff032a12040348075020a209ca2b808c822302c416f40338cc20022000c0010065001e000800680470004011410b80020aea084c00105190406000820281fb000408b40f580020452078c001022103ae000810a81bb000408440c78002040205dc00101f902e600080f4815f000407840a3800203aa050c001018d024e00080ba808f0004023400f8002141c346800e811f000492e80f50ece115c047820306b2024618994708113029417940878002003a042c2ad03020892040c001000a003a006c0a303d90006000809101020d5c0064083848623f409f40618c9e051a000c09100020c7c000816b02560184a07815d06350186030808280d70c740ce40618ece024c030800d000230a40d140618256) (ReplayFast.packedGroup 6 0x2400a800f000a021c22e81cf000e002c00d8417002201541028455221e219c4398a1b03c60086004800d08fa54dc61693e915d6101c04e401b8d6e003a008c0110016085a008c009009a003c14980050c36105c2e080d10022002400780050c3617040e78015010e05a400d80c50d72073410f802b05990046004800f000a004200dc009001e001430d85c1039e0054043800702d2031435c802b19e201bc0d44015801607ca007c00b0036001c1328054800f003c00a800b001e0c3c0058201001213dc13d803f000d006e0058200802b002c100800b055d00460058076801f002c021830e8017003c005803700220014044808b0012002c01b800f00220014044832b00420c2c18883c3032a0ac42c39523005a1e1c2da8ce48023003c00580ed0076008c08f802106160c8c2e680aa8017003c005800500da0b64004400b80120054007800b2ada06cc05f80232a82004c010801b00220a6411c80f901f6172c14e401b849209e401a401185d61fe43fd887310d64f940228222801700240208003001e019c01080830022002c028401181160024006801b09f211f422e81050046004401081950326548c0b8802d016619dc06f88f704f208d200dc00f010900560048015008e060c0018011001e08b400d847d00ce009e22e802e8037002402381830081005600480470306009c02b80470017002400781830036065400181790052016400a800a80b300240c18195004201cc2d98003001e008c156807f0786018413c802d0526310202bc009008e060c007808100d1011e023805180122bac013404780ba002201bc079001100d6014803500e21fe443980450eca00da022c2c12b5a06f201bc7fd247a1fe443988652692072c0eb85fd07fd00a611182250eca09e427685790089006e19880290621003e00480370522455c00d80230042000c09a8047055601443bf80c1001e4b8c2d980731a3d01460048023003600840da86bc808f002401b829122ae006c01180570fe206d423e8050806f00248ab801b004204ac001808d02c200dc17982f505920bc43b2810c806f0024046816122ae000c01d801b004204ac3bf80230182011c2e68037227202dc02c80ab0491016624f96a4808f002401080230036455c095877f011a058400781490006074416081d30612127c13d807b007e0cb201bc0c101a9003e004800308a6030409a8059006e026c023941d0826003c12e816e811b00248ab800300360084095877f00464f2c44b813500ae16cc03980c10556347a045caeb0011022607f800880f3008c010801322ae060caa082b10616047c0e0921b0b960caa013c0410011008e004802722ae1ac401180092ada009a034c0090042085403c821e80974fa4004402d80960022013c069004200b42da80cf0d621adc0138002810b0084042401180220022042c30b0107029410a407983020bd2034c6b1010d008601086b3010d0086004806909f201e435980030d720084013845f02ca519c04b80170326051429080e880430024010925d015901fe004808505ed01e6067806900f2058c359800100fe0c4412282792cbe000a03fc009014a1ae405640798d66002427c9573019e01a4056806d8006019e052806680d300240c183d32436001c0af85ab03a9019e1638311024e0bca030c0a503a6066c0bd403783a600dc0bd4059834a0b0202bc2c905f60b9c181401180ea0044182405181ae0022025c2e327d1011e2e68d00802b1d942398451002a4d22022c159006a140a01cc099000100b603c8008804f0024056802184ca0222006c0690013002400980268013003407a804b24ce00340008009012600b407e8039092a003407a804b014603ac090857f02121154a4f8e1f221d002600480b90042117401387750b5655bc080402d807212540108027001a03d402580a3006a03ac2398009017205a408483e308aa0fc4433802d1b4613ac9f6402d807202ec0848021001a03d402580a301d6024c3c3802d008a527c35b872925ba105c684402d801202e4010802d2872040201cc0090172008422e8027001a03d402580a301d6011405d804701fa05a408493c7293e024c30d87290f0e00ac20b8a5d00723422023c0090172008422e8027008e52dc080404780a2011c06380cd001202e4010845d004e003407a80eb0b56024c3c382ff020213e40af853904fe4b345a64051801a03d402581530145011e05d8045001202e40108027001a03d402580a30526042424e949f0c36040420b815f212e3122022c00d00fd0086013800d01ea012c01080a28073081c96680da804f003407a804b079d003601380a3001a009c05180090172117c937815b020100de2e780b50309009e03683cf00da0014010c0670141003600480b908be0032004c109013e001401b80f10026002401b80f1002603ac27680270292027c00280a10ece008404980c90146059c07e82850d76037201bc09f000a00dc05040278212027c00280a1004e03c401bc0bb02a20112013c09f000a004c01b80c70012027c00280a1004e028c084805901c603f2013c09f0072004c07584ed000a009c0504037802603ac04f8005014200dc07e827b00a2011c9e580a3277202ea028c09f000a02841638032806f00dc00980eb09da027c00280a100a2011c8e080a3004f020c0134051813e))) (q (ReplayFast.packedGroup 5 0xfc02c8043002200a4052802d002600bc01a841101c9001e0038009003e07040538028800f08b400a808b00060164010845d000a003c0048075004e0144003834f080e018c2ac84c304420d24a024021802a000c0408058802b008400280590112005401080130016070c9868daf000a01640048075010601240b38061098a4f6c0544021810e021401d8169002a004c005800f001201d4116803d00420c641928329008d008622e93db099255242478030802b005402c801f010500560408021007e016422e8009002a00a2010c021003e00249a24021803e105c01d845d0041007e92e808100b200e40014009803e01040048011008601640014009803e02c4004404180d2007e00f80788073011402a401f810a020c00f807f00b1007e04280410072125401d8089061e004c1fc800510ca014c22a801f097a029c017403b80b2020a01cc08502d2020c02c93c7010a0164002809500b211740b485390ede0fe401c804d002603149fa8005010a01cc03694190c520784089803b0c6a097a01dc683042500e6029801307f201e40208169010a023402c803b0cc200142088039012e286c25e887510fa21a415b806b012212549e380f70236043c0328c5d011e106c1f981eb03f9024600983f900b20014432803b00a6007caa583f5083604f404885d10d6a047a035c08d00b219841fc80790072021404b84bd0822004c002886500a601ac24a8a9f01de007c20d80930b561ad4ac18adc812f004c01780a705610256275808e80d70fe403c808d00b211740b4801300d613345af82d080d70fe403c808d00b205a49e393f70cc200e4208845d010a024c27585390ade1a0c094806b01b1024e02c8005011f023c053809180260ac419580bd0615023e009802f006e02f4033408d80f20226041808580924ca2041c091007d01fe330803880f3004c03c808680fb016434c40098006016403480430621001e003807d001101ee0038d9d001101d603a80088067001c019406b800e01aa031c063001101e6003825080ef001c193800880e7001c1434071800e0aa2037c613001101b600384a280d3001c117400d801a02ca033c0071d61018692c800880bb156c004405ba2de002202cc009000e084202bd6470011014600394930011011e9ee8008808b455c004404191e2002201fc00705bd00de00382d6806b001c1694031801a0412017c007043900b6003821a8057001c0ef4029800e06b2011c00d006100460038124801f11f4004400b80b60022003c00f0026001c00586ca801f003c35b80108037117400ac41700410046008800b00a9004600880070016085c0cd81fc8023) (q (ReplayFast.packedGroup 3 0x241588011017a286c167842705b5001e00b80070ae601bc25d86b5061600141958009011605e42ac82b10f0e11cc2a9801d116d001e00b806f0232001c007800b00ba022c025800508ba101c018800d06ca19cc33b80511c0e14dc29880190456039c0278022802f006c08f81c1000a005c195401180220ac402f81c08007016403e8003002600ca00bd1650011005605380088023001c1254009807e01640028087005600fc02c80050012003c025807b007e01640218011000a08b4052802d00b6015c1d8801700ed002627c803f00b2010c0088005006e0294016801300b6015c0af802f27c600946d180670f0e) (ReplayFast.packedGroup 1 0x404080028003000c0218015000a000400b80070d6a0c2c002832b0012004c03840098382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36205 : (runProg 6 (evenMask 217) (s36205,get4 s36205 0) p36205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h13 h21 h30 h36 h68 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7284,(R u1 Z3 1)⟩,⟨Z920,Z4422,Z7847,Z920⟩,⟨Z1798,Z5364,Z1798,Z1798⟩,⟨Z2613,(R Z6616 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z300,Z3663,(R Z7390 u13 13),Z300⟩,⟨Z1108,Z4640,Z1108,Z1108⟩,⟨(R u101 Z1999 101),(R Z5550 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2793 120),Z6941,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3858,Z7503,(R u27 Z518 27)⟩,⟨Z1331,Z5066,Z1331,Z1331⟩,⟨(R u101 Z2320 101),(R Z5777 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2973 121),Z7031,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z4208,(R (R Z7744 u98 98) u104 104),Z751⟩,⟨(R u30 Z1514 30),Z5171,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2442,Z6210,Z2442,Z2442⟩,⟨(R Z3209 u94 94),(R Z7146 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,(R (R Z7313 u13 13) u108 108),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4478,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z5422,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,Z6708,Z2656,Z2656⟩⟩,⟨⟨(R u8 Z362 8),Z3726,Z7425,(R u8 Z362 8)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4688,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2137,Z5656,Z2137,Z2137⟩,⟨(R u120 Z2840 120),Z6973,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u4 Z580 4),Z3886,(R Z7543 u104 104),(R u4 Z580 4)⟩,⟨(R u91 Z1385 91),Z5086,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z5845,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7058 u13 13) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,(R Z4276 u36 36),(R (R Z7769 u104 104) u108 108),Z777⟩,⟨(R u27 Z1566 27),Z5196,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2460,Z6304,Z2460,Z2460⟩,⟨Z3263,Z7169,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z7342 u13 13),(R u1 Z42 1)⟩,⟨(R u4 Z1005 4),Z4528,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1902 101),Z5457,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2688,(R Z6901 u13 13),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R Z7451 u98 98),(R u65 Z434 65)⟩,⟨(R Z1198 u85 85),(R Z4942 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2193,Z5687,Z2193,Z2193⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6999 u98 98),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z666,Z4116,(R (R Z7644 u98 98) u104 104),Z666⟩,⟨(R u27 Z1404 27),Z5109,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2386,(R Z6070 u104 104),Z2386,Z2386⟩,⟨(R u57 Z3106 57),Z7078,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,Z4322,(R (R Z7798 u104 104) u108 108),Z807⟩,⟨(R u30 Z1621 30),(R Z5276 u36 36),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u121 Z2532 121),Z6343,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3293,Z7196,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3616,(R (R Z7372 u13 13) u104 104),(R Z139 u68 68)⟩,⟨(R u21 Z1044 21),(R Z4582 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1941 101),Z5488,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,(R Z6923 u13 13),Z2753,Z2753⟩⟩,⟨⟨Z483,Z3813,(R Z7469 u108 108),Z483⟩,⟨(R u120 Z1234 120),(R Z5015 u36 36),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2239,(R Z5716 u36 36),Z2239,Z2239⟩,⟨(R u121 Z2939 121),(R Z7015 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z702,Z4156,(R Z7664 u104 104),Z702⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5138 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2420,Z6114,Z2420,Z2420⟩,⟨Z3172,(R Z7111 u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u65 Z866 65),Z4364,(R Z7814 u104 104),(R u65 Z866 65)⟩,⟨Z1659,Z5340,Z1659,Z1659⟩,⟨Z2567,(R Z6534 u98 98),Z2567,Z2567⟩,⟨Z3317,(R (R Z7249 u98 98) u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R Z7298 u13 13),(R u1 Z10 1)⟩,⟨Z926,Z4436,Z926,Z926⟩,⟨Z1813,Z5372,Z1813,Z1813⟩,⟨Z2630,(R Z6620 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R Z348 u72 72),Z3670,(R Z7396 u13 13),(R Z348 u72 72)⟩,⟨(R u30 Z1112 30),Z4652,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u57 Z2067 57),Z5576,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2799,Z6945,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z541 91),Z3862,Z7509,(R u91 Z541 91)⟩,⟨(R Z1355 u94 94),Z5072,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2330,(R Z5787 u36 36),Z2330,Z2330⟩,⟨(R u121 Z2977 121),(R Z7037 u13 13),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,Z4228,(R (R Z7751 u98 98) u108 108),Z755⟩,⟨(R u30 Z1518 30),Z5176,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2446,(R (R Z6254 u13 13) u98 98),Z2446,Z2446⟩,⟨Z3232,(R Z7150 u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7317 u13 13),(R u65 Z30 65)⟩,⟨(R u91 Z971 91),Z4488,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5432,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6887,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3743,Z7429,(R u8 (R u4 Z366 4) 8)⟩,⟨(R u21 Z1152 21),Z4704,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2143,(R Z5667 u36 36),Z2143,Z2143⟩,⟨(R u120 Z2886 120),Z6977,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z603,Z4056,(R Z7550 u108 108),Z603⟩,⟨(R u91 Z1390 91),Z5091,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2369,Z6034,Z2369,Z2369⟩,⟨Z3069,(R Z7064 u13 13),Z3069,Z3069⟩⟩,⟨⟨(R u8 Z785 8),Z4286,(R Z7773 u104 104),(R u8 Z785 8)⟩,⟨(R u91 Z1580 91),Z5215,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,Z6314,Z2471,Z2471⟩,⟨Z3268,(R Z7176 u13 13),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7356 u13 13) u98 98),(R u65 Z66 65)⟩,⟨Z1019,Z4544,Z1019,Z1019⟩,⟨(R u37 Z1906 37),(R Z5464 u36 36),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2693,(R Z6907 u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3783,Z7457,(R u65 Z450 65)⟩,⟨Z1202,(R Z4956 u36 36),Z1202,Z1202⟩,⟨(R Z2219 u108 108),Z5692,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2916 57),Z7003,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z671,Z4128,(R Z7648 u98 98),Z671⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R Z6076 u108 108),Z2392,Z2392⟩,⟨(R u121 Z3132 121),Z7083,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z815,(R Z4332 u36 36),(R (R Z7802 u104 104) u108 108),Z815⟩,⟨Z1641,Z5314,Z1641,Z1641⟩,⟨Z2548,(R Z6370 u104 104),Z2548,Z2548⟩,⟨(R u120 Z3298 120),Z7200,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3633,(R (R Z7376 u13 13) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,Z4592,Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z5494,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2775 u56 56),(R Z6927 u13 13),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z497,Z3818,Z7475,Z497⟩,⟨(R u120 Z1242 120),(R Z5020 u36 36),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2249 u36 36),(R Z5755 u36 36),(R Z2249 u36 36),(R Z2249 u36 36)⟩,⟨(R u121 Z2943 121),(R Z7019 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,Z4166,(R Z7668 u108 108),Z710⟩,⟨(R u30 Z1502 30),(R Z5151 u36 36),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2430,(R Z6138 u104 104),Z2430,Z2430⟩,⟨Z3179,Z7115,Z3179,Z3179⟩⟩,⟨⟨Z896,Z4380,(R Z7818 u108 108),Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5346,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,(R (R Z6540 u98 98) u104 104),Z2580,Z2580⟩,⟨Z3326,(R Z7257 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R Z7302 u13 13),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4448,Z931,Z931⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z5379 u36 36),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2641,(R Z6636 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z3692,(R Z7403 u104 104),(R u8 (R u4 Z354 4) 8)⟩,⟨Z1133,Z4666,Z1133,Z1133⟩,⟨(R u121 Z2106 121),Z5596,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,(R Z6952 u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z3868,(R Z7528 u98 98),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z5076,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,Z5799,Z2342,Z2342⟩,⟨(R u121 Z2981 121),(R Z7045 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4248,(R Z7757 u98 98),Z761⟩,⟨(R u30 Z1524 30),Z5181,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2450,(R (R Z6268 u13 13) u108 108),Z2450,Z2450⟩,⟨Z3240,(R Z7157 u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R Z7334 u13 13),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),Z4502,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z5441,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2678 120),(R Z6893 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3750,Z7433,(R u8 (R u4 Z370 4) 8)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨(R (R Z2165 u98 98) u108 108),Z5674,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2892 120),Z6981,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4076,Z7557,(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1395 27),Z5096,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,Z6044,Z2376,Z2376⟩,⟨Z3076,Z7068,Z3076,Z3076⟩⟩,⟨⟨(R u8 Z792 8),Z4296,(R Z7781 u108 108),(R u8 Z792 8)⟩,⟨(R u91 Z1590 91),Z5249,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),(R Z6320 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3276,(R Z7183 u13 13),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3577,(R (R Z7360 u13 13) u98 98),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1030,(R Z4560 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1910 37),(R Z5468 u36 36),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6911,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z463,Z3789,(R (R Z7461 u104 104) u108 108),Z463⟩,⟨(R u8 Z1209 8),Z4965,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2224,Z5697,Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z7007,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4136,Z7655,(R u30 Z687 30)⟩,⟨(R u91 Z1428 91),(R Z5128 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,Z6086,Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z7089,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4343,(R Z7806 u104 104),(R Z824 u72 72)⟩,⟨Z1651,Z5321,Z1651,Z1651⟩,⟨Z2557,Z6398,Z2557,Z2557⟩,⟨Z3303,Z7209,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3641,(R (R Z7382 u13 13) u108 108),(R Z272 u5 5)⟩,⟨(R u21 Z1099 21),Z4610,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2779 u56 56),(R Z6931 u13 13),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z504,Z3823,Z7480,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5029,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),(R Z5763 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z7023,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4180,Z7680,(R Z720 u94 94)⟩,⟨(R u30 Z1506 30),(R Z5156 u36 36),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2434,Z6158,Z2434,Z2434⟩,⟨Z3195,(R (R Z7129 u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z906,Z4394,(R Z7824 u108 108),Z906⟩,⟨(R Z1734 u36 36),Z5352,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2589,(R Z6558 u98 98),Z2589,Z2589⟩,⟨Z3351,(R Z7268 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z7306 u13 13),(R u65 Z22 65)⟩,⟨Z935,Z4468,Z935,Z935⟩,⟨(R u37 Z1873 37),Z5401,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2646,Z6676,Z2646,Z2646⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3716,Z7408,(R u8 (R u4 Z358 4) 8)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4676,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2128,(R Z5611 u36 36),Z2128,Z2128⟩,⟨(R Z2831 u56 56),Z6956,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3881,(R (R Z7539 u104 104) u108 108),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5081,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2352,Z5816,Z2352,Z2352⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7050,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4264,(R Z7763 u98 98),Z770⟩,⟨(R u27 Z1558 27),Z5190,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R Z6282 u13 13),Z2455,Z2455⟩,⟨Z3258,Z7161,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3519,(R Z7338 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z992 4),Z4512,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u101 Z1896 101),Z5448,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2684 120),Z6897,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z406,Z3756,(R Z7447 u98 98),Z406⟩,⟨Z1194,Z4912,Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),Z5679,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 Z2900 120),(R Z6995 u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z647,Z4092,Z7563,Z647⟩,⟨(R u27 Z1399 27),Z5101,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R Z6062 u98 98),Z2380,Z2380⟩,⟨(R Z3101 u108 108),(R Z7074 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z797 8),Z4312,Z7789,(R u8 Z797 8)⟩,⟨(R u91 Z1597 91),Z5256,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z6338,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3285 u56 56),Z7190,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R Z7366 u13 13),(R u65 Z126 65)⟩,⟨(R Z1038 u68 68),(R Z4568 u36 36),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1914 37),Z5478,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2734 101),(R Z6917 u13 13),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3799,(R Z7465 u104 104),Z478⟩,⟨(R Z1223 u56 56),(R Z5002 u36 36),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2230,(R Z5708 u36 36),Z2230,Z2230⟩,⟨(R u121 Z2933 121),(R Z7011 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4148,(R (R Z7660 u104 104) u108 108),(R u30 Z691 30)⟩,⟨Z1447,Z5133,Z1447,Z1447⟩,⟨Z2415,Z6098,Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z7093,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4352,(R Z7810 u104 104),(R Z829 u72 72)⟩,⟨(R Z1655 u94 94),(R Z5330 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2561,(R Z6462 u104 104),Z2561,Z2561⟩,⟨(R u120 Z3307 120),(R Z7230 u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3647,(R Z7386 u13 13),(R Z295 u72 72)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4624,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u101 Z1995 101),Z5529,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2788,Z6937,Z2788,Z2788⟩⟩,⟨⟨Z509,Z3835,Z7484,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5058,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z5772 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),Z7027,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4192,(R Z7738 u98 98),Z724⟩,⟨(R u30 Z1510 30),Z5163,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2438,Z6178,Z2438,Z2438⟩,⟨Z3205,(R Z7134 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z910,Z4404,Z7836,Z910⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R Z2593 u98 98),(R Z6572 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3372,(R Z7272 u108 108),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7293 u13 13),(R u1 Z5 1)⟩,⟨Z921,Z4424,Z7850,Z921⟩,⟨Z1799,Z5366,Z1799,Z1799⟩,⟨Z2616,(R Z6617 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z308 8),Z3665,(R Z7391 u13 13),(R u8 Z308 8)⟩,⟨(R u30 Z1109 30),Z4644,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z2000 101),Z5552,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2794 120),Z6942,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3859,(R Z7504 u104 104),(R u27 Z522 27)⟩,⟨Z1347,Z5067,Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R Z5778 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2974 121),Z7032,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,Z4212,(R (R Z7745 u98 98) u104 104),Z752⟩,⟨(R u30 Z1515 30),Z5172,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2443,(R Z6238 u13 13),Z2443,Z2443⟩,⟨(R Z3210 u94 94),(R Z7147 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7314 u13 13),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4480,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),Z5425,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2662,Z6884,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z363 8),Z3727,(R Z7426 u104 104),(R u8 Z363 8)⟩,⟨(R Z1147 u94 94),Z4690,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2138,Z5661,Z2138,Z2138⟩,⟨(R u120 Z2841 120),(R Z6974 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u4 Z583 4),Z3890,(R Z7544 u104 104),(R u4 Z583 4)⟩,⟨(R u91 Z1387 91),Z5088,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,Z5850,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7060 u13 13) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4278,(R Z7770 u104 104),(R u8 Z779 8)⟩,⟨(R u27 Z1570 27),Z5197,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2461,(R Z6309 u98 98),Z2461,Z2461⟩,⟨Z3264,Z7170,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R (R Z7353 u13 13) u98 98),(R u1 Z43 1)⟩,⟨(R u4 Z1008 4),Z4530,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1903 101),Z5461,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2690 120),Z6902,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R Z7452 u98 98),(R u65 Z437 65)⟩,⟨Z1199,Z4953,Z1199,Z1199⟩,⟨Z2207,Z5688,Z2207,Z2207⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7000 u98 98),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z668,Z4120,(R (R Z7645 u98 98) u108 108),Z668⟩,⟨(R u91 Z1421 91),Z5112,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R Z6071 u104 104),Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z7079,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z809,Z4324,(R (R Z7799 u104 104) u108 108),Z809⟩,⟨(R u30 Z1622 30),Z5283,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2537,(R Z6362 u98 98),Z2537,Z2537⟩,⟨Z3294,Z7197,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3619,(R (R Z7373 u13 13) u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4584 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5491,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2758,(R (R Z6924 u13 13) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z485,Z3814,(R Z7471 u108 108),Z485⟩,⟨(R u120 Z1236 120),(R Z5016 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z7016 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z704,Z4160,(R Z7665 u104 104),Z704⟩,⟨(R Z1496 u94 94),Z5146,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2421,Z6121,Z2421,Z2421⟩,⟨(R u30 Z3173 30),Z7112,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z878 u85 85),Z4368,(R Z7815 u104 104),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5341,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2568,(R (R Z6537 u98 98) u104 104),Z2568,Z2568⟩,⟨Z3321,(R (R Z7250 u98 98) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3403,(R (R Z7299 u13 13) u104 104),(R u1 Z11 1)⟩,⟨Z927,Z4440,Z927,Z927⟩,⟨Z1814,(R Z5373 u36 36),Z1814,Z1814⟩,⟨Z2632,(R Z6622 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R Z349 u72 72),Z3689,Z7399,(R Z349 u72 72)⟩,⟨(R u30 Z1113 30),Z4656,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2093 121),Z5587,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2804,Z6947,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3863,(R (R Z7523 u98 98) u104 104),(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),Z5073,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2332,(R Z5788 u36 36),Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z7038,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z4230,(R (R Z7753 u98 98) u108 108),Z758⟩,⟨(R u30 Z1519 30),Z5177,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2447,(R (R Z6256 u13 13) u98 98),Z2447,Z2447⟩,⟨Z3233,(R Z7151 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7318 u13 13),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z4490,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),(R Z5433 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6889,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u8 Z367 8),Z3745,Z7430,(R u8 Z367 8)⟩,⟨(R u21 Z1161 21),Z4708,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2150,(R Z5670 u36 36),Z2150,Z2150⟩,⟨(R u120 Z2887 120),Z6978,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4060,Z7552,(R Z612 u68 68)⟩,⟨(R u91 Z1391 91),(R Z5092 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R Z6038 u13 13),Z2371,Z2371⟩,⟨Z3073,(R Z7065 u13 13),Z3073,Z3073⟩⟩,⟨⟨(R u8 Z786 8),Z4288,(R Z7774 u104 104),(R u8 Z786 8)⟩,⟨(R u91 Z1584 91),Z5216,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,(R Z6317 u104 104),Z2477,Z2477⟩,⟨Z3270,(R (R Z7178 u13 13) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R (R Z7357 u13 13) u98 98),(R u65 Z67 65)⟩,⟨Z1022,Z4548,Z1022,Z1022⟩,⟨(R u37 Z1907 37),(R Z5465 u36 36),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2697,Z6908,Z2697,Z2697⟩⟩,⟨⟨Z455,Z3784,Z7458,Z455⟩,⟨(R u8 Z1204 8),Z4957,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2220 u108 108),Z5693,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2917 57),Z7004,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4130,(R Z7649 u98 98),(R u30 Z683 30)⟩,⟨(R u91 Z1425 91),(R Z5117 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R Z7085 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z816,Z4336,(R Z7803 u104 104),Z816⟩,⟨Z1642,Z5315,Z1642,Z1642⟩,⟨Z2551,Z6378,Z2551,Z2551⟩,⟨(R u120 Z3299 120),Z7201,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3635,(R (R Z7377 u13 13) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1096 21),Z4596,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1962 37),Z5496,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2776 u56 56),(R Z6928 u13 13),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z498,Z3820,Z7476,Z498⟩,⟨(R u120 Z1245 120),Z5021,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2276,(R Z5756 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R Z7020 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z712,Z4168,(R Z7670 u108 108),Z712⟩,⟨(R u30 Z1503 30),(R Z5152 u36 36),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2431,(R Z6140 u104 104),Z2431,Z2431⟩,⟨Z3186,Z7116,Z3186,Z3186⟩⟩,⟨⟨Z898,(R Z4384 u36 36),(R Z7820 u108 108),Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5349,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,(R (R Z6542 u98 98) u108 108),Z2582,Z2582⟩,⟨Z3337,(R (R Z7265 u104 104) u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R Z7303 u13 13),(R u65 Z19 65)⟩,⟨Z932,Z4452,Z932,Z932⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5380 u36 36),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2642,(R Z6640 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z355 8),Z3694,Z7405,(R u8 Z355 8)⟩,⟨Z1134,Z4668,Z1134,Z1134⟩,⟨Z2112,Z5601,Z2112,Z2112⟩,⟨(R Z2827 u56 56),Z6953,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3874,(R Z7529 u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z5077,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z5800,Z2348,Z2348⟩,⟨(R u121 Z2982 121),(R Z7046 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,Z4252,(R Z7759 u98 98),Z764⟩,⟨(R u30 Z1526 30),Z5182,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2451,(R Z6270 u13 13),Z2451,Z2451⟩,⟨Z3245,Z7158,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3512,(R (R Z7335 u13 13) u104 104),Z35⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),Z5443,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2679 120),(R Z6894 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3752,(R Z7444 u98 98),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1182,Z4906,Z1182,Z1182⟩,⟨(R Z2166 u108 108),Z5675,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2894 120),(R Z6992 u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4080,Z7559,(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1396 27),Z5097,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z6046,Z2377,Z2377⟩,⟨Z3077,Z7070,Z3077,Z3077⟩⟩,⟨⟨(R u8 Z794 8),Z4302,Z7783,(R u8 Z794 8)⟩,⟨(R u91 Z1591 91),Z5250,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),(R Z6324 u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,(R Z7185 u13 13),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3578,(R (R Z7361 u13 13) u98 98),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1033,(R Z4563 u36 36),Z1033,Z1033⟩,⟨(R u37 Z1911 37),(R Z5470 u36 36),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6912,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z471,Z3792,(R Z7462 u104 104),Z471⟩,⟨(R u8 Z1213 8),(R Z4981 u36 36),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2226,Z5700,Z2226,Z2226⟩,⟨(R u121 Z2930 121),Z7008,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4140,Z7656,(R u30 Z688 30)⟩,⟨(R u91 Z1429 91),Z5129,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,Z6088,Z2407,Z2407⟩,⟨(R u121 Z3143 121),Z7090,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4344,(R Z7807 u104 104),(R Z825 u72 72)⟩,⟨Z1652,Z5322,Z1652,Z1652⟩,⟨Z2558,(R Z6454 u98 98),Z2558,Z2558⟩,⟨(R u120 Z3304 120),Z7211,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z290,Z3642,(R Z7383 u13 13),Z290⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4612,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2780 120),Z6932,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z506,Z3824,Z7481,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5033,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R Z5765 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z7024,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4182,(R (R Z7733 u98 98) u104 104),(R Z721 u94 94)⟩,⟨(R u30 Z1507 30),Z5158,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2435,Z6162,Z2435,Z2435⟩,⟨Z3196,(R Z7131 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z907,Z4396,(R Z7826 u108 108),Z907⟩,⟨(R Z1735 u36 36),(R Z5353 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2590 u98 98),(R Z6560 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3353,(R Z7269 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R Z7308 u13 13),(R u65 Z23 65)⟩,⟨Z936,Z4470,Z936,Z936⟩,⟨(R u37 Z1875 37),Z5410,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,Z6698,Z2647,Z2647⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3718,Z7409,(R u8 (R u4 Z359 4) 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4682,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2130,(R Z5615 u36 36),Z2130,Z2130⟩,⟨(R u120 Z2833 120),Z6957,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z565,Z3882,(R Z7540 u104 104),Z565⟩,⟨(R u91 Z1382 91),Z5082,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2353,Z5820,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7053 u13 13),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4268,(R Z7765 u98 98),Z771⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2456,(R Z6286 u13 13),Z2456,Z2456⟩,⟨Z3259,Z7162,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3521,(R Z7339 u13 13),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1001 4),(R Z4516 u36 36),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u101 Z1898 101),Z5451,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2685 120),Z6898,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3758,(R Z7448 u98 98),(R u1 Z408 1)⟩,⟨(R Z1195 u85 85),Z4914,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,Z5680,Z2170,Z2170⟩,⟨(R u120 Z2903 120),(R Z6996 u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z648,Z4096,Z7565,Z648⟩,⟨(R u27 Z1400 27),Z5103,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,Z6066,Z2381,Z2381⟩,⟨(R Z3102 u108 108),(R Z7075 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z800,Z4316,Z7793,Z800⟩,⟨(R u91 Z1598 91),Z5257,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z6340,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3286 u56 56),(R Z7192 u98 98),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,(R Z7367 u13 13),(R u65 Z127 65)⟩,⟨(R Z1039 u68 68),(R Z4572 u36 36),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1915 37),Z5479,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 Z2738 101),(R Z6918 u13 13),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z480,Z3800,(R Z7466 u104 104),Z480⟩,⟨Z1229,(R Z5012 u36 36),Z1229,Z1229⟩,⟨Z2233,(R Z5711 u36 36),Z2233,Z2233⟩,⟨(R u121 Z2934 121),(R Z7012 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z698,(R Z4150 u36 36),(R Z7661 u104 104),Z698⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5135,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2416,Z6100,Z2416,Z2416⟩,⟨Z3155,(R Z7108 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z830,Z4358,(R Z7811 u104 104),Z830⟩,⟨(R Z1656 u94 94),Z5334,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2563,(R Z6464 u104 104),Z2563,Z2563⟩,⟨(R u120 Z3308 120),(R Z7231 u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3649,(R Z7387 u13 13),(R Z296 u72 72)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4626,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 Z1996 101),(R Z5542 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2790 120),(R Z6938 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z510,Z3840,Z7486,Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5061,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5773 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z7028,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z745 u13 13),Z4196,(R (R (R Z7741 u98 98) u104 104) u108 108),(R Z745 u13 13)⟩,⟨(R u30 Z1511 30),Z5164,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2439,Z6186,Z2439,Z2439⟩,⟨(R Z3206 u94 94),(R Z7135 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z911,Z4412,Z7841,Z911⟩,⟨(R Z1786 u36 36),Z5360,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z6588,Z2594,Z2594⟩,⟨Z3375,(R Z7275 u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R Z7295 u13 13),(R u1 Z6 1)⟩,⟨Z922,Z4428,Z7851,Z922⟩,⟨Z1800,Z5370,Z1800,Z1800⟩,⟨Z2618,(R Z6618 u104 104),Z2618,Z2618⟩⟩,⟨⟨(R Z326 u5 5),Z3666,(R Z7392 u13 13),(R Z326 u5 5)⟩,⟨(R u30 Z1110 30),Z4648,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2032 u36 36) u56 56),Z5566,(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨(R u120 Z2795 120),Z6943,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u27 Z528 27),Z3860,Z7507,(R u27 Z528 27)⟩,⟨Z1353,Z5070,Z1353,Z1353⟩,⟨Z2325,(R Z5780 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2975 121),Z7034,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,(R Z4216 u36 36),(R (R Z7746 u98 98) u104 104),Z753⟩,⟨(R u30 Z1516 30),Z5173,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2444,(R Z6246 u13 13),Z2444,Z2444⟩,⟨Z3211,(R Z7148 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R Z7315 u13 13),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),Z4484,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),Z5428,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6885 u13 13),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3729,(R Z7427 u108 108),(R u8 (R u4 Z364 4) 8)⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨Z2139,(R Z5663 u36 36),Z2139,Z2139⟩,⟨Z2845,(R Z6975 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z588,Z3891,(R Z7545 u104 104),Z588⟩,⟨(R u91 Z1388 91),Z5089,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,Z6030,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7062 u13 13),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4280,(R Z7771 u104 104),(R u8 Z782 8)⟩,⟨(R u27 Z1571 27),Z5206,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,(R Z6310 u98 98),Z2464,Z2464⟩,⟨Z3265,Z7171,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R (R (R Z7354 u13 13) u98 98) u104 104),(R u1 Z44 1)⟩,⟨Z1011,Z4532,Z1011,Z1011⟩,⟨(R u101 Z1904 101),Z5462,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2691 120),Z6903,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R Z7453 u104 104),(R u65 Z441 65)⟩,⟨(R Z1200 u85 85),Z4954,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2211,Z5690,Z2211,Z2211⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7001 u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z669,Z4124,(R Z7646 u98 98),Z669⟩,⟨(R u91 Z1422 91),Z5113,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,(R Z6072 u104 104),Z2389,Z2389⟩,⟨(R u57 Z3117 57),Z7080,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z810,Z4328,(R (R Z7800 u104 104) u108 108),Z810⟩,⟨Z1631,Z5296,Z1631,Z1631⟩,⟨Z2541,(R Z6364 u98 98),Z2541,Z2541⟩,⟨(R u120 Z3295 120),Z7198,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3620,(R (R Z7374 u13 13) u104 104),(R (R u4 Z165 4) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4586 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z5492,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2771,(R (R Z6925 u13 13) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z488,Z3816,(R Z7473 u108 108),Z488⟩,⟨Z1238,(R Z5018 u36 36),Z1238,Z1238⟩,⟨(R Z2245 u36 36),Z5737,(R Z2245 u36 36),(R Z2245 u36 36)⟩,⟨(R u121 Z2941 121),(R Z7017 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,Z4162,(R Z7666 u104 104),Z706⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5148 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2427,Z6122,Z2427,Z2427⟩,⟨(R u30 Z3174 30),Z7113,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z883,Z4372,(R Z7816 u104 104),Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5342 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,(R (R Z6538 u98 98) u104 104),Z2574,Z2574⟩,⟨Z3323,(R Z7251 u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3408,(R (R Z7300 u13 13) u108 108),(R u1 Z15 1)⟩,⟨Z929,Z4444,Z929,Z929⟩,⟨Z1817,(R Z5376 u36 36),Z1817,Z1817⟩,⟨Z2633,(R Z6624 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R Z350 u72 72),Z3690,(R Z7401 u98 98),(R Z350 u72 72)⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨(R u121 Z2100 121),(R Z5588 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2806,(R Z6949 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3864,(R Z7525 u98 98),(R u91 Z546 91)⟩,⟨(R Z1358 u94 94),Z5074,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2339,Z5789,Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z7039,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4236,(R Z7755 u98 98),Z759⟩,⟨(R u30 Z1520 30),Z5178,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2448,(R (R Z6262 u13 13) u104 104),Z2448,Z2448⟩,⟨Z3234,(R Z7152 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7319 u13 13),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z4492,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5434,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2674 120),(R Z6891 u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u8 Z368 8),Z3746,Z7431,(R u8 Z368 8)⟩,⟨(R u21 Z1163 21),Z4724,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2162,(R Z5671 u36 36),Z2162,Z2162⟩,⟨(R u120 Z2889 120),Z6979,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4064,Z7553,(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1393 91),Z5093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z6040 u13 13),Z2374,Z2374⟩,⟨Z3074,(R Z7066 u13 13),Z3074,Z3074⟩⟩,⟨⟨Z787,Z4290,(R Z7775 u104 104),Z787⟩,⟨(R u91 Z1585 91),Z5219,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6318 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3271,(R (R Z7180 u13 13) u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7358 u13 13) u98 98),(R u65 Z69 65)⟩,⟨Z1026,Z4552,Z1026,Z1026⟩,⟨(R u37 Z1908 37),(R Z5466 u36 36),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2700,(R Z6909 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z459,Z3786,Z7459,Z459⟩,⟨Z1206,Z4963,Z1206,Z1206⟩,⟨(R Z2221 u108 108),Z5695,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2918 57),Z7005,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z684,Z4132,(R Z7650 u98 98),Z684⟩,⟨(R u91 Z1426 91),Z5126,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6082,Z2403,Z2403⟩,⟨(R u121 Z3137 121),(R Z7087 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z4340,(R Z7804 u104 104),Z819⟩,⟨Z1649,Z5316,Z1649,Z1649⟩,⟨Z2553,Z6382,Z2553,Z2553⟩,⟨(R u120 Z3301 120),(R Z7205 u98 98),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z247,Z3637,(R (R Z7378 u13 13) u108 108),Z247⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4598,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1969 37),Z5497,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2777 u56 56),(R Z6929 u13 13),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z499,Z3821,Z7477,Z499⟩,⟨(R Z1248 u72 72),Z5022,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2278 37),(R Z5760 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),(R Z7021 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z715,Z4170,Z7673,Z715⟩,⟨(R u30 Z1504 30),(R Z5154 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2432,Z6154,Z2432,Z2432⟩,⟨Z3187,Z7117,Z3187,Z3187⟩⟩,⟨⟨Z901,Z4388,(R Z7822 u108 108),Z901⟩,⟨Z1729,Z5350,Z1729,Z1729⟩,⟨Z2585,(R (R Z6544 u98 98) u108 108),Z2585,Z2585⟩,⟨Z3339,(R Z7266 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7304 u13 13),(R u65 Z20 65)⟩,⟨Z933,Z4460,Z933,Z933⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5381 u36 36),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2644,(R Z6644 u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u8 Z356 8),Z3696,Z7406,(R u8 Z356 8)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨Z2117,Z5606,Z2117,Z2117⟩,⟨(R Z2829 u56 56),Z6954,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3875,(R Z7531 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5078 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2350,Z5805,Z2350,Z2350⟩,⟨Z2998,Z7047,Z2998,Z2998⟩⟩,⟨⟨Z765,Z4256,(R Z7760 u98 98),Z765⟩,⟨Z1553,Z5184,Z1553,Z1553⟩,⟨Z2452,(R Z6272 u13 13),Z2452,Z2452⟩,⟨Z3247,Z7159,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3515,(R (R Z7336 u13 13) u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨(R u101 Z1894 101),(R Z5444 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2680 120),Z6895,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3754,(R (R Z7445 u98 98) u104 104),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1184,Z4908,Z1184,Z1184⟩,⟨(R (R Z2167 u98 98) u108 108),Z5677,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2896 120),(R (R Z6993 u98 98) u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4084 u36 36),Z7561,(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1397 27),Z5099,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2378,Z6054,Z2378,Z2378⟩,⟨(R Z3099 u108 108),(R Z7072 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z4304,Z7785,(R u8 Z795 8)⟩,⟨(R u91 Z1592 91),Z5251,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6328,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3280,(R Z7186 u13 13),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R (R Z7362 u13 13) u104 104),(R u1 Z101 1)⟩,⟨(R Z1036 u68 68),(R Z4564 u36 36),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1912 37),(R Z5471 u36 36),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2729 101),Z6914,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z472,Z3793,(R Z7463 u104 104),Z472⟩,⟨(R u8 Z1215 8),Z4988,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2227,Z5705,Z2227,Z2227⟩,⟨(R u121 Z2931 121),(R (R Z7009 u104 104) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z689,Z4142,Z7658,Z689⟩,⟨(R u91 Z1430 91),Z5131,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z6090,Z2411,Z2411⟩,⟨(R u121 Z3144 121),Z7091,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4346,(R Z7808 u104 104),(R Z827 u72 72)⟩,⟨(R Z1653 u94 94),Z5325,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2559,(R Z6456 u98 98),Z2559,Z2559⟩,⟨(R u120 Z3305 120),Z7213,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z293,Z3644,(R Z7384 u13 13),Z293⟩,⟨(R u21 Z1101 21),Z4616,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2781 120),Z6934,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z507,Z3830,Z7482,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5039,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5767 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z7025,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4184,(R Z7735 u98 98),(R Z722 u94 94)⟩,⟨(R u30 Z1508 30),Z5159,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2436,(R Z6170 u13 13),Z2436,Z2436⟩,⟨Z3198,(R Z7132 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z908,Z4398,(R Z7827 u108 108),Z908⟩,⟨(R Z1736 u36 36),Z5354,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2591 u98 98),(R Z6562 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3357,(R Z7270 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R (R Z7310 u13 13) u98 98),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z4472,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1876 37),Z5415,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2649,Z6702,Z2649,Z2649⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3719,Z7410,(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1144 u85 85),Z4684,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2132,(R Z5616 u36 36),Z2132,Z2132⟩,⟨(R u120 Z2837 120),Z6958,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u4 Z576 4),Z3883,(R Z7541 u104 104),(R u4 Z576 4)⟩,⟨(R u91 Z1383 91),Z5083,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2354,Z5821,Z2354,Z2354⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7054 u13 13),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z4271,(R Z7766 u98 98),Z773⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2458,Z6294,Z2458,Z2458⟩,⟨Z3260,Z7164,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7340 u13 13),(R u1 Z40 1)⟩,⟨Z1002,Z4520,Z1002,Z1002⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2686 120),Z6899,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R Z7449 u98 98),(R u1 Z415 1)⟩,⟨(R Z1196 u85 85),Z4939,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2175,Z5684,Z2175,Z2175⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z6997 u98 98),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z660,Z4098,Z7566,Z660⟩,⟨(R u27 Z1401 27),Z5106,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6068,Z2382,Z2382⟩,⟨(R Z3103 u108 108),Z7076,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z804,Z4318,Z7794,Z804⟩,⟨Z1606,(R Z5268 u36 36),Z1606,Z1606⟩,⟨(R u121 Z2525 121),Z6341,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,(R Z7194 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R (R Z7370 u13 13) u104 104) u108 108),(R u65 Z129 65)⟩,⟨(R Z1040 u68 68),(R Z4578 u36 36),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1939 101),Z5481,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),(R Z6920 u13 13),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z481,Z3810,(R Z7467 u104 104),Z481⟩,⟨(R u120 Z1231 120),(R Z5013 u36 36),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2235,(R Z5714 u36 36),Z2235,Z2235⟩,⟨(R u121 Z2935 121),(R Z7013 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z699,(R Z4152 u36 36),(R Z7662 u104 104),Z699⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5136,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2417,Z6110,Z2417,Z2417⟩,⟨Z3158,Z7109,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4360,(R Z7812 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1657,Z5335,Z1657,Z1657⟩,⟨Z2564,Z6470,Z2564,Z2564⟩,⟨(R u120 Z3310 120),Z7232,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3651,(R Z7388 u13 13),(R Z297 u72 72)⟩,⟨(R u21 Z1105 21),Z4632,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1997 101),(R Z5545 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2791 120),(R Z6939 u108 108),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z511,Z3841,Z7487,Z511⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R Z5774 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),Z7029,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z748 u13 13),Z4200,(R (R Z7742 u98 98) u104 104),(R Z748 u13 13)⟩,⟨(R u30 Z1512 30),Z5165,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2440,(R Z6202 u104 104),Z2440,Z2440⟩,⟨(R Z3207 u94 94),(R Z7137 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z914,Z4416,Z7843,Z914⟩,⟨(R Z1787 u36 36),Z5361,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2600,(R Z6610 u104 104),Z2600,Z2600⟩,⟨Z3376,(R Z7277 u108 108),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7297 u13 13) u98 98),(R u1 Z9 1)⟩,⟨Z924,(R Z4432 u36 36),Z7852,Z924⟩,⟨Z1801,Z5371,Z1801,Z1801⟩,⟨Z2626,(R Z6619 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R Z7395 u13 13),(R Z347 u72 72)⟩,⟨Z1111,Z4650,Z1111,Z1111⟩,⟨Z2064,Z5574,Z2064,Z2064⟩,⟨Z2797,Z6944,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3861,Z7508,(R u27 Z531 27)⟩,⟨(R Z1354 u94 94),Z5071,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2329,(R Z5782 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2976 121),Z7035,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z4220,(R (R Z7747 u98 98) u104 104),Z754⟩,⟨(R u30 Z1517 30),Z5175,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2445,(R Z6248 u13 13),Z2445,Z2445⟩,⟨Z3219,(R Z7149 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7316 u13 13),(R u65 Z29 65)⟩,⟨(R u91 Z970 91),Z4486,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),Z5431,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6886,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3742,Z7428,(R u8 (R u4 Z365 4) 8)⟩,⟨(R u21 Z1151 21),Z4700,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2140,(R Z5666 u36 36),Z2140,Z2140⟩,⟨Z2858,Z6976,Z2858,Z2858⟩⟩,⟨⟨Z592,Z4052,(R Z7546 u108 108),Z592⟩,⟨(R u91 Z1389 91),Z5090,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,Z6032,Z2368,Z2368⟩,⟨Z3052,(R Z7063 u13 13),Z3052,Z3052⟩⟩,⟨⟨Z783,Z4284,(R Z7772 u104 104),Z783⟩,⟨(R u27 Z1572 27),Z5214,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2465,(R Z6311 u98 98),Z2465,Z2465⟩,⟨Z3267,(R Z7173 u13 13),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R (R Z7355 u13 13) u98 98) u108 108),(R u1 Z45 1)⟩,⟨Z1016,Z4536,Z1016,Z1016⟩,⟨Z1905,Z5463,Z1905,Z1905⟩,⟨(R u120 Z2692 120),Z6905,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7455,(R u65 Z443 65)⟩,⟨Z1201,Z4955,Z1201,Z1201⟩,⟨(R Z2217 u108 108),Z5691,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7002 u108 108),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z670,Z4126,(R Z7647 u98 98),Z670⟩,⟨(R u91 Z1423 91),Z5115,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2390,(R Z6074 u108 108),Z2390,Z2390⟩,⟨(R u57 Z3118 57),Z7081,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,(R Z4330 u36 36),(R (R Z7801 u104 104) u108 108),Z813⟩,⟨Z1640,Z5313,Z1640,Z1640⟩,⟨Z2547,Z6366,Z2547,Z2547⟩,⟨Z3297,Z7199,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3632,(R (R Z7375 u13 13) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4588 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z5493,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2774 u56 56),(R Z6926 u13 13),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z492,Z3817,Z7474,Z492⟩,⟨(R u120 Z1240 120),(R Z5019 u36 36),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2247 u36 36),(R Z5754 u36 36),(R Z2247 u36 36),(R Z2247 u36 36)⟩,⟨(R u121 Z2942 121),(R Z7018 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,Z4164,(R Z7667 u108 108),Z708⟩,⟨(R u30 Z1501 30),(R Z5150 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2429,(R Z6130 u98 98),Z2429,Z2429⟩,⟨(R u30 Z3178 30),Z7114,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z894,Z4376,(R Z7817 u104 104),Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5345,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,(R (R Z6539 u98 98) u104 104),Z2578,Z2578⟩,⟨Z3325,(R Z7254 u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3410,(R Z7301 u13 13),(R u1 Z16 1)⟩,⟨Z930,Z4446,Z930,Z930⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5377 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2639,(R Z6626 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z352,Z3691,Z7402,Z352⟩,⟨(R u30 Z1115 30),Z4664,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2102 121),Z5591,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2817,(R Z6951 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z548 91),Z3866,(R Z7527 u98 98),(R u91 Z548 91)⟩,⟨(R u27 Z1367 27),Z5075,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2341,Z5793,Z2341,Z2341⟩,⟨(R u121 Z2980 121),Z7041,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4244,(R Z7756 u98 98),Z760⟩,⟨(R u30 Z1521 30),Z5180,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2449,(R (R Z6264 u13 13) u104 104),Z2449,Z2449⟩,⟨Z3236,(R Z7154 u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3496,(R (R Z7333 u13 13) u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z4496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z5436,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2676,Z6892,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z369 8),Z3747,Z7432,(R u8 Z369 8)⟩,⟨(R u21 Z1164 21),Z4728,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5673,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2890 120),Z6980,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4072,Z7556,(R Z614 u108 108)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨Z2375,Z6042,Z2375,Z2375⟩,⟨Z3075,(R Z7067 u13 13),Z3075,Z3075⟩⟩,⟨⟨(R u8 Z791 8),Z4292,(R Z7776 u108 108),(R u8 Z791 8)⟩,⟨(R u91 Z1586 91),Z5221,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6319 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3274,(R Z7182 u13 13),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3574,(R (R Z7359 u13 13) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1028,(R Z4556 u36 36),Z1028,Z1028⟩,⟨(R u37 Z1909 37),(R Z5467 u36 36),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u37 Z2703 37),(R Z6910 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z462,Z3787,Z7460,Z462⟩,⟨(R u8 Z1207 8),Z4964,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2222,Z5696,Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7006,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4134,(R Z7652 u104 104),(R u30 Z685 30)⟩,⟨(R u91 Z1427 91),Z5127,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6084,Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R Z7088 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z822,Z4342,(R Z7805 u104 104),Z822⟩,⟨Z1650,(R Z5317 u36 36),Z1650,Z1650⟩,⟨Z2554,Z6394,Z2554,Z2554⟩,⟨Z3302,(R Z7207 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3639,(R (R Z7380 u13 13) u108 108),(R u8 Z261 8)⟩,⟨(R u21 Z1098 21),Z4604,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1970 37),Z5498,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2778,(R Z6930 u13 13),Z2778,Z2778⟩⟩,⟨⟨Z501,Z3822,Z7478,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5026,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),(R Z5761 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2946,Z7022,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u94 94),Z4178,Z7679,(R Z718 u94 94)⟩,⟨(R u30 Z1505 30),(R Z5155 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2433,Z6156,Z2433,Z2433⟩,⟨Z3192,(R Z7128 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z904,Z4392,(R Z7823 u108 108),Z904⟩,⟨(R Z1733 u36 36),Z5351,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2588 u98 98),(R Z6554 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,(R Z7267 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7305 u13 13),(R u65 Z21 65)⟩,⟨Z934,Z4464,Z934,Z934⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5388,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2645,Z6674,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z357 8),Z3708,Z7407,(R u8 Z357 8)⟩,⟨Z1140,Z4674,Z1140,Z1140⟩,⟨Z2122,(R Z5609 u36 36),Z2122,Z2122⟩,⟨(R Z2830 u56 56),Z6955,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3880,Z7533,(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z5079,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2351,Z5814,Z2351,Z2351⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7049,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4260,(R Z7761 u98 98),Z768⟩,⟨(R u27 Z1554 27),Z5185,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2454,(R Z6276 u13 13),Z2454,Z2454⟩,⟨Z3251,Z7160,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3517,(R Z7337 u13 13),(R u4 (R u1 Z37 1) 4)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5447,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2681,Z6896,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z373 8),Z3755,(R (R Z7446 u98 98) u108 108),(R u8 Z373 8)⟩,⟨Z1193,(R Z4911 u36 36),Z1193,Z1193⟩,⟨(R Z2168 u98 98),Z5678,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2898 120),(R (R Z6994 u98 98) u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z645,Z4088,Z7562,Z645⟩,⟨(R u27 Z1398 27),Z5100,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,Z6056,Z2379,Z2379⟩,⟨Z3100,Z7073,Z3100,Z3100⟩⟩,⟨⟨Z796,Z4308,Z7787,Z796⟩,⟨(R u91 Z1596 91),Z5255,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6332,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3283,Z7188,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R Z7364 u13 13),(R u65 Z125 65)⟩,⟨Z1037,(R Z4566 u36 36),Z1037,Z1037⟩,⟨(R u37 Z1913 37),(R Z5472 u36 36),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2732 101),Z6916,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3794,(R Z7464 u104 104),Z475⟩,⟨(R u8 Z1218 8),(R Z4992 u36 36),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2229,Z5706,Z2229,Z2229⟩,⟨(R u121 Z2932 121),(R Z7010 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4144,Z7659,(R u30 Z690 30)⟩,⟨Z1446,Z5132,Z1446,Z1446⟩,⟨Z2414,Z6094,Z2414,Z2414⟩,⟨(R u121 Z3149 121),Z7092,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4348,(R Z7809 u104 104),(R Z828 u72 72)⟩,⟨(R Z1654 u94 94),Z5329,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3306,(R Z7228 u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3645,(R Z7385 u13 13),(R Z294 u72 72)⟩,⟨(R u21 Z1102 21),Z4620,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),Z5525,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2783 120),(R Z6936 u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z508,Z3833,Z7483,Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5057,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z5771 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z7026,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4188,(R Z7737 u98 98),(R Z723 u94 94)⟩,⟨(R u30 Z1509 30),Z5162,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2437,Z6174,Z2437,Z2437⟩,⟨Z3201,(R Z7133 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z909,Z4400,Z7835,Z909⟩,⟨Z1737,Z5356,Z1737,Z1737⟩,⟨(R Z2592 u98 98),(R Z6570 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3359,(R Z7271 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z7312 u13 13) u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R Z4476 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1878 37),Z5417,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2651,Z6704,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z361 8),Z3722,(R Z7424 u98 98),(R u8 Z361 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4686,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2135,Z5636,Z2135,Z2135⟩,⟨(R u120 Z2839 120),(R Z6972 u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z578,Z3885,(R Z7542 u104 104),Z578⟩,⟨(R u91 Z1384 91),Z5085,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2355,Z5841,Z2355,Z2355⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7056 u13 13),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z775,Z4272,(R Z7767 u98 98),Z775⟩,⟨(R u27 Z1565 27),Z5195,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2459,Z6302,Z2459,Z2459⟩,⟨Z3262,Z7167,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7341 u13 13),(R u1 Z41 1)⟩,⟨(R u4 Z1003 4),Z4524,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1901 101),(R Z5454 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2687,Z6900,Z2687,Z2687⟩⟩,⟨⟨(R Z429 u13 13),Z3762,(R Z7450 u98 98),(R Z429 u13 13)⟩,⟨(R Z1197 u85 85),Z4940,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2181,Z5686,Z2181,Z2181⟩,⟨(R u120 Z2907 120),(R Z6998 u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z665,Z4112,(R Z7643 u98 98),Z665⟩,⟨(R u27 Z1403 27),Z5108,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2385,(R Z6069 u104 104),Z2385,Z2385⟩,⟨Z3105,Z7077,Z3105,Z3105⟩⟩,⟨⟨Z806,Z4320,(R (R Z7797 u104 104) u108 108),Z806⟩,⟨(R u30 Z1620 30),(R Z5272 u36 36),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2529 121),Z6342,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3292 120),(R Z7195 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R Z7371 u13 13) u104 104),(R u65 Z130 65)⟩,⟨(R Z1041 u68 68),(R Z4580 u36 36),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1940 101),Z5487,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),(R (R Z6922 u13 13) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z482,Z3811,(R Z7468 u108 108),Z482⟩,⟨Z1232,(R Z5014 u36 36),Z1232,Z1232⟩,⟨Z2236,(R Z5715 u36 36),Z2236,Z2236⟩,⟨(R u121 Z2938 121),(R Z7014 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z701,Z4154,(R Z7663 u104 104),Z701⟩,⟨(R (R Z1494 u85 85) u94 94),Z5137,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2418,Z6112,Z2418,Z2418⟩,⟨(R u30 Z3168 30),(R Z7110 u104 104),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R u65 Z859 65),Z4362,(R Z7813 u104 104),(R u65 Z859 65)⟩,⟨(R Z1658 u94 94),Z5337,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2565,Z6486,Z2565,Z2565⟩,⟨Z3313,Z7235,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z298,Z3661,(R Z7389 u13 13),Z298⟩,⟨(R u30 Z1106 30),Z4638,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1998 101),(R Z5548 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2792 120),Z6940,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z512,Z3854,(R Z7502 u98 98),Z512⟩,⟨(R u30 Z1324 30),Z5065,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2317 101),(R Z5776 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2956 57),Z7030,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z749,Z4204,(R (R Z7743 u98 98) u104 104),Z749⟩,⟨(R u30 Z1513 30),Z5169,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2441,(R Z6204 u104 104),Z2441,Z2441⟩,⟨(R Z3208 u94 94),(R (R Z7145 u104 104) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z918,Z4420,Z7846,Z918⟩,⟨(R Z1788 u36 36),Z5362,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2606,(R Z6614 u104 104),Z2606,Z2606⟩,⟨Z3378,Z7280,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36205 ok36205)
